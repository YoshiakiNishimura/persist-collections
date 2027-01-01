#![cfg(all(
    feature = "json",
    feature = "msgpack",
    feature = "postcard",
    feature = "checksum"
))]

use serde_json::{Value, json};
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

fn wal(directory: &Path, format: &str, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_persist-collections"))
        .args(["--strategy", "wal", "--format", format])
        .arg(directory)
        .args(args)
        .output()
        .unwrap()
}

fn success(directory: &Path, format: &str, args: &[&str]) -> Vec<u8> {
    let output = wal(directory, format, args);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

fn list(directory: &Path, format: &str) -> Value {
    serde_json::from_slice(&success(directory, format, &["list"])).unwrap()
}

#[test]
fn wal_replays_changes_and_handles_a_checkpoint_with_its_old_log() {
    for format in ["json", "msgpack", "postcard", "postcard-crc32"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path();
        let log = path.join("changes.wal");
        let checkpoint = path.join("checkpoint");

        assert_eq!(list(path, format), json!([]));
        assert_eq!(success(path, format, &["insert", "first"]), b"1\n");
        assert_eq!(success(path, format, &["insert", "second"]), b"2\n");
        let before_delete = fs::read(&log).unwrap();
        success(path, format, &["delete", "1"]);
        assert_eq!(list(path, format), json!([{"id":2,"text":"second"}]));
        assert!(!checkpoint.exists());
        let old_log = fs::read(&log).unwrap();
        assert_eq!(wal(path, format, &["delete", "1"]).status.code(), Some(2));
        assert_eq!(fs::read(&log).unwrap(), old_log);
        assert!(!old_log.is_empty());
        assert!(!wal(path, "json-crc32", &["list"]).status.success());

        // A torn delete must leave the row present and must not consume an ID.
        fs::write(&log, &old_log[..old_log.len() - 1]).unwrap();
        assert_eq!(
            list(path, format),
            json!([{"id":1,"text":"first"},{"id":2,"text":"second"}])
        );
        assert!(old_log.starts_with(&before_delete));
        fs::write(&log, &old_log).unwrap();

        success(path, format, &["checkpoint"]);
        assert!(checkpoint.is_file());
        #[cfg(unix)]
        assert_eq!(fs::metadata(&log).unwrap().len(), 0);
        assert_eq!(list(path, format), json!([{"id":2,"text":"second"}]));

        // Simulate a stop after publishing the checkpoint and before reclaiming the log.
        fs::write(&log, &old_log).unwrap();
        assert_eq!(list(path, format), json!([{"id":2,"text":"second"}]));
        assert_eq!(success(path, format, &["insert", "third"]), b"3\n");
        success(path, format, &["delete", "2"]);
        success(path, format, &["checkpoint"]);
        assert_eq!(success(path, format, &["insert", "fourth"]), b"4\n");
        assert_eq!(
            list(path, format),
            json!([{"id":3,"text":"third"},{"id":4,"text":"fourth"}])
        );
    }
}

#[test]
fn wal_repairs_only_an_incomplete_tail_and_rejects_complete_corruption() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path();
    let log = path.join("changes.wal");
    success(path, "json", &["insert", "first"]);
    let first = fs::read(&log).unwrap();
    success(path, "json", &["insert", "incomplete"]);
    let mut truncated = fs::read(&log).unwrap();
    truncated.truncate(truncated.len() - 1);
    fs::write(&log, &truncated).unwrap();

    assert_eq!(list(path, "json"), json!([{"id":1,"text":"first"}]));
    assert_eq!(fs::read(&log).unwrap(), truncated);
    assert_eq!(success(path, "json", &["insert", "second"]), b"2\n");
    let mut complete = fs::read(&log).unwrap();
    assert!(complete.starts_with(&first));
    assert_eq!(
        list(path, "json"),
        json!([{"id":1,"text":"first"},{"id":2,"text":"second"}])
    );

    let last = complete.last_mut().unwrap();
    *last ^= 1;
    fs::write(&log, &complete).unwrap();
    let failure = wal(path, "json", &["insert", "refuse"]);
    assert!(!failure.status.success());
    assert!(String::from_utf8_lossy(&failure.stderr).contains("checksum mismatch"));
    assert_eq!(fs::read(&log).unwrap(), complete);
}

#[test]
fn wal_backup_captures_the_checkpoint_and_later_changes() {
    let dir = tempfile::tempdir().unwrap();
    let store = dir.path().join("wal-store");
    let archive = dir.path().join("backup.json");
    let restored = dir.path().join("restored.json");
    fs::create_dir(&store).unwrap();
    success(&store, "json", &["insert", "checkpointed"]);
    success(&store, "json", &["checkpoint"]);
    success(&store, "json", &["insert", "logged"]);
    success(&store, "json", &["delete", "1"]);

    let output = Command::new(env!("CARGO_BIN_EXE_persist-collections"))
        .args(["--strategy", "wal"])
        .arg(&store)
        .arg("backup")
        .arg(&archive)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let output = Command::new(env!("CARGO_BIN_EXE_persist-collections"))
        .arg(&restored)
        .arg("restore")
        .arg(&archive)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let state: Value = serde_json::from_slice(&fs::read(restored).unwrap()).unwrap();
    assert_eq!(
        state,
        json!({"records":[{"id":2,"text":"logged"}],"next_id":3})
    );
}

#[test]
fn indexed_wal_interoperates_with_plain_cli() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path();
    let indexed = |policy: &str, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_persist-collections"))
            .args(["--strategy", "wal", "--index-recovery", policy])
            .arg(path)
            .args(args)
            .output()
            .unwrap()
    };
    assert!(indexed("saved", &["insert", "x"]).status.success());
    assert!(indexed("wal-delta", &["checkpoint"]).status.success());
    success(path, "json", &["insert", "y"]);
    assert!(indexed("wal-delta", &["delete", "1"]).status.success());
    assert_eq!(indexed("rebuild", &["delete", "1"]).status.code(), Some(2));
    for policy in ["saved", "rebuild", "wal-delta"] {
        let out = indexed(policy, &["query", "y"]);
        assert!(out.status.success());
        assert_eq!(
            serde_json::from_slice::<Value>(&out.stdout).unwrap(),
            list(path, "json")
        );
    }
}

#[test]
fn wal_rejects_invalid_lengths_before_repair_or_append() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path();
    success(path, "json", &["insert", "preserve"]);
    let log = path.join("changes.wal");
    let first = fs::read(&log).unwrap();
    for (len, inverse) in [
        (0_u32, !0_u32),
        (1, 1),
        (16 * 1024 * 1024 + 1, !(16 * 1024 * 1024 + 1)),
        (u32::MAX, 0),
    ] {
        let mut damaged = first.clone();
        damaged.extend_from_slice(b"PCW\x01");
        damaged.extend_from_slice(&len.to_le_bytes());
        damaged.extend_from_slice(&inverse.to_le_bytes());
        fs::write(&log, &damaged).unwrap();
        let failure = wal(path, "json", &["insert", "refuse"]);
        assert!(!failure.status.success());
        assert!(String::from_utf8_lossy(&failure.stderr).contains("invalid WAL frame header"));
        assert_eq!(fs::read(&log).unwrap(), damaged);
    }
}
