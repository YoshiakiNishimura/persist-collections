use super::{JsonSnapshot, SaveOutcomeUnknown, SavePoint};
use serde::{Deserialize, Serialize};
use std::{
    env,
    io::{self, BufRead, BufReader, Write},
    process::{Command, Stdio},
};

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
struct State {
    next_id: u64,
    ids: Vec<u64>,
}

fn state(next_id: u64) -> State {
    State {
        next_id,
        ids: (1..next_id).collect(),
    }
}

const POINTS: [(SavePoint, &str, u64); 3] = [
    (SavePoint::Written, "written", 3),
    (SavePoint::FileSynced, "synced", 3),
    (SavePoint::Published, "published", 4),
];

#[test]
fn save_errors_preserve_whole_snapshots() -> io::Result<()> {
    for (point, _, expected) in POINTS {
        let dir = tempfile::tempdir()?;
        let snapshot = JsonSnapshot::new(dir.path().join("records.json"))?;
        snapshot.create_value(&state(3))?;
        let result = snapshot.write_with(&state(4), true, |current| {
            if current == point {
                return Err(io::Error::other("injected save failure"));
            }
            Ok(())
        });
        let error = result.unwrap_err();
        let unknown = error
            .get_ref()
            .and_then(|source| source.downcast_ref::<SaveOutcomeUnknown>());
        assert_eq!(unknown.is_some(), point == SavePoint::Published);
        assert!(error.to_string().contains("injected save failure"));
        assert_eq!(
            snapshot.read_value::<State>()?,
            state(expected),
            "{point:?}"
        );
    }
    Ok(())
}

#[test]
fn process_termination_preserves_whole_snapshots() -> io::Result<()> {
    for (point, signal, expected) in POINTS {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("records.json");
        let snapshot = JsonSnapshot::new(&path)?;
        snapshot.create_value(&state(3))?;
        let mut child = Command::new(env::current_exe()?)
            .args(["--exact", "recovery_tests::crash_child", "--nocapture"])
            .env("PERSIST_COLLECTIONS_TEST_CRASH_POINT", signal)
            .env("PERSIST_COLLECTIONS_TEST_CRASH_PATH", &path)
            .stdout(Stdio::piped())
            .spawn()?;

        let ready = BufReader::new(child.stdout.take().unwrap())
            .lines()
            .any(|line| line.is_ok_and(|line| line == "snapshot-checkpoint"));
        let kill_result = child.kill();
        let status = child.wait()?;
        assert!(ready, "child exited before {point:?}: {status}");
        kill_result?;
        assert!(!status.success());
        #[cfg(unix)]
        if point == SavePoint::Written {
            let mut damaged = false;
            for entry in std::fs::read_dir(dir.path())? {
                let temp = entry?.path();
                if temp != path {
                    std::fs::write(temp, [0; 4096])?;
                    damaged = true;
                }
            }
            assert!(damaged);
        }
        assert_eq!(
            snapshot.read_value::<State>()?,
            state(expected),
            "{point:?}"
        );
    }
    Ok(())
}

#[test]
fn crash_child() -> io::Result<()> {
    let Ok(signal) = env::var("PERSIST_COLLECTIONS_TEST_CRASH_POINT") else {
        return Ok(());
    };
    let (point, _, _) = POINTS.iter().find(|(_, name, _)| *name == signal).unwrap();
    let path = env::var_os("PERSIST_COLLECTIONS_TEST_CRASH_PATH").unwrap();
    JsonSnapshot::new(path)?.write_with(&state(4), true, |current| {
        if current == *point {
            // libtest may leave a partial line on stdout before running the test.
            writeln!(io::stdout(), "\nsnapshot-checkpoint")?;
            io::stdout().flush()?;
            loop {
                std::thread::park();
            }
        }
        Ok(())
    })
}

#[test]
#[cfg(all(unix, feature = "checksum"))]
fn interrupted_receipt_replacement_keeps_reopen_conservative() -> io::Result<()> {
    use super::{ReplicatedBytes, Replication};
    for (point, _, _) in POINTS {
        let dir = tempfile::tempdir()?;
        let snapshot = JsonSnapshot::new(dir.path().join("receipts.json"))?;
        let path = dir.path().join("data");
        std::fs::create_dir(&path)?;
        let mut db = ReplicatedBytes::create(&path, Replication::Majority3, b"old")?;
        let start = db.generation();
        let reserved = vec![None::<u64>];
        snapshot.create_value(&reserved)?;
        db.write(b"new")?;
        let confirmed = vec![Some(db.generation())];
        drop(db);
        let fail = |at| {
            if at == point {
                Err(io::Error::other("cut"))
            } else {
                Ok(())
            }
        };
        assert!(snapshot.write_with(&confirmed, true, fail).is_err());
        let slots = snapshot.read_value::<Vec<Option<u64>>>()?;
        assert!(slots == reserved || slots == confirmed);
        assert_eq!(
            ReplicatedBytes::open_with_receipts(&path, start, &slots)?.read()?,
            b"new"
        );
        // No publication is started after the next reservation fails.
        let mut pending = slots.clone();
        pending.push(None);
        assert!(snapshot.write_with(&pending, true, fail).is_err());
        let after = snapshot.read_value::<Vec<Option<u64>>>()?;
        assert!(after == slots || after == pending);
        let reopened = ReplicatedBytes::open_with_receipts(&path, start, &after);
        if after == pending {
            assert_eq!(reopened.err().unwrap().kind(), io::ErrorKind::InvalidData);
        } else {
            assert_eq!(reopened?.read()?, b"new");
        }
    }
    Ok(())
}

#[test]
fn capture_matches_disk_or_is_absent_over_budget() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let path = dir.path().join("snapshot");
    let snapshot = JsonSnapshot::new(&path)?;
    let data = state(10000);
    snapshot.save_value(&data)?;
    let encoded = std::fs::read(&path)?;
    for limit in [0, encoded.len() - 1, encoded.len(), encoded.len() + 1] {
        snapshot.save_value(&state(1))?;
        let bytes = snapshot.save_value_captured(&data, limit)?;
        assert_eq!(bytes.as_ref(), (limit >= encoded.len()).then_some(&encoded));
        assert_eq!(std::fs::read(&path)?, encoded);
    }
    let invalid = JsonSnapshot::new(dir.path().join("missing/file"))?;
    assert!(invalid.save_value_captured(&data, encoded.len()).is_err());
    Ok(())
}
