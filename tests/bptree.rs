#![cfg(all(
    feature = "json",
    feature = "msgpack",
    feature = "postcard",
    feature = "checksum"
))]

use serde_json::{Value, json};
use std::{fs, process::Command};

#[test]
fn composed_query_returns_the_same_rows_across_file_strategies() {
    let dir = tempfile::tempdir().unwrap();
    let strategies = [
        ("snapshot", dir.path().join("snapshot.json")),
        ("wal", dir.path().join("wal")),
        ("cow-btree", dir.path().join("tree")),
    ];
    for (strategy, path) in strategies {
        if strategy != "snapshot" {
            fs::create_dir(&path).unwrap();
        }
        let run = |args: &[&str]| {
            let output = Command::new(env!("CARGO_BIN_EXE_persist-collections"))
                .args(["--strategy", strategy])
                .arg(&path)
                .args(args)
                .output()
                .unwrap();
            assert!(output.status.success(), "{output:?}");
            output.stdout
        };
        for number in 1..=25 {
            run(&["insert", if number % 2 == 0 { "note" } else { "other" }]);
        }
        let rows: Value = serde_json::from_slice(&run(&["query", "note", "17", "22"])).unwrap();
        assert_eq!(
            rows,
            json!([{"id":18,"text":"note"},{"id":20,"text":"note"},{"id":22,"text":"note"}])
        );
        assert_eq!(run(&["query", "note", "22", "17"]), b"[]\n");
        let rows: Value = serde_json::from_slice(&run(&["query", "note"])).unwrap();
        assert_eq!(rows.as_array().unwrap().len(), 12);
    }
}

#[test]
fn cli_reads_and_writes_a_separate_cow_btree_store() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_persist-collections"))
            .args(["--strategy", "cow-btree", "--format", "postcard"])
            .arg(path)
            .args(args)
            .output()
            .unwrap()
    };
    for (id, text) in [(1, "first"), (2, "second"), (3, "third")] {
        let result = run(&["insert", text]);
        assert!(result.status.success(), "{result:?}");
        assert_eq!(result.stdout, format!("{id}\n").as_bytes());
    }
    let value = |args: &[&str]| -> Value {
        let result = run(args);
        assert!(result.status.success(), "{result:?}");
        serde_json::from_slice(&result.stdout).unwrap()
    };
    assert_eq!(value(&["get", "2"]), json!({"id":2,"text":"second"}));
    assert_eq!(value(&["get", "9"]), Value::Null);
    assert_eq!(
        value(&["range", "2", "3"]),
        json!([{"id":2,"text":"second"},{"id":3,"text":"third"}])
    );
    assert!(run(&["delete", "2"]).status.success());
    let checkpoint = fs::read(path.join("root")).unwrap();
    let page_bytes = fs::metadata(path.join("pages")).unwrap().len();
    assert_eq!(run(&["delete", "2"]).status.code(), Some(2));
    assert_eq!(fs::read(path.join("root")).unwrap(), checkpoint);
    assert_eq!(fs::metadata(path.join("pages")).unwrap().len(), page_bytes);
    assert_eq!(
        value(&["list"]),
        json!([{"id":1,"text":"first"},{"id":3,"text":"third"}])
    );
    let other_strategy = Command::new(env!("CARGO_BIN_EXE_persist-collections"))
        .args(["--strategy", "wal"])
        .arg(path)
        .arg("list")
        .output()
        .unwrap();
    assert!(!other_strategy.status.success());
}

#[cfg(unix)]
#[test]
fn maintenance_reuses_then_compacts_each_format() {
    for format in ["json", "msgpack", "postcard"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path();
        let run = |args: &[&str]| {
            let out = Command::new(env!("CARGO_BIN_EXE_persist-collections"))
                .args(["--strategy", "cow-btree", "--format", format])
                .arg(path)
                .args(args)
                .output()
                .unwrap();
            assert!(out.status.success(), "{out:?}");
            String::from_utf8(out.stdout).unwrap()
        };
        run(&["insert", &"x".repeat(1024)]);
        run(&["insert", "keep"]);
        run(&["delete", "1"]);
        let size = fs::metadata(path.join("pages")).unwrap().len();
        assert!(run(&["reclaim"]).trim().parse::<u64>().unwrap() > 0);
        assert_eq!(run(&["insert", "new"]), "3\n");
        assert_eq!(fs::metadata(path.join("pages")).unwrap().len(), size);
        let expected = run(&["list"]);
        let saved = run(&["compact"]).trim().parse::<u64>().unwrap();
        assert!(saved > 0);
        assert_eq!(
            fs::metadata(path.join("pages.alternate")).unwrap().len(),
            size - saved
        );
        assert!(!path.join("pages").exists());
        assert_eq!(run(&["list"]), expected);
        run(&["compact"]);
        assert_eq!(run(&["list"]), expected);
        run(&["delete", "2"]);
        run(&["delete", "3"]);
        run(&["compact"]);
        assert_eq!(run(&["insert", "next"]), "4\n");
    }
}

#[test]
fn same_version_across_interrupted_and_published_updates() {
    let dir = tempfile::tempdir().unwrap();
    let mut observations = Vec::new();
    for strategy in ["snapshot", "wal", "cow-btree"] {
        let path = dir.path().join(strategy);
        if strategy != "snapshot" {
            fs::create_dir(&path).unwrap();
        }
        let run = |args: &[&str]| {
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_persist-collections"));
            cmd.args(["--strategy", strategy]);
            if strategy == "wal" {
                cmd.args(["--index-recovery", "wal-delta"]);
            }
            let output = cmd.arg(&path).args(args).output().unwrap();
            assert!(output.status.success(), "{strategy} {args:?}: {output:?}");
            output.stdout
        };
        let query = || {
            [
                run(&["list"]),
                run(&["query", "x"]),
                run(&["query", "x", "14", "19"]),
                run(&["query", "x", "19", "14"]),
                run(&["query", "absent"]),
            ]
        };
        // Split a leaf and delete the highest ID so the cursor cannot be
        // reconstructed by adding one to the maximum surviving ID.
        for id in 1..=18 {
            run(&["insert", if id % 2 == 0 { "x" } else { "y" }]);
        }
        if strategy == "wal" {
            run(&["checkpoint"]);
        }
        run(&["delete", "18"]);
        let old = query();
        let data = match strategy {
            "snapshot" => path.clone(),
            "wal" => path.join("changes.wal"),
            _ => path.join("pages"),
        };
        let root = path.join("root");
        let old_root = (strategy == "cow-btree").then(|| fs::read(&root).unwrap());
        let prior = fs::read(&data).unwrap();
        assert_eq!(run(&["insert", "x"]), b"19\n");
        let new = query();
        assert_ne!(old[2], new[2]);
        let full = fs::read(&data).unwrap();
        let new_root = old_root.as_ref().map(|_| fs::read(&root).unwrap());
        // Replay crash images using the actual bytes from this write.
        if strategy == "snapshot" {
            fs::write(dir.path().join("unpublished.tmp"), &full[..full.len() / 2]).unwrap();
            fs::write(&data, &prior).unwrap();
        } else {
            if let Some(bytes) = old_root {
                fs::write(&root, bytes).unwrap();
            }
            assert!(full.starts_with(&prior) && full.len() > prior.len());
            fs::write(&data, &full[..full.len() - 1]).unwrap();
        }
        assert_eq!(query(), old);
        fs::write(&data, full).unwrap();
        if let Some(bytes) = new_root {
            assert_eq!(query(), old); // durable new pages, old public root
            fs::write(&root, bytes).unwrap();
        }
        assert_eq!(query(), new);
        assert_eq!(run(&["insert", "after"]), b"20\n");
        observations.push((old, new));
    }
    assert!(observations.windows(2).all(|pair| pair[0] == pair[1]));
}
