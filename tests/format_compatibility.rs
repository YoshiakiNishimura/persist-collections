//! Stores written by an earlier version must stay readable and writable.
//!
//! `tests/fixtures/e787f40` holds files that the command-line tool built from
//! commit e787f40 wrote. `tests/fixtures/cc86a31` holds durable B+ trees that
//! the library at commit cc86a31 wrote. `tests/fixtures/README.md` records how.
#![cfg(all(
    feature = "json",
    feature = "msgpack",
    feature = "postcard",
    feature = "checksum"
))]

use persist_collections::{
    CachePolicy, DurableBPlusTree, Json, MapChange, MessagePack, Postcard, SnapshotFormat,
    WriteBatch,
};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs, io,
    num::NonZeroUsize,
    path::{Path, PathBuf},
    process::Command,
};

const FORMATS: [&str; 6] = [
    "json",
    "msgpack",
    "postcard",
    "json-crc32",
    "msgpack-crc32",
    "postcard-crc32",
];

#[derive(Clone, Copy)]
enum Kind {
    Snapshot,
    WalLog,
    WalCheckpoint,
    Cow,
}

impl Kind {
    const ALL: [Kind; 4] = [Kind::Snapshot, Kind::WalLog, Kind::WalCheckpoint, Kind::Cow];

    fn name(self) -> &'static str {
        match self {
            Kind::Snapshot => "snapshot",
            Kind::WalLog => "wal-log",
            Kind::WalCheckpoint => "wal-checkpoint",
            Kind::Cow => "cow",
        }
    }

    fn strategy(self) -> &'static str {
        match self {
            Kind::Snapshot => "snapshot",
            Kind::WalLog | Kind::WalCheckpoint => "wal",
            Kind::Cow => "cow-btree",
        }
    }

    /// The commands that produced the fixture, in order.
    fn history(self) -> Vec<Vec<String>> {
        let insert = |text: &str| vec!["insert".to_owned(), text.to_owned()];
        let delete = |id: u32| vec!["delete".to_owned(), id.to_string()];
        match self {
            Kind::Snapshot | Kind::WalLog => {
                vec![
                    insert("first"),
                    insert("second"),
                    insert("third"),
                    delete(2),
                ]
            }
            // A checkpoint followed by changes that only the log holds.
            Kind::WalCheckpoint => vec![
                insert("first"),
                insert("second"),
                vec!["checkpoint".to_owned()],
                insert("third"),
                delete(1),
            ],
            // Forty rows split the leaves of the tree.
            Kind::Cow => (1..=40)
                .map(|i| insert(&format!("row {i}")))
                .chain([2, 17, 40].map(delete))
                .collect(),
        }
    }

    /// Rows and the next unused ID after `history`.
    fn expected(self) -> (Value, u64) {
        let row = |id: u64, text: &str| json!({"id": id, "text": text});
        match self {
            Kind::Snapshot | Kind::WalLog => (json!([row(1, "first"), row(3, "third")]), 4),
            Kind::WalCheckpoint => (json!([row(2, "second"), row(3, "third")]), 4),
            Kind::Cow => (
                (1..=40)
                    .filter(|id| ![2, 17, 40].contains(id))
                    .map(|id| row(id, &format!("row {id}")))
                    .collect(),
                41,
            ),
        }
    }
}

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/e787f40")
}

fn durable_fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/cc86a31")
}

fn copy(from: &Path, to: &Path) -> io::Result<()> {
    if from.is_dir() {
        fs::create_dir_all(to)?;
        for entry in fs::read_dir(from)? {
            let entry = entry?;
            copy(&entry.path(), &to.join(entry.file_name()))?;
        }
        return Ok(());
    }
    fs::copy(from, to).map(drop)
}

/// File contents by relative path. Lock files carry no data.
fn files(root: &Path) -> io::Result<BTreeMap<String, Vec<u8>>> {
    fn walk(root: &Path, at: &Path, out: &mut BTreeMap<String, Vec<u8>>) -> io::Result<()> {
        if at.is_dir() {
            for entry in fs::read_dir(at)? {
                walk(root, &entry?.path(), out)?;
            }
        } else if at.extension().is_none_or(|e| e != "lock") {
            let name = at.strip_prefix(root).unwrap().to_string_lossy();
            out.insert(name.replace('\\', "/"), fs::read(at)?);
        }
        Ok(())
    }
    let mut out = BTreeMap::new();
    walk(root, root, &mut out)?;
    Ok(out)
}

fn run(kind: Kind, format: &str, store: &Path, args: &[String]) -> Vec<u8> {
    let output = Command::new(env!("CARGO_BIN_EXE_persist-collections"))
        .args(["--strategy", kind.strategy(), "--format", format])
        .arg(store)
        .args(args)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{} {format} {args:?}: {}",
        kind.name(),
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

fn list(kind: Kind, format: &str, store: &Path) -> Value {
    serde_json::from_slice(&run(kind, format, store, &["list".to_owned()])).unwrap()
}

#[test]
fn the_current_reader_opens_stores_written_by_e787f40() -> io::Result<()> {
    for kind in Kind::ALL {
        for format in FORMATS {
            let name = format!("{}.{format}", kind.name());
            let dir = tempfile::tempdir()?;
            let store = dir.path().join(&name);
            copy(&fixtures().join(&name), &store)?;
            let (rows, next_id) = kind.expected();

            assert_eq!(list(kind, format, &store), rows, "{name}");
            let first = rows[0]["id"].as_u64().unwrap();
            assert_eq!(
                serde_json::from_slice::<Value>(&run(
                    kind,
                    format,
                    &store,
                    &["get".to_owned(), first.to_string()]
                ))
                .unwrap(),
                rows[0],
                "{name}"
            );

            // The old store accepts new changes. A deleted ID is not issued again.
            let id = run(
                kind,
                format,
                &store,
                &["insert".to_owned(), "new".to_owned()],
            );
            assert_eq!(
                String::from_utf8_lossy(&id).trim(),
                next_id.to_string(),
                "{name}"
            );
            run(
                kind,
                format,
                &store,
                &["delete".to_owned(), first.to_string()],
            );
            let mut after = rows.as_array().unwrap()[1..].to_vec();
            after.push(json!({"id": next_id, "text": "new"}));
            assert_eq!(list(kind, format, &store), Value::Array(after), "{name}");
        }
    }
    Ok(())
}

/// Repeating the commands must reproduce the old bytes, so a store written now
/// is one that e787f40 could have written. An intended format change fails
/// here: keep the old fixtures for the reader test and add a new directory.
#[test]
fn the_current_writer_reproduces_the_bytes_of_e787f40() -> io::Result<()> {
    for kind in Kind::ALL {
        for format in FORMATS {
            let name = format!("{}.{format}", kind.name());
            let dir = tempfile::tempdir()?;
            let store = dir.path().join(&name);
            if !matches!(kind, Kind::Snapshot) {
                fs::create_dir(&store)?;
            }
            for command in kind.history() {
                run(kind, format, &store, &command);
            }
            let written = files(&store)?;
            let expected = files(&fixtures().join(&name))?;
            assert_eq!(
                written.keys().collect::<Vec<_>>(),
                expected.keys().collect::<Vec<_>>(),
                "{name}"
            );
            for (file, bytes) in &expected {
                // Only Unix empties the log at a checkpoint. Elsewhere the old
                // entries stay in the file and replay skips them by sequence.
                if cfg!(not(unix)) && matches!(kind, Kind::WalCheckpoint) && file == "changes.wal" {
                    assert!(written[file].ends_with(bytes), "{name}/{file}");
                    continue;
                }
                assert!(
                    written[file] == *bytes,
                    "{name}/{file} differs from the fixture"
                );
            }
            assert_eq!(list(kind, format, &store), kind.expected().0, "{name}");
        }
    }
    Ok(())
}

#[test]
fn every_fixture_is_covered() -> io::Result<()> {
    let mut found: Vec<_> = fs::read_dir(fixtures())?
        .map(|entry| Ok(entry?.file_name().to_string_lossy().into_owned()))
        .collect::<io::Result<_>>()?;
    found.sort();
    let mut expected: Vec<_> = Kind::ALL
        .iter()
        .flat_map(|kind| FORMATS.map(|format| format!("{}.{format}", kind.name())))
        .collect();
    expected.sort();
    assert_eq!(found, expected);
    Ok(())
}

type Durable<F> = DurableBPlusTree<u64, String, F>;

fn put(key: u64, text: &str) -> MapChange<u64, String> {
    MapChange::Associate {
        key,
        value: format!("{text} {key}"),
    }
}

/// The three publications behind each durable fixture.
fn durable_history() -> [Vec<MapChange<u64, String>>; 3] {
    [
        (1..=90).map(|key| put(key, "value")).collect(),
        (1..=90u64)
            .filter(|key| key % 7 == 0)
            .map(|key| MapChange::Remove { key })
            .chain(
                (1..=90)
                    .filter(|key| key % 40 == 1)
                    .map(|key| put(key, "updated")),
            )
            .collect(),
        (1000..=1010).map(|key| put(key, "late")).collect(),
    ]
}

fn durable_rows() -> BTreeMap<u64, String> {
    let mut rows = BTreeMap::new();
    for change in durable_history().into_iter().flatten() {
        match change {
            MapChange::Associate { key, value } => drop(rows.insert(key, value)),
            MapChange::Remove { key } => drop(rows.remove(&key)),
        }
    }
    rows
}

fn read_durable<F: SnapshotFormat>(name: &str) -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let store = dir.path().join(name);
    copy(&durable_fixtures().join(name), &store)?;
    let mut rows = durable_rows();
    let all = |rows: &BTreeMap<u64, String>| -> Vec<(u64, String)> {
        rows.iter().map(|(k, v)| (*k, v.clone())).collect()
    };

    let mut tree = Durable::<F>::open(&store, 7)?;
    assert_eq!(tree.generation(), 3, "{name}");
    assert_eq!(tree.range(&0, &u64::MAX)?, all(&rows), "{name}");
    assert_eq!(tree.get(&1)?.as_deref(), Some("updated 1"), "{name}");
    assert_eq!(tree.get(&7)?, None, "{name}");
    assert_eq!(tree.get(&1010)?.as_deref(), Some("late 1010"), "{name}");
    assert_eq!(
        tree.range(&80, &1001)?,
        rows.range(80..=1001)
            .map(|(k, v)| (*k, v.clone()))
            .collect::<Vec<_>>(),
        "{name}"
    );
    let mut pin = tree.read_session(CachePolicy::Disabled)?;
    assert_eq!(pin.range(&0, &u64::MAX)?, all(&rows), "{name}");
    drop(pin);
    // A schema number other than the stored one is refused.
    assert!(Durable::<F>::open(&store, 8).is_err(), "{name}");

    // The old tree accepts a publication, and the result survives a reopen.
    let changes = vec![
        put(2, "new"),
        MapChange::Remove { key: 1 },
        put(5000, "new"),
    ];
    rows.insert(2, "new 2".to_owned());
    rows.remove(&1);
    rows.insert(5000, "new 5000".to_owned());
    assert_eq!(tree.publish(3, changes)?, 4, "{name}");
    drop(tree);
    let tree = Durable::<F>::open(&store, 7)?;
    assert_eq!(tree.generation(), 4, "{name}");
    assert_eq!(tree.range(&0, &u64::MAX)?, all(&rows), "{name}");
    Ok(())
}

fn write_durable<F: SnapshotFormat>(name: &str) -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let store = dir.path().join(name);
    let mut tree = Durable::<F>::open(&store, 7)?;
    let mut generation = 0;
    for changes in durable_history() {
        generation = tree.publish(generation, changes)?;
    }
    drop(tree);
    let written = files(&store)?;
    let expected = files(&durable_fixtures().join(name))?;
    assert_eq!(
        written.keys().collect::<Vec<_>>(),
        expected.keys().collect::<Vec<_>>(),
        "{name}"
    );
    for (file, bytes) in &expected {
        assert!(
            written[file] == *bytes,
            "{name}/{file} differs from the fixture"
        );
    }
    Ok(())
}

#[test]
fn the_current_reader_opens_durable_trees_written_by_cc86a31() -> io::Result<()> {
    read_durable::<Json>("durable.json")?;
    read_durable::<MessagePack>("durable.msgpack")?;
    read_durable::<Postcard>("durable.postcard")
}

/// See `the_current_writer_reproduces_the_bytes_of_e787f40` for what a failure means.
#[test]
fn the_current_writer_reproduces_the_durable_bytes_of_cc86a31() -> io::Result<()> {
    write_durable::<Json>("durable.json")?;
    write_durable::<MessagePack>("durable.msgpack")?;
    write_durable::<Postcard>("durable.postcard")
}

/// How a write batch reaches the store.
#[derive(Clone, Copy, Debug)]
enum Commit {
    Plain,
    Buffered,
    InlineHistory,
}

fn commit<F: SnapshotFormat>(
    batch: WriteBatch<'_, u64, String, F>,
    how: Commit,
) -> io::Result<u64> {
    let bytes = NonZeroUsize::new(64 * 1024).expect("not zero");
    match how {
        Commit::Plain => batch.commit(),
        Commit::Buffered => batch.commit_buffered(bytes),
        Commit::InlineHistory => batch.commit_inline_history(bytes),
    }
}

/// A tree written by cc86a31 takes two write batches of the current version,
/// and after each restart it holds the old rows with the staged changes.
fn batch_durable<F: SnapshotFormat>(name: &str, how: Commit) -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let store = dir.path().join(name);
    copy(&durable_fixtures().join(name), &store)?;
    let mut rows = durable_rows();
    let all = |rows: &BTreeMap<u64, String>| -> Vec<(u64, String)> {
        rows.iter().map(|(k, v)| (*k, v.clone())).collect()
    };
    let tag = format!("{name} {how:?}");

    // A batch against the generation the old version left.
    let mut tree = Durable::<F>::open(&store, 7)?;
    let mut batch = tree.begin_write();
    let staged: [(u64, Option<&str>); 10] = [
        (3, Some("replaced")),  // a row of the first old publication
        (1, Some("replaced")),  // a row the old version had updated
        (7, Some("restored")),  // a key the old version had removed
        (0, Some("before")),    // below every old key
        (2000, Some("after")),  // above every old key
        (500, Some("between")), // in the gap between the old runs
        (45, None),             // an old row
        (1010, None),           // the last old row
        (9999, None),           // a key that was never there
        (14, None),             // a key the old version had removed
    ];
    for (key, change) in staged {
        match change {
            Some(text) => {
                batch.put(key, format!("{text} {key}"));
                rows.insert(key, format!("{text} {key}"));
            }
            None => {
                batch.remove(key);
                rows.remove(&key);
            }
        }
    }
    // The last operation for a key wins, in both directions.
    batch.put(50, "first 50".to_owned());
    batch.put(50, "second 50".to_owned());
    rows.insert(50, "second 50".to_owned());
    batch.put(60, "gone 60".to_owned());
    batch.remove(60);
    rows.remove(&60);
    batch.remove(61);
    batch.put(61, "kept 61".to_owned());
    rows.insert(61, "kept 61".to_owned());
    // Before the commit, the batch reads the old rows through its changes.
    assert_eq!(batch.get(&3)?.as_deref(), Some("replaced 3"), "{tag}");
    assert_eq!(batch.get(&4)?.as_deref(), Some("value 4"), "{tag}");
    assert_eq!(batch.get(&1010)?, None, "{tag}");
    assert_eq!(batch.range(&0, &u64::MAX)?, all(&rows), "{tag}");
    assert_eq!(commit(batch, how)?, 4, "{tag}");
    assert_eq!(tree.range(&0, &u64::MAX)?, all(&rows), "{tag}");
    drop(tree);

    let mut tree = Durable::<F>::open(&store, 7)?;
    assert_eq!(tree.generation(), 4, "{tag}");
    assert_eq!(tree.len(), rows.len() as u64, "{tag}");
    assert_eq!(tree.range(&0, &u64::MAX)?, all(&rows), "{tag}");
    assert_eq!(
        tree.read_session(CachePolicy::Disabled)?
            .range(&0, &u64::MAX)?,
        all(&rows),
        "{tag}"
    );

    // A batch over a snapshot, large enough to split the old leaves.
    let mut batch = tree.begin_snapshot_write(CachePolicy::Disabled)?;
    for key in 100..900 {
        batch.put(key, format!("wide {key}"));
        rows.insert(key, format!("wide {key}"));
    }
    for key in 1..=30 {
        batch.remove(key);
        rows.remove(&key);
    }
    assert_eq!(batch.range(&0, &u64::MAX)?, all(&rows), "{tag}");
    assert_eq!(commit(batch, how)?, 5, "{tag}");
    drop(tree);

    let mut tree = Durable::<F>::open(&store, 7)?;
    assert_eq!(tree.generation(), 5, "{tag}");
    assert_eq!(tree.len(), rows.len() as u64, "{tag}");
    assert_eq!(tree.range(&0, &u64::MAX)?, all(&rows), "{tag}");
    for key in [0, 1, 31, 45, 50, 60, 61, 500, 899, 1000, 1010, 2000] {
        assert_eq!(tree.get(&key)?, rows.get(&key).cloned(), "{tag} key {key}");
    }

    // A batch that is rolled back, and one that is dropped, change nothing.
    let mut batch = tree.begin_write();
    batch.put(31, "never 31".to_owned());
    batch.remove(2000);
    batch.rollback();
    tree.begin_write().put(32, "never 32".to_owned());
    drop(tree);
    let tree = Durable::<F>::open(&store, 7)?;
    assert_eq!(tree.generation(), 5, "{tag}");
    assert_eq!(tree.range(&0, &u64::MAX)?, all(&rows), "{tag}");
    assert!(Durable::<F>::open(&store, 8).is_err(), "{tag}");
    Ok(())
}

#[test]
fn write_batches_update_durable_trees_written_by_cc86a31() -> io::Result<()> {
    for how in [Commit::Plain, Commit::Buffered, Commit::InlineHistory] {
        batch_durable::<Json>("durable.json", how)?;
        batch_durable::<MessagePack>("durable.msgpack", how)?;
        batch_durable::<Postcard>("durable.postcard", how)?;
    }
    Ok(())
}
