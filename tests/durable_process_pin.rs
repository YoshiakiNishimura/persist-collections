#![cfg(feature = "postcard")]
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
use std::io;

type Tree = DurableBPlusTree<u64, u64, Postcard>;

#[test]
fn process_pin() -> io::Result<()> {
    const VAR: &str = "PC_SESSION_WRITER_DIR";
    if let Some(dir) = std::env::var_os(VAR) {
        let mut writer = Tree::open(dir, 1)?;
        let mut tx = writer.begin_write();
        tx.put(1, 42);
        tx.commit()?;
        writer.compact(writer.generation())?;
        use persist_collections::HistoryGcStrategy::*;
        for strategy in [Watermark, ReferenceCounting, MarkAndSweep] {
            let gc = writer
                .collect_history_with(strategy, persist_collections::HistoryGcPolicy::Eager)?;
            assert_eq!(gc.oldest_active, Some(1));
            assert_eq!(gc.files_removed, 0);
        }
        assert_eq!(
            writer.compact(writer.generation()).unwrap_err().kind(),
            io::ErrorKind::WouldBlock
        );
        return Ok(());
    }
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    db.load_sorted(0, [(1, 9)])?;
    let mut snapshot = db.read_session(CachePolicy::Disabled)?;
    let mut other = Tree::open(dir.path(), 1)?;
    let mut tx = other.begin_transaction(
        persist_collections::ConcurrencyControl::VersionHistory,
        CachePolicy::Disabled,
    )?;
    assert_eq!(tx.get(&1)?, Some(9));
    let child = std::process::Command::new(std::env::current_exe()?)
        .args(["--exact", "process_pin"])
        .env(VAR, dir.path())
        .status()?;
    assert!(child.success());
    assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    db.refresh()?;
    assert_eq!(db.get(&1)?, Some(42));
    assert_eq!(snapshot.get(&1)?, Some(9));
    Ok(())
}

#[test]
fn crashed_reader_releases_pin() -> io::Result<()> {
    use persist_collections::{ConcurrencyControl::VersionHistory, HistoryGcPolicy::Eager};
    use std::io::{BufRead, Write};
    use std::process::Stdio;
    const VAR: &str = "PC_CRASHED_PIN_DIR";
    if let Some(path) = std::env::var_os(VAR) {
        let mut db = Tree::open(path, 1)?;
        let _live = db.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        println!("PIN_READY");
        io::stdout().flush()?;
        io::stdin().read_line(&mut String::new())?;
        return Ok(());
    }
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    let mut reader = std::process::Command::new(std::env::current_exe()?)
        .args(["--exact", "crashed_reader_releases_pin", "--nocapture"])
        .env(VAR, dir.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let output = io::BufReader::new(reader.stdout.take().unwrap());
    assert!(
        output
            .lines()
            .map_while(Result::ok)
            .any(|s| s.contains("PIN_READY"))
    );
    db.load_sorted(0, [(1, 9)])?;
    assert_eq!(db.collect_history(Eager)?.oldest_active, Some(0));
    reader.kill()?;
    reader.wait()?;
    let gc = db.collect_history(Eager)?;
    assert_eq!((gc.oldest_active, gc.files_removed), (None, 1));
    assert!(!dir.path().join("history/0.pin").exists());
    assert_eq!(db.get(&1)?, Some(9));
    Ok(())
}

#[test]
fn lock_probe_never_treats_an_error_as_a_free_pin() {
    use persist_collections_proof_kernel::history_gc::pin_probe;
    for old in [None, Some(0), Some(7), Some(u64::MAX)] {
        for g in [0, 4, 7, u64::MAX] {
            assert_eq!(pin_probe(old, g, Err("failure")), Err("failure"));
            assert_eq!(pin_probe::<()>(old, g, Ok(true)), Ok((false, old)));
            assert_eq!(
                pin_probe::<()>(old, g, Ok(false)),
                Ok((true, Some(old.map_or(g, |n| n.min(g)))))
            );
        }
    }
}
