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
