#![cfg(all(unix, feature = "json", feature = "checksum"))]
use persist_collections::{
    Json, Persistence::*, RecordPredicate::TextEq, ReplicatedBytes, ReplicatedStore,
    Replication::*, StoreOptions,
};
use std::{fs, io, path::Path};

fn latest(root: &Path) -> std::path::PathBuf {
    fs::read_dir(root)
        .unwrap()
        .flatten()
        .filter(|e| e.file_name().to_string_lossy().starts_with("gen-"))
        .map(|e| e.path())
        .max()
        .unwrap()
}

#[test]
fn every_backend_votes_whole_generations() -> io::Result<()> {
    for kind in [Snapshot, Wal, CowBTree] {
        for policy in [Majority3, Majority5] {
            let dir = tempfile::tempdir()?;
            let path = dir.path();
            let mut db = ReplicatedStore::<Json>::create(path, StoreOptions::new(kind), policy)?;
            assert!(ReplicatedStore::<Json>::open(path).is_err());
            db.insert("gone".into())?;
            db.checkpoint()?;
            let stale = fs::read(latest(path).join("0"))?;
            db.insert("keep".into())?;
            assert!(db.delete(1)?);
            let gen_no = db.generation();
            drop(db);
            let active = latest(path);
            fs::write(active.join("0"), stale)?;
            if policy == Majority5 {
                fs::remove_file(active.join("4"))?;
            }
            let mut db = ReplicatedStore::<Json>::open(path)?;
            assert_eq!(db.generation(), gen_no);
            assert_eq!(db.view()?.options().persistence, kind);
            assert!(db.view()?.restrict(TextEq("gone"))?.is_empty());
            assert_eq!(db.view()?.restrict(TextEq("keep"))?[0].id(), 2);
            db.repair()?;
            assert_eq!(fs::read_dir(latest(path))?.count(), policy.width());
            assert_eq!(db.insert("after".into())?, 3);
            let to = if kind == Wal { CowBTree } else { Wal };
            db.migrate(to)?;
            drop(db);
            fs::remove_file(latest(path).join("1"))?;
            let db = ReplicatedStore::<Json>::open(path)?;
            assert_eq!(db.view()?.options().persistence, to);
            assert_eq!(db.view()?.restrict(TextEq("after"))?[0].id(), 3);
        }
    }
    Ok(())
}

#[test]
fn metadata_no_fallback_and_unpublished_staging() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let path = dir.path();
    let mut set = ReplicatedBytes::create(path, Majority3, b"old")?;
    let old = latest(path);
    let stale = fs::read(old.join("0"))?;
    set.write(b"confirmed")?;
    drop(set);
    // Recreate a crash before old-generation GC plus an uncommitted stage.
    fs::create_dir(&old)?;
    for i in 0..3 {
        fs::write(old.join(i.to_string()), &stale)?;
    }
    fs::create_dir(path.join(".replica-stage-partial"))?;
    let active = latest(path);
    fs::File::create(active.join("1"))?.set_len(1 << 32)?;
    assert_eq!(ReplicatedBytes::open(path)?.read()?, b"confirmed");
    fs::remove_file(active.join("2"))?;
    assert!(ReplicatedBytes::open(path).is_err());
    assert!(old.exists());
    Ok(())
}
