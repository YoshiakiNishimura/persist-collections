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

use persist_collections::ReplicationUnit::*;
#[test]
fn all_units_and_backends() -> io::Result<()> {
    for kind in [Snapshot, Wal, CowBTree] {
        for policy in [Majority3, Majority5] {
            for unit in [Whole, Page, Log, Differential] {
                let tmp = tempfile::tempdir()?;
                let root = tmp.path();
                let mut db = ReplicatedStore::<Json>::create_with_unit(
                    root,
                    StoreOptions::new(kind),
                    policy,
                    unit,
                )?;
                db.insert("x".repeat(9000))?;
                db.insert("second".into())?;
                db.delete(1)?;
                drop(db);
                let dir = latest(root);
                fs::remove_file(dir.join("0"))?;
                if unit != Whole {
                    fs::write(dir.join("part-0-1"), b"wrong")?;
                    if policy == Majority5 {
                        fs::remove_file(dir.join("part-0-2"))?;
                    }
                }
                let mut db = ReplicatedStore::<Json>::open(root)?;
                assert_eq!(db.unit(), unit);
                assert_eq!(db.view()?.restrict(TextEq("second"))?[0].id(), 2);
                assert_eq!(db.insert("third".into())?, 3);
                db.checkpoint()?;
                db.set_unit(if unit == Whole { Log } else { Whole })?;
                db.migrate(if kind == Wal { CowBTree } else { Wal })?;
                drop(db);
                let db = ReplicatedStore::<Json>::open(root)?;
                assert_eq!(db.view()?.restrict(TextEq("third"))?[0].id(), 3);
            }
        }
    }
    Ok(())
}

#[test]
fn pages_share_only_unchanged_slots() -> io::Result<()> {
    use std::os::unix::fs::MetadataExt;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let mut data = vec![3; 8193];
    let mut db = ReplicatedBytes::create_with_unit(root, Majority3, Page, &data)?;
    let dir = latest(root);
    let same = fs::metadata(dir.join("part-0-0"))?.ino();
    let changed = fs::metadata(dir.join("part-1-0"))?.ino();
    data[4100] = 5;
    db.write(&data)?;
    let dir = latest(root);
    assert_eq!(fs::metadata(dir.join("part-0-0"))?.ino(), same);
    assert_ne!(fs::metadata(dir.join("part-0-1"))?.ino(), same);
    assert_ne!(fs::metadata(dir.join("part-1-0"))?.ino(), changed);
    fs::remove_file(dir.join("part-1-0"))?;
    fs::remove_file(dir.join("part-0-1"))?;
    fs::remove_file(dir.join("part-2-2"))?;
    assert_eq!(db.read()?, data);
    db.repair()?;
    let dir = latest(root);
    fs::remove_file(dir.join("part-0-0"))?;
    fs::remove_file(dir.join("part-0-1"))?;
    assert!(db.read().is_err());
    Ok(())
}

#[test]
fn bounded_log_and_base_relative_delta() -> io::Result<()> {
    for unit in [Log, Differential] {
        let tmp = tempfile::tempdir()?;
        let mut data = vec![4; 9000];
        let mut db = ReplicatedBytes::create_with_unit(tmp.path(), Majority3, unit, &data)?;
        for n in 1..=35 {
            data[333] = n;
            db.write(&data)?;
            let dir = latest(tmp.path());
            let edits = if unit == Log { n % 33 } else { 1 };
            assert_eq!(fs::read_dir(&dir)?.count(), 3 * (edits as usize + 2));
            if edits > 0 {
                assert_eq!(
                    fs::metadata(dir.join(format!("part-{edits}-0")))?.len(),
                    if unit == Differential && n == 4 {
                        16
                    } else {
                        17
                    }
                );
            }
            assert_eq!(db.read()?, data);
        }
        for value in [b"".as_slice(), b"a", b"ab", b"a", b"a", b""] {
            db.write(value)?;
            assert_eq!(db.read()?, value);
        }
    }
    Ok(())
}
