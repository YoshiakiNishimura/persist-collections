#![cfg(all(feature = "json", feature = "checksum"))]
use persist_collections::{
    AccessPath, HashUnavailable, IndexRecovery, Json, Maintenance,
    Persistence::{self, *},
    RecordPredicate::*,
    RecordStore,
    SearchMode::*,
    StatisticsMode::*,
    StoreOptions, WalFormat,
};
use std::{
    fs, io,
    path::{Path, PathBuf},
};

fn location(parent: &Path, kind: Persistence) -> PathBuf {
    if kind == Snapshot {
        parent.join("records")
    } else {
        parent.to_owned()
    }
}

fn assert_queries<F: WalFormat>(db: &mut RecordStore<F>, dirty: bool) -> io::Result<usize> {
    let mut count = 0;
    for stats in [None, Histogram, Exact] {
        db.set_statistics(stats)?;
        for search in [FullScan, OrderedRange, HashLookup, Auto] {
            db.set_search(search);
            let p = TextEq("x").and(IdBetween(2..=5));
            let plan = db.explain(&p)?;
            assert_eq!(plan.hash_candidates.is_none(), dirty);
            assert_eq!(
                plan.hash_unavailable,
                dirty.then_some(HashUnavailable::PendingMaintenance)
            );
            assert_eq!(
                db.explain(&IdBetween::<&str>(1..=2))?.hash_unavailable,
                Some(HashUnavailable::NoEquality)
            );
            if stats == None || (stats == Exact && dirty) {
                assert!(plan.estimated_matches.is_none());
            } else {
                assert_eq!(plan.estimated_matches, Some(2));
            }
            match search {
                FullScan => assert_eq!(plan.path, AccessPath::FullScan),
                OrderedRange => assert_eq!(plan.path, AccessPath::OrderedRange),
                HashLookup => {
                    assert_eq!(
                        plan.path,
                        if dirty {
                            AccessPath::FullScan
                        } else {
                            AccessPath::HashLookup
                        }
                    );
                    assert_eq!(
                        db.explain(&IdBetween::<&str>(2..=3))?.path,
                        AccessPath::FullScan
                    );
                }
                Auto => {}
            }
            let rows = db.restrict(p)?;
            assert_eq!(
                rows.iter().map(|r| (r.id(), r.text())).collect::<Vec<_>>(),
                [(3, "x"), (5, "x")]
            );
            assert!(db.restrict(TextEq("missing"))?.is_empty());
            assert!(
                db.restrict(TextEq("x").and(IdBetween(1..=2)).and(IdBetween(3..=4)))?
                    .is_empty()
            );
            assert_eq!(db.restrict(IdBetween::<&str>(0..=u64::MAX))?.len(), 4);
            count += 1;
        }
    }
    Ok(count)
}

#[test]
fn combinations_and_restart() -> io::Result<()> {
    let mut count = 0;
    for kind in [Snapshot, Wal, CowBTree] {
        for recovery in [
            IndexRecovery::Saved,
            IndexRecovery::Rebuild,
            IndexRecovery::WalDelta,
        ] {
            for maintenance in [
                Maintenance::Immediate,
                Maintenance::Deferred,
                Maintenance::Rebuild,
            ] {
                let dir = tempfile::tempdir()?;
                let path = location(dir.path(), kind);
                let options = StoreOptions {
                    recovery,
                    maintenance,
                    ..StoreOptions::new(kind)
                };
                if kind != Wal && recovery == IndexRecovery::WalDelta {
                    assert_eq!(
                        RecordStore::<Json>::open(&path, options)
                            .err()
                            .unwrap()
                            .kind(),
                        io::ErrorKind::InvalidInput
                    );
                    assert_eq!(fs::read_dir(dir.path())?.count(), 0);
                    continue;
                }
                let mut db = RecordStore::<Json>::open(&path, options)?;
                assert_eq!(
                    RecordStore::<Json>::open(&path, options)
                        .err()
                        .unwrap()
                        .kind(),
                    io::ErrorKind::WouldBlock
                );
                for text in ["x", "gone", "x", "y"] {
                    db.insert(text.into())?;
                }
                db.checkpoint()?;
                db.set_statistics(Histogram)?;
                assert!(db.delete(2)?);
                assert!(!db.delete(2)?);
                assert_eq!(db.insert("x".into())?, 5);
                assert_eq!(db.restrict(TextEq("x"))?.len(), 3);
                let dirty =
                    maintenance == Maintenance::Deferred && recovery != IndexRecovery::Saved;
                assert_queries(&mut db, dirty)?;
                db.flush_index()?;
                assert!(db.index_save_error().is_none());
                drop(db);
                let mut db = RecordStore::<Json>::open(&path, options)?;
                assert_eq!(db.loaded_index(), recovery != IndexRecovery::Rebuild);
                count += assert_queries(&mut db, false)?;
                db.set_maintenance(Maintenance::Deferred)?;
                assert!(db.delete(5)?);
                drop(db);
                let mut db = RecordStore::<Json>::open(&path, StoreOptions::new(kind))?;
                assert_eq!(db.insert("x".into())?, 6);
            }
        }
    }
    assert_eq!(count, 252);
    Ok(())
}

fn check_format<F: WalFormat>() -> io::Result<()> {
    for kind in [Snapshot, Wal, CowBTree] {
        let dir = tempfile::tempdir()?;
        let path = location(dir.path(), kind);
        let opts = StoreOptions {
            recovery: IndexRecovery::Saved,
            search: HashLookup,
            ..StoreOptions::new(kind)
        };
        let mut db = RecordStore::<F>::open(&path, opts)?;
        for i in 1..=19 {
            db.insert(if i == 17 { "猫" } else { "dog" }.into())?;
        }
        drop(db);
        let cache = if kind == Snapshot {
            path.with_added_extension("secondary.saved")
        } else {
            path.join("secondary.saved")
        };
        let stale = fs::read(&cache)?;
        let mut db = RecordStore::<F>::open(&path, opts)?;
        assert!(db.loaded_index());
        assert_eq!(db.restrict(TextEq("猫"))?[0].id(), 17);
        db.delete(17)?;
        drop(db);
        // A deletion leaves the allocation cursor unchanged.
        fs::write(&cache, stale)?;
        let mut db = RecordStore::<F>::open(&path, opts)?;
        assert!(!db.loaded_index());
        assert!(db.restrict(TextEq("猫"))?.is_empty());
        db.set_search(OrderedRange);
        assert_eq!(db.restrict(IdBetween::<&str>(15..=18))?.len(), 3);
        assert!(
            db.visit(TextEq("dog"), |_, _| Err(io::Error::other("stop")))
                .is_err()
        );
        drop(db);
        fs::write(cache, b"torn")?;
        let db = RecordStore::<F>::open(&path, opts)?;
        assert!(!db.loaded_index());
        assert_eq!(db.restrict(TextEq("dog"))?.len(), 18);
    }
    Ok(())
}

#[test]
fn saved_validation_and_native_reads() -> io::Result<()> {
    check_format::<Json>()?;
    #[cfg(feature = "msgpack")]
    check_format::<persist_collections::MessagePack>()?;
    #[cfg(feature = "postcard")]
    check_format::<persist_collections::Postcard>()?;
    Ok(())
}

#[cfg(all(feature = "postcard", feature = "msgpack"))]
#[test]
fn cli_and_common_api_share_storage_and_reject_stale_images() -> io::Result<()> {
    for (kind, strategy) in [
        (Snapshot, "snapshot"),
        (Wal, "wal"),
        (CowBTree, "cow-btree"),
    ] {
        let dir = tempfile::tempdir()?;
        let path = location(dir.path(), kind);
        let opts = StoreOptions {
            recovery: IndexRecovery::Saved,
            search: HashLookup,
            ..StoreOptions::new(kind)
        };
        let mut db = RecordStore::<Json>::open(&path, opts)?;
        db.insert("first".into())?;
        drop(db);
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_persist-collections"))
            .args(["--strategy", strategy])
            .arg(&path)
            .args(["insert", "second"])
            .output()?;
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"2\n");
        let db = RecordStore::<Json>::open(&path, opts)?;
        assert!(!db.loaded_index());
        assert_eq!(db.restrict(TextEq("second"))?[0].id(), 2);
    }
    Ok(())
}

#[test]
fn statistics_never_hide_new_rows_and_saved_failures_are_secondary() -> io::Result<()> {
    for kind in [Snapshot, Wal, CowBTree] {
        let dir = tempfile::tempdir()?;
        let path = location(dir.path(), kind);
        let opts = StoreOptions {
            recovery: IndexRecovery::Saved,
            ..StoreOptions::new(kind)
        };
        let mut db = RecordStore::<Json>::open(&path, opts)?;
        db.insert("old".into())?;
        db.set_statistics(Histogram)?;
        let cache = if kind == Snapshot {
            path.with_added_extension("secondary.saved")
        } else {
            path.join("secondary.saved")
        };
        fs::remove_file(&cache)?;
        fs::create_dir(cache)?;
        assert_eq!(db.insert("new".into())?, 2);
        assert!(db.index_save_error().is_some());
        assert_eq!(db.explain(&TextEq("new"))?.estimated_matches, Some(0));
        assert_eq!(db.restrict(TextEq("new"))?[0].id(), 2);
        db.refresh_statistics()?;
        assert_eq!(db.explain(&TextEq("new"))?.estimated_matches, Some(1));
        drop(db);
        let db = RecordStore::<Json>::open(&path, opts)?;
        assert!(!db.loaded_index());
        assert_eq!(db.restrict(TextEq("new"))?[0].id(), 2);
    }
    Ok(())
}
