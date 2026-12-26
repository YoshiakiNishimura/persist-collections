#![cfg(all(feature = "json", feature = "checksum"))]
use persist_collections::{
    Auto, FullScan, HashLookup, Histogram,
    IndexRecovery::{self, Saved, WalDelta},
    IndexedWal, Json,
    Maintenance::{self, *},
    NoStatistics, OrderedRange,
    RecordPredicate::*,
    restrict,
};
use std::{fs, io};

fn check(db: &IndexedWal<Json>, stale: &Histogram) -> io::Result<()> {
    let rows = db.records()?;
    for p in [
        TextEq("new"),
        TextEq("gone"),
        IdBetween(1..=2),
        IdBetween(2..=4).and(TextEq("new")),
    ] {
        let expected =
            || restrict(rows.source(), p.clone().using(FullScan)).map(|(id, r)| (id, r.text()));
        macro_rules! verify {
            ($strategy:expr) => {
                assert!(
                    expected()
                        .eq(restrict(rows, p.clone().using($strategy))
                            .map(|(id, r)| (id, r.text())))
                )
            };
        }
        // Manual paths ignore estimates. Only Auto observes the statistics axis.
        verify!(FullScan);
        verify!(OrderedRange);
        verify!(HashLookup);
        verify!(Auto);
        verify!(Auto.with_statistics(stale));
        verify!(Auto.with_statistics(&NoStatistics));
    }
    Ok(())
}

#[test]
fn every_policy_pair_and_cross_policy_restart() -> io::Result<()> {
    for writer in [Saved, WalDelta, IndexRecovery::Rebuild] {
        for maintenance in [Immediate, Deferred, Maintenance::Rebuild] {
            let dir = tempfile::tempdir()?;
            let path = dir.path();
            let mut db = IndexedWal::<Json>::open(path, writer)?;
            db.set_maintenance(maintenance)?;
            db.insert("gone".into())?;
            let stale = Histogram::analyze(db.records()?);
            db.checkpoint()?;
            db.insert("new".into())?;
            db.delete(1)?;
            db.insert("new".into())?;
            check(&db, &stale)?;
            let dirty = maintenance == Deferred && writer != Saved;
            assert_eq!(db.records()?.pending_count() != 0, dirty);
            assert_eq!(
                Auto.explain(db.records()?, &TextEq("new"))
                    .hash_candidates
                    .is_none(),
                dirty
            );
            assert!(db.index_save_error().is_none());
            drop(db);
            // Crash in the next frame, before a complete header exists.
            let log = path.join("changes.wal");
            let mut bytes = fs::read(&log)?;
            bytes.extend_from_slice(b"PCW");
            fs::write(&log, bytes)?;
            for reader in [Saved, WalDelta, IndexRecovery::Rebuild] {
                let db = IndexedWal::<Json>::open(path, reader)?;
                assert_eq!(db.recovery().sequence, 4);
                assert_eq!(
                    db.recovery().loaded_index,
                    reader == writer && reader != IndexRecovery::Rebuild
                );
                assert_eq!(db.records()?.pending_count(), 0);
                assert_eq!(
                    restrict(db.records()?, TextEq("new").using(HashLookup))
                        .map(|(id, _)| id)
                        .collect::<Vec<_>>(),
                    [2, 3]
                );
                check(&db, &stale)?;
            }
        }
    }
    Ok(())
}
