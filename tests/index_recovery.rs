#![cfg(all(feature = "json", feature = "checksum"))]
use persist_collections::{
    Auto, FullScan, HashLookup,
    IndexRecovery::{self, *},
    IndexedWal, Json, OrderedRange,
    RecordPredicate::*,
    WalFormat, restrict,
};
use std::{fs, io, path::Path};

fn check(path: &Path, expected: &[(u64, &str)]) -> io::Result<()> {
    for policy in [Saved, Rebuild, WalDelta] {
        let db = IndexedWal::<Json>::open(path, policy)?;
        let rows = db.records()?;
        assert_eq!(
            rows.source()
                .restrict(..)
                .iter()
                .map(|r| (r.id(), r.text()))
                .collect::<Vec<_>>(),
            expected
        );
        for p in [
            TextEq("red"),
            TextEq("blue"),
            TextEq("missing"),
            IdBetween(2..=3).and(TextEq("red")),
        ] {
            let reference =
                || restrict(rows.source(), p.clone().using(FullScan)).map(|(id, r)| (id, r.text()));
            assert!(
                reference()
                    .eq(restrict(rows, p.clone().using(HashLookup)).map(|(id, r)| (id, r.text())))
            );
            assert!(
                reference().eq(restrict(rows, p.clone().using(Auto)).map(|(id, r)| (id, r.text())))
            );
            assert!(reference().eq(restrict(rows,p.clone().using(OrderedRange)).map(|(id,r)|(id,r.text()))));
        }
    }
    Ok(())
}

fn roundtrip<F: WalFormat>(policy: IndexRecovery) -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = IndexedWal::<F>::open(dir.path(), policy)?;
    db.insert("red".into())?;
    db.insert("blue".into())?;
    db.checkpoint()?;
    assert!(db.delete(1)?);
    assert!(!db.delete(1)?);
    db.insert("red".into())?;
    assert!(db.index_save_error().is_none());
    drop(db);
    let db = IndexedWal::<F>::open(dir.path(), policy)?;
    assert_eq!(db.recovery().sequence, 4);
    assert_eq!(db.recovery().loaded_index, policy != Rebuild);
    assert_eq!(
        db.recovery().index_deltas,
        if policy == WalDelta { 2 } else { 0 }
    );
    assert_eq!(
        restrict(db.records()?, TextEq("red").using(HashLookup))
            .map(|(id, _)| id)
            .collect::<Vec<_>>(),
        [3]
    );
    Ok(())
}

#[test]
fn roundtrips() -> io::Result<()> {
    for mode in [Saved, Rebuild, WalDelta] {
        roundtrip::<Json>(mode)?;
        #[cfg(feature = "msgpack")]
        roundtrip::<persist_collections::MessagePack>(mode)?;
        #[cfg(feature = "postcard")]
        roundtrip::<persist_collections::Postcard>(mode)?;
    }
    Ok(())
}

#[test]
fn every_tail_cut_and_stale_sidecar() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let path = dir.path();
    let log = path.join("changes.wal");
    let mut db = IndexedWal::<Json>::open(path, WalDelta)?;
    db.insert("red".into())?;
    db.checkpoint()?;
    drop(db);
    let mut db = IndexedWal::<Json>::open(path, Saved)?;
    db.insert("blue".into())?;
    let before = fs::read(&log)?;
    let old_index = fs::read(path.join("secondary.saved"))?;
    db.delete(1)?;
    drop(db);
    let complete = fs::read(&log)?;
    for end in before.len()..complete.len() {
        fs::write(&log, &complete[..end])?;
        check(path, &[(1, "red"), (2, "blue")])?;
    }
    fs::write(&log, &complete)?;
    fs::write(path.join("secondary.saved"), old_index)?;
    check(path, &[(2, "blue")])?;
    // A new commit must replace, not append to, the torn tail.
    fs::write(&log, &complete[..complete.len() - 1])?;
    let mut db = IndexedWal::<Json>::open(path, WalDelta)?;
    assert_eq!(db.insert("red".into())?, 3);
    drop(db);
    check(path, &[(1, "red"), (2, "blue"), (3, "red")])
}

#[test]
fn checkpoint_before_truncation_and_bad_caches() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let path = dir.path();
    let log = path.join("changes.wal");
    let mut db = IndexedWal::<Json>::open(path, WalDelta)?;
    db.insert("red".into())?;
    let retained = fs::read(&log)?;
    db.checkpoint()?;
    drop(db);
    fs::write(&log, &retained)?;
    check(path, &[(1, "red")])?;
    let mut db = IndexedWal::<Json>::open(path, Saved)?;
    db.insert("blue".into())?;
    drop(db);
    for name in ["secondary.base", "secondary.saved"] {
        let file = path.join(name);
        let bytes = fs::read(&file)?;
        fs::write(&file, &bytes[..bytes.len() / 2])?;
        check(path, &[(1, "red"), (2, "blue")])?;
        fs::remove_file(file)?;
        check(path, &[(1, "red"), (2, "blue")])?;
    }
    let mut bytes = fs::read(&log)?;
    *bytes.last_mut().unwrap() ^= 1;
    fs::write(&log, bytes)?;
    for policy in [Saved, Rebuild, WalDelta] {
        assert!(IndexedWal::<Json>::open(path, policy).is_err());
    }
    Ok(())
}

#[test]
fn same_sequence_wrong_content_and_cache_write_failure() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let other = tempfile::tempdir()?;
    for (path, text) in [(dir.path(), "red"), (other.path(), "blue")] {
        let mut db = IndexedWal::<Json>::open(path, Saved)?;
        db.insert(text.into())?;
    }
    let file = dir.path().join("secondary.saved");
    fs::copy(other.path().join("secondary.saved"), &file)?;
    assert!(
        !IndexedWal::<Json>::open(dir.path(), Saved)?
            .recovery()
            .loaded_index
    );
    check(dir.path(), &[(1, "red")])?;
    fs::remove_file(&file)?;
    fs::create_dir(&file)?;
    let mut db = IndexedWal::<Json>::open(dir.path(), Saved)?;
    assert_eq!(db.insert("blue".into())?, 2);
    assert!(db.index_save_error().is_some());
    drop(db);
    check(dir.path(), &[(1, "red"), (2, "blue")])
}
