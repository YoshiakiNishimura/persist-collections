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

#[test]
fn grouped_inserts_preserve_frames_and_recovery() -> io::Result<()> {
    for policy in [Rebuild, Saved, WalDelta] {
        let dir = tempfile::tempdir()?;
        let mut db = IndexedWal::<Json>::open(dir.path(), policy)?;
        assert!(db.insert_group([])?.is_empty());
        assert!(!dir.path().join("changes.wal").exists());
        db.insert("red".into())?;
        db.checkpoint()?;
        assert_eq!(db.insert_group(["blue".into(), "red".into()])?, [2, 3]);
        assert!(db.delete(2)?);
        assert_eq!(db.insert_group(["blue".into()])?, [4]);
        drop(db);
        check(dir.path(), &[(1, "red"), (3, "red"), (4, "blue")])?;
    }
    Ok(())
}

#[test]
#[ignore = "release benchmark with durable sync"]
fn local_group_latency() -> io::Result<()> {
    let width: usize = std::env::var("GROUP_SIZE").unwrap().parse().unwrap();
    let dir = tempfile::tempdir()?;
    let mut db = IndexedWal::<Json>::open(dir.path(), Rebuild)?;
    db.insert("warm".into())?;
    let mut times = Vec::new();
    let start = std::time::Instant::now();
    for _ in 0..256 / width {
        let t = std::time::Instant::now();
        if width == 1 {
            db.insert("payload".into())?;
        } else {
            assert_eq!(
                db.insert_group((0..width).map(|_| "payload".into()))?.len(),
                width
            );
        }
        times.push(t.elapsed().as_micros());
    }
    let total = start.elapsed().as_secs_f64();
    drop(db);
    let db = IndexedWal::<Json>::open(dir.path(), Rebuild)?;
    assert_eq!(db.records()?.source().next_id(), 258);
    times.sort_unstable();
    println!(
        "wal-{width},256,{:.3},{:.1},{},{}",
        total * 1000.,
        256. / total,
        times[(times.len() - 1) / 2],
        times[times.len() - 1]
    );
    Ok(())
}

#[test]
fn group_bytes_equal_single_frames_at_every_tail_cut() -> io::Result<()> {
    let reference = tempfile::tempdir()?;
    let mut single = IndexedWal::<Json>::open(reference.path(), Rebuild)?;
    let mut ends = vec![];
    let log = reference.path().join("changes.wal");
    for text in ["red", "blue", "red"] {
        single.insert(text.into())?;
        ends.push(fs::metadata(&log)?.len() as usize);
    }
    let bytes = fs::read(log)?;
    let dir = tempfile::tempdir()?;
    let mut group = IndexedWal::<Json>::open(dir.path(), Rebuild)?;
    group.insert_group(["red".into(), "blue".into(), "red".into()])?;
    drop(group);
    let grouped = dir.path().join("changes.wal");
    assert_eq!(fs::read(&grouped)?, bytes);
    for cut in 0..=bytes.len() {
        fs::write(&grouped, &bytes[..cut])?;
        let db = IndexedWal::<Json>::open(dir.path(), Rebuild)?;
        assert_eq!(
            db.recovery().sequence,
            ends.partition_point(|&end| end <= cut) as u64
        );
    }
    Ok(())
}

#[test]
fn rejected_group_does_not_consume_ids_or_publish_a_prefix() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = IndexedWal::<Json>::open(dir.path(), Rebuild)?;
    let err = db
        .insert_group((0..3).map(|_| "x".repeat(6 * 1024 * 1024)))
        .unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
    assert!(!dir.path().join("changes.wal").exists());
    assert_eq!(db.insert("blue".into())?, 1);
    Ok(())
}

#[test]
#[cfg(target_os = "linux")]
#[ignore = "release: synced WAL write calls"]
fn frame_io_latency() -> io::Result<()> {
    let writes = || -> io::Result<u64> {
        Ok(fs::read_to_string("/proc/self/io")?
            .lines()
            .find_map(|s| s.strip_prefix("syscw: "))
            .unwrap()
            .parse()
            .unwrap())
    };
    for width in [1, 16] {
        let dir = tempfile::tempdir()?;
        let mut db = IndexedWal::<Json>::open(dir.path(), Rebuild)?;
        db.reuse_sync_workers(std::env::var("WAL_WORKERS").as_deref() == Ok("new"));
        db.insert("warm".into())?;
        let text = "x".repeat(16384);
        let mut times = Vec::new();
        let before = writes()?;
        for _ in 0..64 {
            let start = std::time::Instant::now();
            if width == 1 {
                db.insert(text.clone())?;
            } else {
                assert_eq!(
                    db.insert_group((0..width).map(|_| text.clone()))?.len(),
                    width
                );
            }
            times.push(start.elapsed().as_nanos() as u64);
        }
        let calls = writes()? - before;
        let total = times.iter().sum::<u64>() as f64;
        times.sort_unstable();
        drop(db);
        let db = IndexedWal::<Json>::open(dir.path(), Rebuild)?;
        let rows = db.records()?.source().restrict(..);
        assert_eq!(rows.len(), 1 + 64 * width);
        for (i, r) in rows[1..].iter().enumerate() {
            assert_eq!((r.id(), r.text()), (i as u64 + 2, text.as_str()));
        }
        println!(
            "frame,{width},{},{:.3},{:.1},{},{},{},{calls}",
            64 * width,
            total / 1e6,
            (64 * width) as f64 * 1e9 / total,
            times[31] / 1000,
            times[60] / 1000,
            times[63] / 1000
        );
    }
    Ok(())
}

#[test]
#[ignore = "release: dense locally synced WAL groups"]
fn dense_group_latency() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = IndexedWal::<Json>::open(dir.path(), Rebuild)?;
    db.insert("warm".into())?;
    let mut times = Vec::new();
    const WIDTH: u64 = 65536;
    for i in 0..8 {
        let start = std::time::Instant::now();
        let ids = db.insert_group((0..WIDTH).map(|_| String::new()))?;
        times.push(start.elapsed().as_nanos() as u64);
        let first = 2 + i * WIDTH;
        assert!(ids.into_iter().eq(first..first + WIDTH));
    }
    times.sort_unstable();
    let total = times.iter().sum::<u64>() as f64;
    println!(
        "dense,{},{:.3},{:.1},{},{}",
        WIDTH * 8,
        total / 1e6,
        (WIDTH * 8) as f64 * 1e9 / total,
        times[3] / 1000,
        times[7] / 1000
    );
    drop(db);
    let db = IndexedWal::<Json>::open(dir.path(), Rebuild)?;
    let rows = db.records()?.source().restrict(..);
    assert_eq!(rows.len() as u64, 1 + WIDTH * 8);
    for (i, row) in rows[1..].iter().enumerate() {
        assert_eq!((row.id(), row.text()), (i as u64 + 2, ""));
    }
    Ok(())
}

#[cfg(unix)]
#[test]
fn pooled_sync_toggle_preserves_checkpoint_and_replay() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = IndexedWal::<Json>::open(dir.path(), Rebuild)?;
    for i in 0..4 {
        db.reuse_sync_workers(i != 2);
        db.insert(format!("item-{i}"))?;
        if i == 1 {
            db.checkpoint()?;
        }
    }
    drop(db);
    check(
        dir.path(),
        &[(1, "item-0"), (2, "item-1"), (3, "item-2"), (4, "item-3")],
    )
}
