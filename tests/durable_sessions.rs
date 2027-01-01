#![cfg(feature = "postcard")]
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
use std::{collections::BTreeMap, io};

type Tree = DurableBPlusTree<u64, u64, Postcard>;

#[test]
fn cache_modes_and_bounds_preserve_results() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 11)?;
    assert_eq!(db.read_session(CachePolicy::Disabled)?.get(&0)?, None);
    db.load_sorted(0, (1..4100).map(|i| (i * 2, i)))?;
    for policy in [
        CachePolicy::Disabled,
        CachePolicy::Branches {
            pages: 4,
            bytes: 1024,
        },
        CachePolicy::All {
            pages: 2,
            bytes: 4096,
        },
        CachePolicy::All {
            pages: 100,
            bytes: 210,
        },
        CachePolicy::All {
            pages: 0,
            bytes: 4096,
        },
        CachePolicy::Branches { pages: 8, bytes: 0 },
    ] {
        let mut view = db.read_session(policy)?;
        for k in (0..600).map(|i| i * 7919 % 8300) {
            assert_eq!(view.get(&k)?, db.get(&k)?);
            let s = view.stats();
            match policy {
                CachePolicy::Disabled => assert_eq!((s.hits, s.pages, s.bytes), (0, 0, 0)),
                CachePolicy::All { pages, bytes } | CachePolicy::Branches { pages, bytes } => {
                    assert!(s.pages <= pages && s.bytes <= bytes);
                }
            }
        }
        if matches!(policy, CachePolicy::All { pages: 2, .. }) {
            assert!(view.stats().evictions > 0);
        }
        if matches!(policy, CachePolicy::Branches { pages: 4, .. }) {
            assert!(view.stats().hits > 0);
        }
    }
    Ok(())
}

#[test]
fn large_pages_bypass_small_pool() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut tree = DurableBPlusTree::<u64, String, Postcard>::open(dir.path(), 1)?;
    let large = "大".repeat(8192);
    tree.load_sorted(0, [(1, large.clone())])?;
    let mut view = tree.read_session(CachePolicy::All {
        pages: 10,
        bytes: 1024,
    })?;
    assert_eq!(view.get(&1)?, Some(large));
    assert_eq!(view.stats().pages, 0);
    Ok(())
}

#[test]
fn grouped_changes_match_a_map_across_splits_deletes_and_compaction() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut expected = BTreeMap::new();
    let mut seed = 91u64;
    for round in 0..40 {
        let mut tree = Tree::open(dir.path(), 1)?;
        let mut tx = tree.begin_write();
        for i in 0..350 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let k = (seed >> 32) % 3000;
            if i % 4 == 0 {
                tx.remove(k);
                expected.remove(&k);
            } else {
                tx.put(k, seed);
                expected.insert(k, seed);
            }
            if i % 23 == 0 {
                assert_eq!(tx.get(&k)?, expected.get(&k).copied());
            }
        }
        tx.commit()?;
        if round % 9 == 8 {
            tree.compact(tree.generation())?;
        }
        assert_eq!(tree.len(), expected.len() as u64);
        assert!(
            tree.range(&0, &u64::MAX)?
                .into_iter()
                .eq(expected.iter().map(|(&k, &v)| (k, v)))
        );
    }
    let mut tree = Tree::open(dir.path(), 1)?;
    let mut tx = tree.begin_write();
    for key in expected.keys() {
        tx.remove(*key);
    }
    tx.commit()?;
    assert!(Tree::open(dir.path(), 1)?.is_empty());
    Ok(())
}

#[test]
fn stale_readers_and_writers_cannot_mix_generations() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut a = Tree::open(dir.path(), 1)?;
    a.load_sorted(0, [(1, 3), (2, 5)])?;
    let mut b = Tree::open(dir.path(), 1)?;
    let mut ta = a.begin_write();
    let mut tb = b.begin_write();
    assert_eq!(ta.get(&2)?, Some(5));
    assert_eq!(tb.get(&1)?, Some(3));
    ta.put(1, 9);
    tb.remove(2);
    assert_eq!(tb.get(&2)?, None);
    ta.commit()?;
    assert_eq!(tb.get(&1).unwrap_err().kind(), io::ErrorKind::WouldBlock);
    assert_eq!(tb.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    b.refresh()?;
    let mut tx = b.begin_write();
    tx.put(1, 10);
    tx.rollback();
    assert_eq!(b.get(&1)?, Some(9));
    assert_eq!(b.get(&2)?, Some(5));
    a.compact(a.generation())?;
    assert!(
        matches!(b.read_session(CachePolicy::Disabled),Err(e) if e.kind()==io::ErrorKind::WouldBlock)
    );
    Ok(())
}

#[test]
fn readers_share_lock_and_exclude_writers() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut a = Tree::open(dir.path(), 1)?;
    a.load_sorted(0, [(1, 30)])?;
    let b = Tree::open(dir.path(), 1)?;
    let mut one = a.locked_session(CachePolicy::All {
        pages: 1,
        bytes: 100,
    })?;
    let mut two = b.locked_session(CachePolicy::Disabled)?;
    let lock = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(dir.path().join("anchor.lock"))?;
    assert!(matches!(
        lock.try_lock(),
        Err(std::fs::TryLockError::WouldBlock)
    ));
    assert_eq!(one.get(&1)?, two.get(&1)?);
    drop((one, two));
    lock.try_lock()?;
    Ok(())
}

#[test]
fn range_tracks_local_changes_and_detects_phantoms() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut a = Tree::open(dir.path(), 1)?;
    a.load_sorted(0, [(1, 1), (3, 3), (5, 5)])?;
    let mut b = Tree::open(dir.path(), 1)?;
    let mut tx = a.begin_write();
    tx.put(5, 7);
    tx.remove(3);
    tx.put(2, 8);
    tx.put(2, 9);
    assert_eq!(tx.range(&2, &5)?, [(2, 9), (5, 7)]);
    assert!(tx.range(&6, &5)?.is_empty());
    let mut other = b.begin_write();
    other.put(4, 4);
    other.commit()?;
    assert_eq!(
        tx.range(&2, &5).unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
    assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    assert_eq!(b.range(&1, &5)?, [(1, 1), (3, 3), (4, 4), (5, 5)]);
    Ok(())
}

#[test]
fn repeated_changes_emit_one_final_leaf() -> io::Result<()> {
    let a = tempfile::tempdir()?;
    let b = tempfile::tempdir()?;
    for (dir, count) in [(&a, 10000), (&b, 1)] {
        let mut tree = Tree::open(dir.path(), 1)?;
        let mut tx = tree.begin_write();
        for i in 0..count {
            tx.put(1, i);
            tx.remove(1);
        }
        tx.put(1, 123);
        tx.commit()?;
        assert_eq!(tree.get(&1)?, Some(123));
    }
    assert_eq!(
        std::fs::read(a.path().join("pages.0"))?,
        std::fs::read(b.path().join("pages.0"))?
    );
    Ok(())
}

#[test]
fn snapshot_survives_publish_and_retirement() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut a = Tree::open(dir.path(), 1)?;
    a.load_sorted(0, (0..500).map(|x| (x, x)))?;
    let mut b = Tree::open(dir.path(), 1)?;
    let mut old = a.read_session(CachePolicy::All {
        pages: 4,
        bytes: 4096,
    })?;
    assert_eq!(old.get(&0)?, Some(0));
    let mut tx = b.begin_snapshot_write(CachePolicy::Disabled)?;
    tx.put(2, 20);
    let mut w = a.begin_write();
    w.put(0, 10);
    w.remove(499);
    w.commit()?;
    a.compact(a.generation())?;
    assert_eq!(old.get(&0)?, Some(0));
    assert_eq!(old.get(&499)?, Some(499));
    assert_eq!(tx.range(&0, &2)?, vec![(0, 0), (1, 1), (2, 20)]);
    assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    assert_eq!(
        a.compact(a.generation()).unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
    drop(old);
    a.compact(a.generation())?;
    assert_eq!(a.get(&0)?, Some(10));
    assert_eq!(a.get(&499)?, None);
    Ok(())
}

use persist_collections::ConcurrencyControl::{Generation, KeyRange};

#[test]
fn simultaneous_disjoint_commits() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    db.load_sorted(0, [(0, 0)])?;
    let gate = std::sync::Barrier::new(8);
    std::thread::scope(|scope| {
        for key in 1..=8 {
            let gate = &gate;
            let path = dir.path();
            scope.spawn(move || {
                let mut db = Tree::open(path, 1).unwrap();
                let mut tx = db
                    .begin_transaction(KeyRange, CachePolicy::Disabled)
                    .unwrap();
                assert_eq!(tx.get(&key).unwrap(), None);
                tx.put(key, key);
                gate.wait();
                tx.commit().unwrap();
            });
        }
    });
    db.refresh()?;
    assert_eq!(
        db.range(&0, &8)?,
        (0..=8).map(|k| (k, k)).collect::<Vec<_>>()
    );
    Ok(())
}

#[test]
fn validate_inclusive_gaps_and_writes() -> io::Result<()> {
    for (key, conflict) in [
        (1, false),
        (2, true),
        (3, true),
        (4, true),
        (5, false),
        (8, true),
        (9, true),
        (10, true),
    ] {
        let dir = tempfile::tempdir()?;
        let mut a = Tree::open(dir.path(), 1)?;
        a.load_sorted(0, [(8, 1), (10, 1)])?;
        let mut b = Tree::open(dir.path(), 1)?;
        let mut tx = a.begin_transaction(
            KeyRange,
            CachePolicy::All {
                pages: 16,
                bytes: 4096,
            },
        )?;
        assert!(tx.range(&2, &4)?.is_empty());
        assert!(tx.range(&6, &1)?.is_empty());
        assert_eq!(tx.get(&9)?, None);
        tx.remove(8);
        tx.put(10, 7);
        assert_eq!(tx.get(&10)?, Some(7));
        let mut other = b.begin_write();
        other.put(key, 2);
        other.commit()?;
        if conflict {
            assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
            b.refresh()?;
            assert_eq!(b.get(&10)?, Some(if key == 10 { 2 } else { 1 }));
        } else {
            tx.commit()?;
            assert_eq!(a.get(&key)?, Some(2));
            assert_eq!(a.get(&8)?, None);
            assert_eq!(a.get(&10)?, Some(7));
        }
    }
    Ok(())
}

#[test]
fn reject_write_skew_and_range_deletion() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut a = Tree::open(dir.path(), 1)?;
    a.load_sorted(0, [(1, 1), (2, 1)])?;
    let mut b = Tree::open(dir.path(), 1)?;
    let mut c = Tree::open(dir.path(), 1)?;
    let mut x = a.begin_transaction(KeyRange, CachePolicy::Disabled)?;
    let mut y = b.begin_transaction(KeyRange, CachePolicy::Disabled)?;
    let mut z = c.begin_transaction(KeyRange, CachePolicy::Disabled)?;
    assert_eq!(x.get(&2)?, Some(1));
    assert_eq!(y.get(&1)?, Some(1));
    assert_eq!(z.range(&0, &1)?, vec![(1, 1)]);
    x.remove(1);
    y.remove(2);
    x.commit()?;
    for result in [y.commit(), z.commit()] {
        assert_eq!(result.unwrap_err().kind(), io::ErrorKind::WouldBlock);
    }
    Ok(())
}

#[test]
fn strategy_controls_rebase_across_compaction() -> io::Result<()> {
    for strategy in [Generation, KeyRange] {
        let dir = tempfile::tempdir()?;
        let mut a = Tree::open(dir.path(), 1)?;
        a.load_sorted(0, [(1, 1)])?;
        let mut b = Tree::open(dir.path(), 1)?;
        let mut tx = a.begin_transaction(strategy, CachePolicy::Disabled)?;
        tx.put(2, 2);
        b.compact(b.generation())?;
        if strategy == Generation {
            assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
        } else {
            tx.commit()?;
            assert_eq!(a.get(&2)?, Some(2));
        }
    }
    Ok(())
}

use persist_collections::ConcurrencyControl::VersionHistory;

#[test]
fn history_matches_scans_across_compaction_and_aba() -> io::Result<()> {
    use persist_collections::MapChange::{Associate, Remove};
    for changed in [0, 3, 5, 7, 9, 11, 15, 19] {
        let dir = tempfile::tempdir()?;
        let mut a = Tree::open(dir.path(), 1)?;
        a.load_sorted(0, [(3, 30), (7, 70), (15, 150)])?;
        let mut b = Tree::open(dir.path(), 1)?;
        let mut writer = Tree::open(dir.path(), 1)?;
        let mut history = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        let mut scan = b.begin_transaction(KeyRange, CachePolicy::Disabled)?;
        for tx in [&mut history, &mut scan] {
            tx.get(&11)?;
            tx.range(&3, &9)?;
            tx.remove(15);
        }
        writer.publish(
            writer.generation(),
            [
                Remove { key: 3 },
                Associate { key: 3, value: 30 },
                Associate { key: 5, value: 10 },
                Remove { key: 7 },
            ],
        )?;
        writer.compact(writer.generation())?;
        let mut w = writer.begin_write();
        w.remove(5);
        w.put(7, 70);
        w.put(changed, 99);
        w.commit()?;
        let result = history.commit().map_err(|e| e.kind());
        // On success the committed removal would change scan's input.
        if result.is_ok() {
            assert!(matches!(changed, 0 | 19));
            writer.refresh()?;
            writer.publish(
                writer.generation(),
                [Associate {
                    key: 15,
                    value: 150,
                }],
            )?;
        }
        assert_eq!(
            result.map(|_| ()),
            scan.commit().map(|_| ()).map_err(|e| e.kind())
        );
    }
    Ok(())
}

#[test]
fn history_empty_snapshot_and_bulk_import() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut a = Tree::open(dir.path(), 1)?;
    let mut b = Tree::open(dir.path(), 1)?;
    let mut tx = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    assert!(tx.range(&50, &51)?.is_empty());
    b.load_sorted(0, (0..100).map(|k| (k, k)))?;
    b.compact(b.generation())?;
    assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    Ok(())
}

#[test]
fn history_does_not_rescan_data_pages() -> io::Result<()> {
    use persist_collections::SnapshotFormat;
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    static DECODES: AtomicUsize = AtomicUsize::new(0);
    struct Counting;
    impl SnapshotFormat for Counting {
        fn decode<T: serde::de::DeserializeOwned>(r: impl io::Read) -> io::Result<T> {
            DECODES.fetch_add(1, Relaxed);
            Postcard::decode(r)
        }
        fn encode<T: serde::Serialize + ?Sized>(w: impl io::Write, v: &T) -> io::Result<()> {
            Postcard::encode(w, v)
        }
    }
    let dir = tempfile::tempdir()?;
    let mut a = DurableBPlusTree::<u64, u64, Counting>::open(dir.path(), 1)?;
    a.load_sorted(0, (0..10000).map(|k| (k, k)))?;
    let mut b = Tree::open(dir.path(), 1)?;
    let mut tx = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    assert_eq!(tx.range(&0, &9999)?.len(), 10000);
    tx.range(&0, &20)?;
    tx.get(&8888)?;
    let mut w = b.begin_write();
    w.put(10001, 1);
    w.commit()?;
    DECODES.store(0, Relaxed);
    tx.commit()?;
    // Manifest + root integrity check + index only (no matching blocks).
    assert_eq!(DECODES.load(Relaxed), 3);
    Ok(())
}

#[test]
fn history_corruption_cannot_publish() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut a = Tree::open(dir.path(), 1)?;
    let mut b = Tree::open(dir.path(), 1)?;
    let mut tx = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    tx.put(3, 3);
    b.load_sorted(0, [(1, 1)])?;
    let path = dir.path().join("pages.0");
    let mut raw = std::fs::read(&path)?;
    let magic = raw.windows(8).rposition(|w| w == b"PCDELTA1").unwrap();
    raw[magic - 1] ^= 1;
    std::fs::write(path, raw)?;
    assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::InvalidData);
    b.refresh()?;
    assert_eq!(b.get(&3)?, None);
    assert_eq!(b.get(&1)?, Some(1));
    Ok(())
}

use persist_collections::HistoryGcPolicy::{Eager, Incremental, KeepRecent};

#[test]
fn generation_watermark_and_policies() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut writer = Tree::open(dir.path(), 1)?;
    let mut a = Tree::open(dir.path(), 1)?;
    let mut first = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    first.get(&42)?;
    writer.load_sorted(0, [(1, 1)])?;
    let mut b = Tree::open(dir.path(), 1)?;
    let mut second = b.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    second.range(&41, &43)?;
    for k in [2, 3, 42] {
        let mut w = writer.begin_write();
        w.put(k, k);
        w.commit()?;
    }
    for policy in [Eager, KeepRecent(1), Incremental { max_files: 100 }] {
        let gc = writer.collect_history(policy)?;
        assert_eq!(gc.oldest_active, Some(0));
        assert_eq!(gc.files_removed, 0);
    }
    first.rollback();
    let gc = writer.collect_history(Eager)?;
    assert_eq!(gc.oldest_active, Some(1));
    assert_eq!(gc.files_removed, 1);
    assert!(gc.bytes_reclaimed > 0);
    assert_eq!(
        second.commit().unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
    assert_eq!(writer.collect_history(KeepRecent(2))?.files_removed, 1);
    assert_eq!(
        writer
            .collect_history(Incremental { max_files: 0 })?
            .files_removed,
        0
    );
    assert_eq!(
        writer
            .collect_history(Incremental { max_files: 1 })?
            .files_removed,
        1
    );
    assert!(dir.path().join("history/3.delta").is_file());
    assert_eq!(writer.collect_history(Eager)?.files_removed, 1);
    assert_eq!(writer.collect_history(Eager)?.files_removed, 0);
    Ok(())
}

#[test]
fn indexed_blocks_skip_unrelated_payload_and_verify_selected_crc() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut writer = Tree::open(dir.path(), 1)?;
    let mut a = Tree::open(dir.path(), 1)?;
    let mut b = Tree::open(dir.path(), 1)?;
    let mut first = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    let mut last = b.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    first.get(&0)?;
    last.range(&998, &1001)?;
    writer.load_sorted(0, (0..1000).map(|k| (k, k)))?;
    let path = dir.path().join("history/0.delta");
    let mut bytes = std::fs::read(&path)?;
    bytes[0] ^= 1;
    std::fs::write(path, bytes)?;
    assert_eq!(last.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    assert_eq!(
        first.commit().unwrap_err().kind(),
        io::ErrorKind::InvalidData
    );
    Ok(())
}

use persist_collections::HistoryGcStrategy::{MarkAndSweep, ReferenceCounting, Watermark};

#[test]
fn gc_strategy_policy_matrix() -> io::Result<()> {
    for strategy in [Watermark, ReferenceCounting, MarkAndSweep] {
        for policy in [Eager, KeepRecent(2), Incremental { max_files: 1 }] {
            let dir = tempfile::tempdir()?;
            let open = || Tree::open(dir.path(), 1);
            let mut writer = open()?;
            let mut early = open()?;
            let before = early.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
            writer.load_sorted(0, [(1, 10)])?;
            let mut a = open()?;
            let mut b = open()?;
            let mut c = open()?;
            let mut x = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
            let mut y = b.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
            let mut z = c.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
            x.get(&1)?;
            y.range(&40, &45)?;
            z.range(&2, &12)?;
            let mut w = writer.begin_write();
            w.put(42, 3);
            w.commit()?;
            writer.compact(writer.generation())?;
            let mut w = writer.begin_write();
            w.put(1, 5);
            w.commit()?;
            assert_eq!(
                writer.collect_history_with(strategy, policy)?.files_removed,
                0
            );
            before.rollback();
            let gc = writer.collect_history_with(strategy, policy)?;
            assert_eq!(gc.oldest_active, Some(1));
            assert_eq!(gc.files_removed, 1);
            assert_eq!(x.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
            assert_eq!(
                writer.collect_history_with(strategy, policy)?.files_removed,
                0
            );
            assert_eq!(y.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
            z.commit()?;
            let gc = writer.collect_history_with(strategy, policy)?;
            assert_eq!(gc.oldest_active, None);
            assert_eq!(
                gc.files_removed,
                match policy {
                    Eager => 3,
                    KeepRecent(_) => 2,
                    Incremental { .. } => 1,
                }
            );
        }
    }
    Ok(())
}

#[test]
fn mark_sweep_traces_links_and_skips_compaction_gap() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut writer = Tree::open(dir.path(), 1)?;
    let mut a = Tree::open(dir.path(), 1)?;
    let mut tx = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    tx.get(&7)?;
    writer.load_sorted(0, [(7, 7)])?;
    writer.compact(writer.generation())?;
    // Compaction published generations 2 and 3 on one manifest. No link
    // references a file based at 2, even though it lies above the watermark.
    let orphan = dir.path().join("history/2.delta");
    std::fs::write(&orphan, b"unpublished")?;
    for strategy in [Watermark, ReferenceCounting] {
        assert_eq!(
            writer.collect_history_with(strategy, Eager)?.files_removed,
            0
        );
    }
    assert_eq!(
        writer
            .collect_history_with(MarkAndSweep, Eager)?
            .files_removed,
        1
    );
    assert!(!orphan.exists());
    assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    Ok(())
}

#[test]
fn locked_compaction_gap_rejects_sweep_until_release() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut writer = Tree::open(dir.path(), 1)?;
    let mut reader = Tree::open(dir.path(), 1)?;
    let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    tx.get(&7)?;
    writer.load_sorted(0, [(7, 7)])?;
    writer.compact(writer.generation())?;

    // A real older reader fixes the walk stop below the artificial gap pin.
    let history = dir.path().join("history");
    let gap = history.join("2.pin");
    let holder = std::fs::File::create_new(&gap)?;
    holder.lock_shared()?;
    let orphan = history.join("2.delta");
    std::fs::write(&orphan, b"unpublished")?;
    let err = writer
        .collect_history_with(MarkAndSweep, Eager)
        .unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::InvalidData);
    assert!(
        err.to_string()
            .contains("pinned generation outside published chain")
    );
    assert_eq!(std::fs::read(&orphan)?, b"unpublished");
    drop(holder);

    let stats = writer.collect_history_with(MarkAndSweep, Eager)?;
    assert_eq!(stats.files_removed, 1);
    assert!(!gap.exists() && !orphan.exists());
    assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    Ok(())
}

#[test]
fn broken_trace_aborts_before_sweep() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut writer = Tree::open(dir.path(), 1)?;
    let mut reader = Tree::open(dir.path(), 1)?;
    let old = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    writer.load_sorted(0, [(1, 1)])?;
    old.rollback();
    reader.refresh()?;
    let _live = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    let mut w = writer.begin_write();
    w.put(1, 2);
    w.commit()?;
    std::fs::remove_file(dir.path().join("history/1.delta"))?;
    assert_eq!(
        writer
            .collect_history_with(MarkAndSweep, Eager)
            .unwrap_err()
            .kind(),
        io::ErrorKind::InvalidData
    );
    assert!(dir.path().join("history/0.delta").exists());
    Ok(())
}

#[test]
fn adaptive_history_checks_busy_idle_and_pinned_compaction() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut a = Tree::open(dir.path(), 1)?;
    let mut writer = Tree::open(dir.path(), 1)?;
    let mut gc = persist_collections::Auto.adaptive_history_gc();
    let idle = gc.tick(&writer)?;
    assert!(idle.plan.is_none());
    let lock = a.locked_session(CachePolicy::Disabled)?;
    assert!(gc.tick(&writer)?.busy);
    drop(lock);
    let mut tx = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    tx.range(&2, &7)?;
    writer.load_sorted(0, [(3, 9)])?;
    assert!(gc.tick(&writer)?.plan.is_none());
    writer.compact(writer.generation())?;
    let d = gc.tick(&writer)?;
    assert_eq!(d.plan, Some((MarkAndSweep, Eager)));
    assert_eq!(d.result.files_removed, 0);
    assert_eq!(d.sample.pins, 1);
    assert_eq!(d.sample.gaps, 1);
    assert_eq!(gc.switches(), 1);
    assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    for _ in 0..3 {
        gc.tick(&writer)?;
    }
    assert_eq!(gc.last().sample.files, 0);
    Ok(())
}

#[test]
fn adaptive_history_budgets_and_timer() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut writer = Tree::open(dir.path(), 1)?;
    let mut a = Tree::open(dir.path(), 1)?;
    let tx = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    for i in 0..20 {
        let mut w = writer.begin_write();
        w.put(i, i);
        w.commit()?;
    }
    tx.rollback();
    let mut gc = persist_collections::Auto.adaptive_history_gc();
    let d = gc.tick(&writer)?;
    assert_eq!(d.plan, Some((Watermark, Incremental { max_files: 16 })));
    assert!((1..=16).contains(&d.result.files_removed));
    assert_eq!(d.sample.eligible, 20);
    assert!(d.sample.bytes > 0);
    let (send, recv) = std::sync::mpsc::channel();
    let service = Tree::open(dir.path(), 1)?;
    let worker = std::thread::spawn(move || {
        persist_collections::Auto
            .adaptive_history_gc()
            .run(&service, recv)
    });
    let until = std::time::Instant::now() + std::time::Duration::from_secs(5);
    while dir.path().join("history/19.delta").exists() && std::time::Instant::now() < until {
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    drop(send);
    worker.join().unwrap()?;
    assert!(!dir.path().join("history/19.delta").exists());
    assert_eq!(writer.get(&19)?, Some(19));
    Ok(())
}

#[test]
fn stage_and_delta_share_one_budget() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    let mut tx = db.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    tx.put(1, 5);
    tx.commit()?;
    let stage = dir.path().join("history/stage-abandoned.delta.tmp");
    std::fs::write(&stage, b"staged")?;
    let one = Incremental { max_files: 1 };
    assert_eq!(db.collect_history(one)?.files_removed, 1);
    assert!(stage.exists());
    assert!(!dir.path().join("history/0.delta").exists());
    let second = db.collect_history(one)?;
    assert_eq!((second.files_removed, second.bytes_reclaimed), (1, 6));
    assert_eq!(db.collect_history(one)?.files_removed, 0);
    assert_eq!(db.get(&1)?, Some(5));
    Ok(())
}

#[test]
fn extracted_history_guard_matches_checked_subtraction() {
    use persist_collections_proof_kernel::history_gc::link_valid;
    let values = [0, 1, 2, 3, 4, u64::MAX - 2, u64::MAX - 1, u64::MAX];
    for current in values {
        for stop in values {
            for previous in values {
                for arena in [0, 1] {
                    for source in [0, 1, 2, u32::MAX] {
                        for (address, end) in [(0, 0), (0, 1), (2, 1), (u64::MAX, u64::MAX)] {
                            let bridge = source != arena;
                            let gap = current.checked_sub(previous);
                            let expected = source <= 1
                                && previous >= stop
                                && (gap == Some(1) || bridge && gap == Some(2))
                                && (bridge || address < end);
                            assert_eq!(
                                link_valid(current, stop, previous, source, arena, address, end),
                                expected
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn manual_reference_scan_keeps_the_oldest_of_many_pins() -> io::Result<()> {
    many_pins(ReferenceCounting)
}

#[test]
fn compressed_marks_cover_every_reader_until_release() -> io::Result<()> {
    many_pins(MarkAndSweep)
}

fn many_pins(strategy: persist_collections::HistoryGcStrategy) -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut tree = Tree::open(dir.path(), 1)?;
    let mut handles = [const { None }; 32];
    let mut readers = Vec::new();
    let start = tree.generation();
    for (i, handle) in (0u64..).zip(&mut handles) {
        let reader = handle.insert(Tree::open(dir.path(), 1)?);
        readers.push(reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?);
        let mut tx = tree.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        tx.put(i, i);
        tx.commit()?;
    }
    for i in 0..=32 {
        let stats = tree.collect_history_with(strategy, Eager)?;
        assert_eq!(stats.oldest_active, (i < 32).then_some(start + i));
        assert_eq!(stats.files_removed, u64::from(i > 0));
        if !readers.is_empty() {
            drop(readers.remove(0));
        }
    }
    Ok(())
}

#[test]
fn stale_cleanup_waits_for_the_last_shared_holder() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let tree = Tree::open(dir.path(), 1)?;
    let history = dir.path().join("history");
    std::fs::create_dir_all(&history)?;
    let live = history.join(format!("{}.pin", tree.generation()));
    let stale = history.join(format!("{}.pin", tree.generation() + 1));
    let first = std::fs::File::create_new(&live)?;
    first.lock_shared()?;
    let second = std::fs::File::open(&live)?;
    second.lock_shared()?;
    std::fs::write(&stale, [])?;
    let mut gc = persist_collections::Auto.adaptive_history_gc();
    gc.tick(&tree)?;
    assert!(live.exists() && !stale.exists());
    drop(first);
    gc.tick(&tree)?;
    assert!(live.exists());
    drop(second);
    gc.tick(&tree)?;
    assert!(!live.exists());
    Ok(())
}

#[test]
fn live_future_pin_blocks_even_idle_gc_before_cleanup() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let tree = Tree::open(dir.path(), 1)?;
    let history = dir.path().join("history");
    std::fs::create_dir_all(&history)?;
    let future = history.join(format!("{}.pin", tree.generation() + 1));
    let stale = history.join(format!("{}.pin", tree.generation()));
    std::fs::write(&stale, [])?;
    let pin = std::fs::File::create_new(&future)?;
    pin.lock_shared()?;
    let mut gc = persist_collections::Auto.adaptive_history_gc();
    let before = gc.last();
    assert_eq!(
        gc.tick(&tree).unwrap_err().kind(),
        io::ErrorKind::InvalidData
    );
    assert_eq!(gc.last().elapsed, before.elapsed);
    assert_eq!(gc.switches(), 0);
    for strategy in [Watermark, ReferenceCounting, MarkAndSweep] {
        assert_eq!(
            tree.collect_history_with(strategy, Eager)
                .unwrap_err()
                .kind(),
            io::ErrorKind::InvalidData
        );
        assert!(future.exists() && stale.exists());
    }
    drop(pin);
    assert!(gc.tick(&tree)?.plan.is_none());
    assert!(!future.exists() && !stale.exists());
    Ok(())
}

#[test]
fn repeated_trace_errors_do_not_publish_a_switch() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut reader = Tree::open(dir.path(), 1)?;
    let mut writer = Tree::open(dir.path(), 1)?;
    let mut gc = persist_collections::Auto.adaptive_history_gc();
    let _live = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    writer.load_sorted(0, [(1, 1)])?;
    let before = gc.tick(&writer)?;
    writer.compact(writer.generation())?;
    let path = dir.path().join("history/0.delta");
    let saved = std::fs::read(&path)?;
    std::fs::remove_file(&path)?;
    for _ in 0..3 {
        assert_eq!(
            gc.tick(&writer).unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
        assert_eq!(gc.last(), before);
        assert_eq!(gc.switches(), 0);
    }
    std::fs::write(path, saved)?;
    assert_eq!(gc.tick(&writer)?.plan, Some((MarkAndSweep, Eager)));
    assert_eq!(gc.switches(), 1);
    Ok(())
}

#[test]
fn incremental_sweep_visits_numeric_generations_before_stages() -> io::Result<()> {
    for strategy in [Watermark, ReferenceCounting, MarkAndSweep] {
        let dir = tempfile::tempdir()?;
        let tree = Tree::open(dir.path(), 1)?;
        let history = dir.path().join("history");
        std::fs::create_dir_all(&history)?;
        for g in [101, 9, 21, 3, 10] {
            std::fs::write(history.join(format!("{g}.delta")), [g as u8])?;
        }
        let stage = history.join("stage-abandoned.delta.tmp");
        std::fs::write(&stage, [0])?;
        let two = Incremental { max_files: 2 };
        for (gone, next) in [([3, 9], 10), ([10, 21], 101)] {
            assert_eq!(tree.collect_history_with(strategy, two)?.files_removed, 2);
            for g in gone {
                assert!(!history.join(format!("{g}.delta")).exists());
            }
            assert!(history.join(format!("{next}.delta")).exists());
            assert!(stage.exists());
        }
        assert_eq!(tree.collect_history_with(strategy, two)?.files_removed, 2);
        assert!(!stage.exists());
        assert!(!history.join("101.delta").exists());
    }
    Ok(())
}

#[test]
fn rolling_history_floor_survives_strategy_changes_and_idle_cleanup() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let open = || Tree::open(dir.path(), 1);
    let mut writer = open()?;
    let mut early = open()?;
    let old = early.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    writer.load_sorted(0, [(1, 10)])?;
    let mut middle = open()?;
    let mut point = middle.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    point.get(&1)?;
    let mut w = writer.begin_write();
    w.put(1, 11);
    w.commit()?;
    let mut late = open()?;
    let mut range = late.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    range.range(&4, &8)?;
    assert_eq!(
        writer.collect_history_with(Watermark, Eager)?.files_removed,
        0
    );
    old.rollback();
    let first = writer.collect_history_with(ReferenceCounting, Incremental { max_files: 1 })?;
    assert_eq!((first.oldest_active, first.files_removed), (Some(1), 1));
    assert_eq!(
        point.commit().unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
    let mut w = writer.begin_write();
    w.put(6, 60);
    w.commit()?;
    let second = writer.collect_history_with(MarkAndSweep, Eager)?;
    assert_eq!((second.oldest_active, second.files_removed), (Some(2), 1));
    assert_eq!(
        range.commit().unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
    let idle = writer.collect_history_with(Watermark, Eager)?;
    assert_eq!((idle.oldest_active, idle.files_removed), (None, 1));

    let mut reader = open()?;
    let mut fresh = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    fresh.get(&6)?;
    let mut w = writer.begin_write();
    w.put(9, 90);
    w.commit()?;
    let gc = writer.collect_history_with(ReferenceCounting, Eager)?;
    assert_eq!((gc.oldest_active, gc.files_removed), (Some(3), 0));
    fresh.commit()?;
    Ok(())
}

#[test]
fn stale_transaction_does_not_register_an_obsolete_pin() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut stale = Tree::open(dir.path(), 1)?;
    let pin = dir
        .path()
        .join("history")
        .join(format!("{}.pin", stale.generation()));
    let mut writer = Tree::open(dir.path(), 1)?;
    writer.load_sorted(0, [(1, 10)])?;
    assert!(!pin.try_exists()?);
    assert!(
        matches!(stale.begin_transaction(VersionHistory, CachePolicy::Disabled),
        Err(e) if e.kind() == io::ErrorKind::WouldBlock)
    );
    assert!(!pin.try_exists()?);
    stale.refresh()?;
    let tx = stale.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    assert_eq!(
        writer
            .collect_history_with(MarkAndSweep, Eager)?
            .oldest_active,
        Some(writer.generation())
    );
    tx.rollback();
    Ok(())
}

#[test]
fn releasing_shared_generation_during_gc_keeps_last_reader_protected() -> io::Result<()> {
    use std::sync::Barrier;
    let dir = tempfile::tempdir()?;
    let open = || Tree::open(dir.path(), 1);
    let mut writer = open()?;
    let mut reader = open()?;
    let mut survivor = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    survivor.range(&10, &20)?;
    let mut handles = (0..16).map(|_| open()).collect::<io::Result<Vec<_>>>()?;
    let others = handles
        .iter_mut()
        .map(|db| db.begin_transaction(VersionHistory, CachePolicy::Disabled))
        .collect::<io::Result<Vec<_>>>()?;
    writer.load_sorted(0, [(15, 1)])?;
    let start = Barrier::new(2);
    std::thread::scope(|scope| -> io::Result<()> {
        scope.spawn(|| {
            start.wait();
            for tx in others {
                tx.rollback();
                std::thread::yield_now();
            }
        });
        start.wait();
        for mode in [ReferenceCounting, MarkAndSweep, Watermark] {
            let gc = writer.collect_history_with(mode, Eager)?;
            assert_eq!((gc.oldest_active, gc.files_removed), (Some(0), 0));
        }
        Ok(())
    })?;
    let gc = writer.collect_history_with(ReferenceCounting, Eager)?;
    assert_eq!((gc.oldest_active, gc.files_removed), (Some(0), 0));
    assert_eq!(
        survivor.commit().unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
    let gc = writer.collect_history_with(MarkAndSweep, Eager)?;
    assert_eq!((gc.oldest_active, gc.files_removed), (None, 1));
    Ok(())
}

#[test]
fn history_interval_predecessor_matches_inclusive_union() -> io::Result<()> {
    let ranges = [
        (20, 30),
        (5, 8),
        (7, 12),
        (20, 21),
        (12, 14),
        (5, 8),
        (u64::MAX - 1, u64::MAX),
    ];
    for k in [
        0,
        4,
        5,
        8,
        12,
        14,
        15,
        16,
        17,
        19,
        20,
        25,
        30,
        31,
        u64::MAX - 2,
        u64::MAX - 1,
        u64::MAX,
    ] {
        let dir = tempfile::tempdir()?;
        let mut writer = Tree::open(dir.path(), 1)?;
        let mut reader = Tree::open(dir.path(), 1)?;
        let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        for (lo, hi) in ranges {
            tx.range(&lo, &hi)?;
        }
        tx.get(&16)?;
        writer.load_sorted(0, [(k, 1)])?;
        if k == 16 || ranges.iter().any(|&(lo, hi)| lo <= k && k <= hi) {
            assert_eq!(
                tx.commit().unwrap_err().kind(),
                io::ErrorKind::WouldBlock,
                "key {k}"
            );
        } else {
            tx.commit()?;
        }
    }
    Ok(())
}

#[test]
fn history_block_fences_cover_full_and_partial_chunks() -> io::Result<()> {
    for count in [31, 32, 33, 64, 65] {
        let dir = tempfile::tempdir()?;
        let open = || Tree::open(dir.path(), 1);
        let mut writer = open()?;
        let mut readers = (0..count).map(|_| open()).collect::<io::Result<Vec<_>>>()?;
        let mut txs = Vec::new();
        for (i, reader) in readers.iter_mut().enumerate() {
            let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
            let key = 2 * i as u64;
            tx.range(&key, &key)?;
            txs.push(tx);
        }
        let mut between = open()?;
        let mut gap = between.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        gap.range(&63, &63)?;
        writer.load_sorted(0, (0..count).map(|k| (2 * k, k)))?;
        for (i, tx) in txs.into_iter().enumerate() {
            assert_eq!(
                tx.commit().unwrap_err().kind(),
                io::ErrorKind::WouldBlock,
                "count={count} index={i}"
            );
        }
        gap.commit()?;
    }
    Ok(())
}

#[test]
fn reverse_history_fold_matches_raw_snapshot_after_repeated_edits() -> io::Result<()> {
    use persist_collections::MapChange::{Associate, Remove};
    for initial in [None, Some(0), Some(1)] {
        for last in [None, Some(0), Some(1)] {
            let dir = tempfile::tempdir()?;
            let open = || Tree::open(dir.path(), 1);
            let mut writer = open()?;
            if let Some(value) = initial {
                writer.load_sorted(0, [(4, value)])?;
            }
            let mut a = open()?;
            let mut b = open()?;
            let mut history = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
            let mut scan = b.begin_transaction(KeyRange, CachePolicy::Disabled)?;
            history.get(&4)?;
            scan.get(&4)?;
            for value in [Some(9), None, Some(5), last] {
                writer.publish(
                    writer.generation(),
                    [
                        Associate { key: 4, value: 42 },
                        Associate { key: 99, value: 1 },
                        Remove { key: 4 },
                        Associate { key: 4, value: 8 },
                        value.map_or(Remove { key: 4 }, |value| Associate { key: 4, value }),
                    ],
                )?;
                writer.collect_history_with(ReferenceCounting, Incremental { max_files: 1 })?;
            }
            let check = history.commit().err().map(|e| e.kind());
            assert_eq!(check, scan.commit().err().map(|e| e.kind()));
            assert_eq!(
                check,
                (initial != last).then_some(io::ErrorKind::WouldBlock)
            );
        }
    }
    Ok(())
}

#[test]
fn journal_record_codecs_preserve_absence_and_repeated_updates() -> io::Result<()> {
    use persist_collections::MapChange::{Associate, Remove};
    fn check<F: persist_collections::SnapshotFormat>() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let open = || DurableBPlusTree::<u64, String, F>::open(dir.path(), 1);
        let mut writer = open()?;
        let original = "日本語\0é".repeat(128);
        writer.load_sorted(0, [(1, original.clone())])?;
        let mut a = open()?;
        let mut b = open()?;
        let mut unchanged = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        let mut changed = b.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        unchanged.range(&1, &2)?;
        changed.get(&u64::MAX)?;
        writer.publish(
            writer.generation(),
            [
                Remove { key: 1 },
                Associate {
                    key: 1,
                    value: String::new(),
                },
                Associate {
                    key: 2,
                    value: original.clone(),
                },
                Associate {
                    key: u64::MAX,
                    value: String::new(),
                },
            ],
        )?;
        writer.publish(
            writer.generation(),
            [
                Remove { key: 2 },
                Associate {
                    key: 1,
                    value: original,
                },
            ],
        )?;
        assert_eq!(
            changed.commit().unwrap_err().kind(),
            io::ErrorKind::WouldBlock
        );
        unchanged.commit()?;
        Ok(())
    }
    check::<Postcard>()?;
    #[cfg(feature = "json")]
    check::<persist_collections::Json>()?;
    #[cfg(feature = "msgpack")]
    check::<persist_collections::MessagePack>()?;
    Ok(())
}

#[test]
fn early_history_conflict_does_not_hide_later_corruption() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut writer = Tree::open(dir.path(), 1)?;
    let mut reader = Tree::open(dir.path(), 1)?;
    let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    tx.range(&0, &63)?;
    writer.load_sorted(0, (0..64).map(|k| (k, k)))?;
    let path = dir.path().join("history/0.delta");
    let mut bytes = std::fs::read(&path)?;
    let mut offset = 0;
    for _ in 0..32 {
        let len = u64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap());
        offset += 8 + len as usize;
    }
    bytes[offset + 8] ^= 1;
    std::fs::write(path, bytes)?;
    assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::InvalidData);
    Ok(())
}

#[test]
fn oldest_generation_combines_direct_checks_and_newer_net_entries() -> io::Result<()> {
    use persist_collections::MapChange::{Associate, Remove};
    for independent_change in [false, true] {
        let dir = tempfile::tempdir()?;
        let open = || Tree::open(dir.path(), 1);
        let mut writer = open()?;
        writer.load_sorted(0, [(1, 10), (2, 20)])?;
        let mut reader = open()?;
        let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        tx.range(&1, &3)?;
        writer.publish(
            writer.generation(),
            [
                Remove { key: 1 },
                Remove { key: 2 },
                Associate {
                    key: 2,
                    value: if independent_change { 21 } else { 20 },
                },
            ],
        )?;
        writer.compact(writer.generation())?;
        writer.publish(
            writer.generation(),
            [
                Associate { key: 1, value: 10 },
                Associate { key: 3, value: 30 },
                Remove { key: 3 },
            ],
        )?;
        let result = tx.commit().err().map(|e| e.kind());
        assert_eq!(
            result,
            independent_change.then_some(io::ErrorKind::WouldBlock)
        );
    }
    Ok(())
}

#[test]
fn valid_delta_from_another_generation_is_rejected() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut writer = Tree::open(dir.path(), 1)?;
    let mut reader = Tree::open(dir.path(), 1)?;
    let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    tx.range(&0, &42)?;
    writer.load_sorted(0, [(1, 10)])?;
    writer.compact(writer.generation())?;
    let history = dir.path().join("history");
    std::fs::copy(history.join("1.delta"), history.join("0.delta"))?;
    assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::InvalidData);
    Ok(())
}

#[test]
fn skipped_old_values_of_unobserved_neighbors_do_not_conflict() -> io::Result<()> {
    use persist_collections::MapChange::Associate;
    for final_value in [10, 11] {
        let dir = tempfile::tempdir()?;
        let mut writer = Tree::open(dir.path(), 1)?;
        writer.load_sorted(0, [(1, 10), (2, 20)])?;
        let mut reader = Tree::open(dir.path(), 1)?;
        let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        tx.range(&1, &1)?;
        writer.publish(writer.generation(), [Associate { key: 2, value: 21 }])?;
        writer.publish(
            writer.generation(),
            [
                Associate { key: 1, value: 12 },
                Associate { key: 2, value: 22 },
                Associate {
                    key: 1,
                    value: final_value,
                },
            ],
        )?;
        assert_eq!(
            tx.commit().err().map(|e| e.kind()),
            (final_value != 10).then_some(io::ErrorKind::WouldBlock)
        );
    }
    Ok(())
}

#[test]
fn blocked_second_compaction_preserves_history_boundaries() -> io::Result<()> {
    use persist_collections::MapChange::Associate;
    for end in [10, 11] {
        let dir = tempfile::tempdir()?;
        let mut writer = Tree::open(dir.path(), 1)?;
        writer.load_sorted(0, [(1, 10), (2, 20)])?;
        let mut reader = Tree::open(dir.path(), 1)?;
        let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        tx.range(&1, &1)?;
        writer.publish(writer.generation(), [Associate { key: 1, value: 12 }])?;
        writer.compact(writer.generation())?;
        let generation = writer.generation();
        assert_eq!(
            writer.compact(generation).unwrap_err().kind(),
            io::ErrorKind::WouldBlock
        );
        assert_eq!(writer.generation(), generation);
        writer.publish(writer.generation(), [Associate { key: 2, value: 23 }])?;
        writer.publish(writer.generation(), [Associate { key: 1, value: end }])?;
        assert_eq!(
            tx.commit().err().map(|e| e.kind()),
            (end != 10).then_some(io::ErrorKind::WouldBlock)
        );
    }
    Ok(())
}

#[test]
fn interleaved_key_frames_match_sorted_block_bytes() -> io::Result<()> {
    use persist_collections::{MapChange::Associate, SnapshotFormat};
    let dir = tempfile::tempdir()?;
    let mut writer = Tree::open(dir.path(), 1)?;
    let mut reader = Tree::open(dir.path(), 1)?;
    let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    tx.range(&31, &32)?;
    let first = (0..65u64).rev().map(|key| Associate { key, value: key });
    let second = (0..65u64).map(|key| Associate {
        key,
        value: key + 100,
    });
    writer.publish(0, first.chain(second))?;
    let mut expected = Vec::new();
    for key in 0..65u64 {
        for (old, new) in [(None, key), (Some(key), key + 100)] {
            let mut frame = Vec::new();
            Postcard::encode(&mut frame, &(key, old, Some(new)))?;
            expected.extend((frame.len() as u64).to_le_bytes());
            expected.extend(frame);
        }
    }
    let sidecar = std::fs::read(dir.path().join("history/0.delta"))?;
    assert!(sidecar.starts_with(&expected));
    assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    Ok(())
}

#[cfg(feature = "checksum")]
#[test]
fn wire_directory_matches_generation_and_five_block_fields() -> io::Result<()> {
    #[derive(serde::Deserialize, serde::Serialize, Debug, PartialEq)]
    #[serde(deny_unknown_fields)]
    struct Block {
        lo: u64,
        hi: u64,
        offset: u64,
        len: u64,
        crc: u32,
    }
    fn check<F: persist_collections::SnapshotFormat>() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let open = || DurableBPlusTree::<u64, u64, F>::open(dir.path(), 1);
        let mut writer = open()?;
        let mut reader = open()?;
        let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        tx.range(&31, &32)?;
        writer.load_sorted(0, (0..33).map(|k| (k, k)))?;
        writer.compact(writer.generation())?;
        for (base, count) in [(0u64, 33usize), (1, 0)] {
            let data = std::fs::read(dir.path().join(format!("history/{base}.delta")))?;
            let mut cursor = 0;
            let mut expected = Vec::new();
            for start in (0..count).step_by(32) {
                let offset = cursor;
                let end = (start + 32).min(count);
                for _ in start..end {
                    let len = u64::from_le_bytes(data[cursor..cursor + 8].try_into().unwrap());
                    cursor += 8 + len as usize;
                }
                expected.push(Block {
                    lo: start as u64,
                    hi: (end - 1) as u64,
                    offset: offset as u64,
                    len: (cursor - offset) as u64,
                    crc: crc32fast::hash(&data[offset..cursor]),
                });
            }
            let index = &data[cursor..];
            let actual: (u64, Vec<Block>) = F::decode(index)?;
            assert_eq!(actual, (base, expected));
            let mut encoded = Vec::new();
            F::encode(&mut encoded, &actual)?;
            assert_eq!(encoded, index);
        }
        assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
        Ok(())
    }
    check::<Postcard>()?;
    #[cfg(feature = "json")]
    check::<persist_collections::Json>()?;
    #[cfg(feature = "msgpack")]
    check::<persist_collections::MessagePack>()?;
    Ok(())
}

#[test]
fn later_publications_preserve_pinned_footer_and_delta() -> io::Result<()> {
    use persist_collections::MapChange::Associate;
    let dir = tempfile::tempdir()?;
    let mut writer = Tree::open(dir.path(), 1)?;
    let mut reader = Tree::open(dir.path(), 1)?;
    let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    tx.range(&1, &1)?;
    writer.load_sorted(0, [(1, 10)])?;
    let arena = dir.path().join("pages.0");
    let side = dir.path().join("history/0.delta");
    let first = std::fs::read(&arena)?;
    let delta = std::fs::read(&side)?;
    let end = first.windows(8).position(|w| w == b"PCDELTA1").unwrap() + 8;
    let footer = &first[end - 52..end];
    assert_eq!(u64::from_le_bytes(footer[..8].try_into().unwrap()), 0);
    for value in 11..19 {
        if value == 15 {
            writer.compact(writer.generation())?;
        }
        writer.publish(writer.generation(), [Associate { key: 1, value }])?;
        assert_eq!(&std::fs::read(&arena)?[end - 52..end], footer);
        assert_eq!(std::fs::read(&side)?, delta);
    }
    assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    Ok(())
}

#[test]
fn failed_sidecar_install_preserves_history_and_allows_retry() -> io::Result<()> {
    use persist_collections::MapChange::Associate;
    let dir = tempfile::tempdir()?;
    let open = || Tree::open(dir.path(), 1);
    let mut writer = open()?;
    writer.load_sorted(0, [(1, 10)])?;
    let mut reader = open()?;
    let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    tx.range(&1, &1)?;
    writer.publish(1, [Associate { key: 1, value: 11 }])?;
    let history = dir.path().join("history");
    let protected = std::fs::read(history.join("1.delta"))?;
    let blocked = history.join("2.delta");
    std::fs::create_dir(&blocked)?;
    writer
        .publish(2, [Associate { key: 1, value: 12 }])
        .unwrap_err();
    std::fs::remove_dir(&blocked)?;
    // The failed publication left a tail. Reclaiming it requires an exclusive arena lock.
    assert_eq!(
        writer
            .publish(2, [Associate { key: 1, value: 13 }])
            .unwrap_err()
            .kind(),
        io::ErrorKind::WouldBlock
    );
    assert_eq!(writer.generation(), 2);
    assert_eq!(std::fs::read(history.join("1.delta"))?, protected);
    assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    drop(writer);
    let mut writer = open()?;
    assert_eq!(writer.generation(), 2);
    assert_eq!(
        writer.read_session(CachePolicy::Disabled)?.get(&1)?,
        Some(11)
    );
    writer.publish(2, [Associate { key: 1, value: 10 }])?;
    assert_eq!(writer.generation(), 3);
    Ok(())
}

#[test]
fn interrupted_compaction_recovers_each_published_anchor_boundary() -> io::Result<()> {
    for first_complete in [false, true] {
        for cut in [0, 24, 32, 48, 52, 56, 64] {
            let dir = tempfile::tempdir()?;
            let open = || Tree::open(dir.path(), 1);
            let mut writer = open()?;
            writer.load_sorted(0, [(1, 10)])?;
            let mut reader = open()?;
            let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
            tx.range(&1, &1)?;
            let anchor = dir.path().join("anchor");
            let mut image = std::fs::read(&anchor)?;
            writer.compact(1)?;
            drop(writer);
            let complete = std::fs::read(&anchor)?;
            // The pin keeps the original arena alive. Replay the two slot writes in order.
            let offset = if first_complete {
                image[..64].copy_from_slice(&complete[..64]);
                64
            } else {
                0
            };
            image[offset..offset + cut].copy_from_slice(&complete[offset..offset + cut]);
            std::fs::write(&anchor, image)?;
            let recovered = open()?;
            let expected = 1 + u64::from(first_complete) + u64::from(cut >= 56);
            assert_eq!(
                recovered.generation(),
                expected,
                "first={first_complete}, cut={cut}"
            );
            assert_eq!(
                recovered.read_session(CachePolicy::Disabled)?.get(&1)?,
                Some(10)
            );
            tx.commit()?;
        }
    }
    Ok(())
}

#[test]
fn unreadable_newest_manifest_cannot_authorize_stale_writes() -> io::Result<()> {
    use persist_collections::MapChange::Associate;
    let dir = tempfile::tempdir()?;
    let open = || Tree::open(dir.path(), 1);
    let mut writer = open()?;
    writer.load_sorted(0, [(1, 10)])?;
    let mut stale = open()?;
    writer.publish(1, [Associate { key: 1, value: 11 }])?;
    let pages = dir.path().join("pages.0");
    let anchor = dir.path().join("anchor");
    let good = std::fs::read(&pages)?;
    let head = std::fs::read(&anchor)?;
    let damaged = &good[..good.len() - 1];
    std::fs::write(&pages, damaged)?;
    assert!(matches!(open(),Err(e) if e.kind()==io::ErrorKind::InvalidData));
    assert_eq!(
        stale
            .publish(1, [Associate { key: 1, value: 99 }])
            .unwrap_err()
            .kind(),
        io::ErrorKind::InvalidData
    );
    assert_eq!(
        stale.compact(1).unwrap_err().kind(),
        io::ErrorKind::InvalidData
    );
    assert_eq!(std::fs::read(&pages)?, damaged);
    assert_eq!(std::fs::read(&anchor)?, head);
    std::fs::write(&pages, good)?;
    let recovered = open()?;
    assert_eq!(recovered.generation(), 2);
    assert_eq!(
        recovered.read_session(CachePolicy::Disabled)?.get(&1)?,
        Some(11)
    );
    Ok(())
}

#[test]
fn transient_newest_decode_failure_is_propagated_without_retrying_older_root() -> io::Result<()> {
    use persist_collections::{MapChange::Associate, SnapshotFormat};
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    static CALLS: AtomicUsize = AtomicUsize::new(0);
    struct FailOnce;
    impl SnapshotFormat for FailOnce {
        fn decode<T: serde::de::DeserializeOwned>(r: impl io::Read) -> io::Result<T> {
            if CALLS.fetch_add(1, Relaxed) == 0 {
                return Err(io::ErrorKind::TimedOut.into());
            }
            Postcard::decode(r)
        }
        fn encode<T: serde::Serialize + ?Sized>(w: impl io::Write, v: &T) -> io::Result<()> {
            Postcard::encode(w, v)
        }
    }
    let dir = tempfile::tempdir()?;
    let mut tree = Tree::open(dir.path(), 1)?;
    tree.load_sorted(0, [(1, 10)])?;
    tree.publish(1, [Associate { key: 1, value: 11 }])?;
    let open = || DurableBPlusTree::<u64, u64, FailOnce>::open(dir.path(), 1);
    assert!(matches!(open(),Err(e) if e.kind()==io::ErrorKind::TimedOut));
    assert_eq!(CALLS.load(Relaxed), 1);
    assert_eq!(open()?.generation(), 2);
    Ok(())
}

#[test]
fn whole_value_conflicts_never_advance_only_the_physical_cache() -> io::Result<()> {
    use persist_collections::{Database, WholeValueDurableDatabaseSystem};
    type Db = Database<String, Database<String, i32>>;
    type Store = WholeValueDurableDatabaseSystem<u64, Db, Postcard>;
    for compact_first in [false, true] {
        let dir = tempfile::tempdir()?;
        let mut winner = Store::create(dir.path(), 1, Db::new())?;
        let mut stale = Store::open(dir.path(), 1)?;
        let observed = stale.physical_generation();
        winner.begin(7)?;
        let err = if compact_first {
            stale.compact().unwrap_err()
        } else {
            stale.begin(7).unwrap_err()
        };
        assert_eq!(err.kind(), io::ErrorKind::WouldBlock);
        assert_eq!(stale.physical_generation(), observed);
        assert_eq!(
            stale.begin(7).unwrap_err().kind(),
            io::ErrorKind::WouldBlock
        );
        winner.rollback(7)?;
        stale.refresh()?;
        assert_eq!(stale.physical_generation(), winner.physical_generation());
        stale.begin(7)?;
    }
    Ok(())
}

#[test]
fn failed_whole_value_refresh_does_not_adopt_a_partial_snapshot() -> io::Result<()> {
    use persist_collections::{Database, SnapshotFormat, WholeValueDurableDatabaseSystem};
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    static CALLS: AtomicUsize = AtomicUsize::new(0);
    struct Interrupted;
    impl SnapshotFormat for Interrupted {
        fn decode<T: serde::de::DeserializeOwned>(r: impl io::Read) -> io::Result<T> {
            // Allow the manifest and root check, then fail while materializing the system.
            if CALLS.fetch_add(1, Relaxed) == 2 {
                return Err(io::ErrorKind::TimedOut.into());
            }
            Postcard::decode(r)
        }
        fn encode<T: serde::Serialize + ?Sized>(w: impl io::Write, v: &T) -> io::Result<()> {
            Postcard::encode(w, v)
        }
    }
    type Db = Database<String, Database<String, i32>>;
    let dir = tempfile::tempdir()?;
    let mut writer =
        WholeValueDurableDatabaseSystem::<u64, Db, Postcard>::create(dir.path(), 1, Db::new())?;
    CALLS.store(3, Relaxed);
    let mut observer =
        WholeValueDurableDatabaseSystem::<u64, Db, Interrupted>::open(dir.path(), 1)?;
    let before = observer.physical_generation();
    writer.begin(9)?;
    CALLS.store(0, Relaxed);
    assert_eq!(
        observer.refresh().unwrap_err().kind(),
        io::ErrorKind::TimedOut
    );
    assert_eq!(observer.physical_generation(), before);
    assert_eq!(
        observer.begin(9).unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
    observer.refresh()?;
    observer.rollback(9)?;
    Ok(())
}

#[test]
fn direct_reads_reject_recycled_arena_addresses() -> io::Result<()> {
    use persist_collections::MapChange::Associate;
    let dir = tempfile::tempdir()?;
    let mut writer = Tree::open(dir.path(), 1)?;
    writer.load_sorted(0, [(1, 10)])?;
    let mut stale = Tree::open(dir.path(), 1)?;
    writer.publish(1, [Associate { key: 1, value: 11 }])?;
    for _ in 0..2 {
        writer.compact(writer.generation())?;
    }
    assert_eq!(stale.get(&1).unwrap_err().kind(), io::ErrorKind::WouldBlock);
    assert_eq!(
        stale.range(&0, &2).unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
    stale.refresh()?;
    assert_eq!(stale.get(&1)?, Some(11));
    assert_eq!(stale.range(&0, &2)?, [(1, 11)]);
    Ok(())
}

#[test]
fn referenced_root_rejects_stale_physical_generation() -> io::Result<()> {
    use persist_collections::{Database, DurableDatabaseSystem};
    type Store = DurableDatabaseSystem<u64, String, String, i32, Postcard>;
    let dir = tempfile::tempdir()?;
    let mut writer = Store::create(dir.path(), 1, Database::new())?;
    let mut reader = Store::open(dir.path(), 1)?;
    writer.compact()?;
    writer.compact()?;
    assert!(matches!(reader.root(),Err(e) if e.kind()==io::ErrorKind::WouldBlock));
    reader.refresh()?;
    let _ = reader.root()?;
    Ok(())
}

#[test]
fn standalone_reads_hold_anchor_guard_through_page_decode() -> io::Result<()> {
    use persist_collections::SnapshotFormat;
    use std::{
        cell::RefCell,
        fs::{File, TryLockError},
    };
    thread_local! {
        static PROBE: RefCell<Option<File>> = const { RefCell::new(None) };
    }
    struct Checked;
    impl SnapshotFormat for Checked {
        fn decode<T: serde::de::DeserializeOwned>(r: impl io::Read) -> io::Result<T> {
            PROBE.with(|probe| {
                let probe = probe.borrow();
                assert!(matches!(
                    probe.as_ref().unwrap().try_lock(),
                    Err(TryLockError::WouldBlock)
                ));
            });
            Postcard::decode(r)
        }
        fn encode<T: serde::Serialize + ?Sized>(w: impl io::Write, v: &T) -> io::Result<()> {
            Postcard::encode(w, v)
        }
    }
    let dir = tempfile::tempdir()?;
    Tree::open(dir.path(), 1)?.load_sorted(0, (0..64).map(|k| (k, k)))?;
    let lock = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(dir.path().join("anchor.lock"))?;
    PROBE.set(Some(lock));
    let mut reader = DurableBPlusTree::<u64, u64, Checked>::open(dir.path(), 1)?;
    reader.refresh()?;
    assert_eq!(reader.get(&31)?, Some(31));
    assert_eq!(reader.range(&0, &63)?.len(), 64);
    PROBE.take().unwrap().try_lock()?;
    Ok(())
}

#[test]
fn empty_operations_validate_the_expected_generation_without_publishing() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut writer = Tree::open(dir.path(), 1)?;
    let mut stale = Tree::open(dir.path(), 1)?;
    assert_eq!(stale.publish(0, [])?, 0);
    assert_eq!(stale.load_sorted(0, [])?, 0);
    assert!(!dir.path().join("anchor").exists());
    writer.load_sorted(0, [(1, 10)])?;
    let anchor = std::fs::read(dir.path().join("anchor"))?;
    let pages = std::fs::read(dir.path().join("pages.0"))?;
    for expected in [0, 2, u64::MAX] {
        assert_eq!(
            stale.publish(expected, []).unwrap_err().kind(),
            io::ErrorKind::WouldBlock
        );
        assert_eq!(
            stale.load_sorted(expected, []).unwrap_err().kind(),
            io::ErrorKind::WouldBlock
        );
    }
    assert_eq!(stale.publish(1, [])?, 1);
    assert_eq!(stale.get(&1)?, Some(10));
    assert_eq!(stale.load_sorted(1, [])?, 1);
    assert_eq!(stale.begin_write().commit()?, 1);
    assert_eq!(std::fs::read(dir.path().join("anchor"))?, anchor);
    assert_eq!(std::fs::read(dir.path().join("pages.0"))?, pages);
    Ok(())
}

#[test]
fn session_reuses_validated_root_only_when_admitted() -> io::Result<()> {
    use persist_collections::SnapshotFormat;
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    static DECODES: AtomicUsize = AtomicUsize::new(0);
    struct Counting;
    impl SnapshotFormat for Counting {
        fn decode<T: serde::de::DeserializeOwned>(r: impl io::Read) -> io::Result<T> {
            DECODES.fetch_add(1, Relaxed);
            Postcard::decode(r)
        }
        fn encode<T: serde::Serialize + ?Sized>(w: impl io::Write, v: &T) -> io::Result<()> {
            Postcard::encode(w, v)
        }
    }
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, u64, Counting>::open(dir.path(), 1)?;
    db.load_sorted(0, [(1, 10)])?;
    for (policy, hit) in [
        (CachePolicy::Disabled, false),
        (
            CachePolicy::Branches {
                pages: 1,
                bytes: 512,
            },
            false,
        ),
        (CachePolicy::All { pages: 1, bytes: 1 }, false),
        (
            CachePolicy::All {
                pages: 0,
                bytes: 512,
            },
            false,
        ),
        (
            CachePolicy::All {
                pages: 1,
                bytes: 512,
            },
            true,
        ),
    ] {
        DECODES.store(0, Relaxed);
        let mut view = db.read_session(policy)?;
        assert_eq!(DECODES.load(Relaxed), 2);
        assert_eq!(view.stats().pages, usize::from(hit));
        assert_eq!(view.stats().hits, 0);
        assert_eq!(view.get(&1)?, Some(10));
        assert_eq!(DECODES.load(Relaxed), if hit { 2 } else { 3 });
        assert_eq!(view.stats().hits, u64::from(hit));
        assert_eq!(view.stats().misses, u64::from(!hit));
    }
    Ok(())
}

#[test]
fn probe_counts_include_failed_reads_and_exclude_skipped_pages() -> io::Result<()> {
    use persist_collections::SnapshotFormat;
    use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
    static FAIL: AtomicBool = AtomicBool::new(false);
    struct Fault;
    impl SnapshotFormat for Fault {
        fn decode<T: serde::de::DeserializeOwned>(r: impl io::Read) -> io::Result<T> {
            if FAIL.swap(false, Relaxed) {
                return Err(io::Error::other("injected decode failure"));
            }
            Postcard::decode(r)
        }
        fn encode<T: serde::Serialize + ?Sized>(w: impl io::Write, v: &T) -> io::Result<()> {
            Postcard::encode(w, v)
        }
    }
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, u64, Fault>::open(dir.path(), 1)?;
    db.load_sorted(0, [(5, 10)])?;
    let mut view = db.read_session(CachePolicy::Disabled)?;
    assert_eq!(view.get(&4)?, None);
    assert_eq!(view.range(&4, &6)?, [(5, 10)]);
    assert_eq!(view.stats(), Default::default());
    FAIL.store(true, Relaxed);
    assert!(view.get(&5).is_err());
    assert_eq!((view.stats().hits, view.stats().misses), (0, 1));
    assert_eq!(view.get(&5)?, Some(10));
    assert_eq!(view.get(&6)?, None);
    assert_eq!((view.stats().hits, view.stats().misses), (0, 3));
    drop(view);

    // A cached branch may be probed before a failing child read.
    let other = tempfile::tempdir()?;
    let mut multi = DurableBPlusTree::<u64, u64, Fault>::open(other.path(), 1)?;
    multi.load_sorted(0, (1..4100).map(|i| (i, i)))?;
    let mut session = multi.read_session(CachePolicy::All {
        pages: 64,
        bytes: 1 << 20,
    })?;
    let seeded = session.stats();
    assert_eq!(seeded.pages, 1);
    FAIL.store(true, Relaxed);
    assert!(session.get(&5).is_err());
    let failed = session.stats();
    assert_eq!((failed.hits, failed.misses), (1, 1));
    assert_eq!((failed.pages, failed.bytes), (seeded.pages, seeded.bytes));
    assert_eq!(session.get(&5)?, Some(5));
    let retry = session.stats();
    assert_eq!(retry.hits, 2);
    assert!(retry.misses > failed.misses);
    assert_eq!(retry.pages, 1 + (retry.misses - failed.misses) as usize);
    Ok(())
}

#[test]
fn warm_lookup_replays_the_same_path_entirely_from_cache() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 11)?;
    db.load_sorted(0, (1..4100).map(|i| (2 * i, i)))?;
    let mut view = db.read_session(CachePolicy::All {
        pages: usize::MAX,
        bytes: usize::MAX,
    })?;
    for key in [2, 3, 4096, 8198, 8199] {
        let before = view.stats();
        let expected = db.get(&key)?;
        assert_eq!(view.get(&key)?, expected);
        let first = view.stats();
        let probes = first.hits - before.hits + (first.misses - before.misses);
        assert!(probes > 1);
        assert_eq!(view.get(&key)?, expected);
        let second = view.stats();
        assert_eq!(second.hits - first.hits, probes);
        assert_eq!(second.misses, first.misses);
        assert_eq!(second.pages, first.pages);
        assert_eq!(second.bytes, first.bytes);
    }
    Ok(())
}

#[test]
fn pinned_cache_matches_uncached_after_eviction_and_arena_switch() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 11)?;
    db.load_sorted(0, (1..4100).map(|i| (i, i)))?;
    let mut cold = db.read_session(CachePolicy::Disabled)?;
    let mut warm = db.read_session(CachePolicy::All {
        pages: 4,
        bytes: 65536,
    })?;
    assert_eq!(warm.get(&1)?, Some(1));
    let mut batch = db.begin_write();
    batch.put(1, 9001);
    batch.remove(4099);
    batch.commit()?;
    db.compact(db.generation())?;
    assert_eq!(db.get(&1)?, Some(9001));
    assert_eq!(db.get(&4099)?, None);
    for key in [1, 4099, 2010, 500, 3050, 800, 1, 4099, 4100] {
        let expected = cold.get(&key)?;
        assert_eq!(warm.get(&key)?, expected);
        assert_eq!(warm.get(&key)?, expected);
    }
    assert!(warm.stats().hits > 0);
    assert!(warm.stats().evictions > 0);
    assert_eq!(cold.get(&1)?, Some(1));
    assert_eq!(cold.get(&4099)?, Some(4099));
    Ok(())
}

#[test]
fn depth_limit_bypasses_warm_pages_without_fifo_changes() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 11)?;
    db.load_sorted(0, (1..4100).map(|i| (2 * i, i)))?;
    let mut view = db.read_session(CachePolicy::All {
        pages: 100,
        bytes: 1 << 20,
    })?;
    assert_eq!(view.get(&1024)?, Some(512));
    let warm = view.stats();
    let depth = warm.hits + warm.misses;
    assert!(depth > 1);
    for levels in [0, 1, 2, 4, usize::MAX] {
        let before = view.stats();
        assert_eq!(view.get_with_cache_depth(&1024, levels)?, Some(512));
        let now = view.stats();
        let hits = depth.min(levels as u64);
        assert_eq!(
            (now.hits - before.hits, now.misses - before.misses),
            (hits, depth - hits)
        );
        assert_eq!(
            (now.pages, now.bytes, now.evictions),
            (warm.pages, warm.bytes, 0)
        );
    }
    for k in [0, 3, 8198, 8199] {
        assert_eq!(view.get_with_cache_depth(&k, 0)?, db.get(&k)?);
    }
    assert_eq!(view.stats().pages, warm.pages);
    Ok(())
}

#[test]
fn key_range_validation_keeps_pinned_and_latest_cache_entries_separate() -> io::Result<()> {
    for changed in [7, 121, 9000] {
        let dir = tempfile::tempdir()?;
        let mut writer = Tree::open(dir.path(), 1)?;
        writer.load_sorted(0, (0..8192).map(|k| (k, k)))?;
        let mut reader = Tree::open(dir.path(), 1)?;
        let mut tx = reader.begin_transaction(
            KeyRange,
            CachePolicy::All {
                pages: 64,
                bytes: 65536,
            },
        )?;
        for key in 0..64 {
            assert_eq!(tx.get(&key)?, Some(key));
        }
        assert_eq!(tx.range(&120, &125)?.len(), 6);
        tx.put(8080, 42);
        let mut update = writer.begin_write();
        update.put(changed, 0);
        update.commit()?;
        if changed == 9000 {
            tx.commit()?;
            writer.refresh()?;
            assert_eq!(writer.get(&8080)?, Some(42));
        } else {
            assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
            assert_eq!(writer.get(&8080)?, Some(8080));
        }
        assert_eq!(writer.get(&changed)?, Some(0));
    }
    Ok(())
}

#[test]
fn read_ahead_matches_direct_on_dense_and_fragmented_snapshots() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, String, Postcard>::open(dir.path(), 1)?;
    db.load_sorted(
        0,
        (0..8192).map(|k| {
            (
                k,
                "x".repeat(if k == 1024 { 20000 } else { k as usize % 48 }),
            )
        }),
    )?;
    let mut pinned = db.read_session(CachePolicy::Disabled)?;
    let mut tx = db.begin_write();
    for k in (0..8192).step_by(53) {
        tx.put(k, "changed".into());
    }
    tx.commit()?;
    let mut current = db.read_session(CachePolicy::Disabled)?;
    for view in [&mut pinned, &mut current] {
        for (lo, hi) in [
            (0, 8191),
            (55, 42),
            (1024, 1024),
            (1811, 3800),
            (8180, 9000),
        ] {
            let expected = view.range(&lo, &hi)?;
            assert_eq!(view.range_with_read_ahead(&lo, &hi)?, expected);
            let mut seen = Vec::new();
            view.try_visit_range(&lo, &hi, |k, v| {
                seen.push((k, v));
                Ok(())
            })?;
            assert_eq!(seen, expected);
            for width in [0, 3, 4, 513, 65536, 1 << 20] {
                seen.clear();
                view.try_visit_range_with_window(&lo, &hi, width, |k, v| {
                    seen.push((k, v));
                    Ok(())
                })?;
                assert_eq!(seen, expected);
                seen.clear();
                view.try_visit_range_dual(&lo, &hi, 513, width, |k, v| {
                    seen.push((k, v));
                    Ok(())
                })?;
                assert_eq!(seen, expected);
                seen.clear();
                view.try_visit_range_streaming(&lo, &hi, width, 513, |k, v| {
                    seen.push((k, v));
                    Ok(())
                })?;
                assert_eq!(seen, expected);
                seen.clear();
                view.try_visit_range_prefetched(&lo, &hi, width, |k, v| {
                    seen.push((k, v));
                    Ok(())
                })?;
                assert_eq!(seen, expected);
                seen.clear();
                view.try_visit_range_adaptive(&lo, &hi, width, |k, v| {
                    seen.push((k, v));
                    Ok(())
                })?;
                assert_eq!(seen, expected);
            }
        }
        assert!(
            view.try_visit_range_with_window(&0, &1, usize::MAX, |_, _| panic!())
                .is_err()
        );
        assert_eq!(view.stats().pages, 0);
    }
    Ok(())
}

#[test]
fn paced_gc_caps_deletions_and_preserves_recent_and_live_history() -> io::Result<()> {
    for mode in [Watermark, ReferenceCounting, MarkAndSweep] {
        let dir = tempfile::tempdir()?;
        let mut writer = Tree::open(dir.path(), 1)?;
        let mut reader = Tree::open(dir.path(), 1)?;
        let mut pin = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        pin.get(&0)?;
        for k in 0..10 {
            let mut tx = writer.begin_write();
            tx.put(k, k);
            tx.commit()?;
        }
        assert_eq!(writer.collect_history_paced(mode, 2, 4)?.files_removed, 0);
        assert_eq!(pin.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
        assert_eq!(writer.collect_history_paced(mode, 2, 0)?.files_removed, 0);
        assert_eq!(writer.collect_history_paced(mode, 2, 1)?.files_removed, 1);
        assert_eq!(writer.collect_history_paced(mode, 2, 8)?.files_removed, 2);
        for _ in 0..6 {
            writer.collect_history_paced(mode, 2, 8)?;
        }
        for k in 0..10 {
            assert_eq!(
                dir.path().join(format!("history/{k}.delta")).exists(),
                k >= 8
            );
        }
    }
    Ok(())
}

#[test]
#[ignore = "manual bursty GC latency measurement"]
fn burst_gc_latency() -> io::Result<()> {
    let mode = std::env::var("GC_MODE").unwrap();
    let dir = tempfile::tempdir()?;
    let mut writer = Tree::open(dir.path(), 1)?;
    let mut reader = Tree::open(dir.path(), 1)?;
    let mut pin = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    pin.get(&0)?;
    writer.load_sorted(0, [(0, 1)])?;
    let mut times = Vec::new();
    let mut peak = 0;
    let (burst, ticks, cap) = match std::env::var("GC_BURST").as_deref() {
        Ok("512") => (512, 24, 64),
        _ => (96, 16, 16),
    };
    for _ in 0..12 {
        for i in 0..burst {
            std::fs::write(
                dir.path().join(format!("history/stage-{i}.delta.tmp")),
                [1; 512],
            )?;
        }
        let mut pending = burst;
        for _ in 0..ticks {
            let t = std::time::Instant::now();
            let stats = match mode.as_str() {
                "eager" => writer.collect_history(Eager)?,
                "paced" => writer.collect_history_paced(Watermark, 0, cap)?,
                "fixed" => writer.collect_history(Incremental { max_files: 128 })?,
                _ => panic!("unknown GC mode"),
            };
            times.push(t.elapsed().as_nanos());
            pending -= stats.files_removed;
            peak = peak.max(pending);
            assert_eq!(stats.oldest_active, Some(0));
        }
        assert_eq!(pending, 0);
    }
    assert_eq!(pin.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    times.sort_unstable();
    println!(
        "{mode},{},{:.3},{:.3},{:.3},{peak}",
        times.len(),
        times[(times.len() * 95).div_ceil(100) - 1] as f64 / 1000.,
        times[times.len() - 1] as f64 / 1000.,
        times.iter().sum::<u128>() as f64 / 1e6
    );
    Ok(())
}

#[test]
fn manual_busy_skip_preserves_stages_and_retry_respects_pins() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut tree = Tree::open(dir.path(), 1)?;
    let mut reader = Tree::open(dir.path(), 1)?;
    let pin = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    tree.load_sorted(0, [(0, 1)])?;
    let stage = dir.path().join("history/stage-test.delta.tmp");
    std::fs::write(&stage, b"test")?;
    let guard = tree.locked_session(CachePolicy::Disabled)?;
    for mode in [Watermark, ReferenceCounting, MarkAndSweep] {
        assert!(tree.try_collect_history_with(mode, Eager)?.is_none());
        assert!(stage.exists());
    }
    drop(guard);
    let result = tree.try_collect_history_with(MarkAndSweep, Eager)?.unwrap();
    assert_eq!(result.files_removed, 1);
    assert!(!stage.exists());
    assert_eq!(result.oldest_active, Some(0));
    drop(pin);
    assert_eq!(tree.collect_history(Eager)?.files_removed, 1);
    Ok(())
}

#[test]
#[ignore = "manual foreground latency with concurrent collection"]
fn foreground_gc_latency() -> io::Result<()> {
    use std::time::{Duration, Instant};
    let mode = std::env::var("GC_MODE").unwrap();
    let dir = tempfile::tempdir()?;
    let mut writer = Tree::open(dir.path(), 1)?;
    let collector = Tree::open(dir.path(), 1)?;
    let mut lat = Vec::new();
    let start = Instant::now();
    let (busy, deleted) = std::thread::scope(|scope| -> io::Result<_> {
        let (send, recv) = std::sync::mpsc::channel();
        let method = mode.as_str();
        let gc = scope.spawn(move || -> io::Result<_> {
            let mut busy = 0;
            let mut deleted = 0;
            let mut streak = 0;
            for () in recv {
                std::thread::sleep(Duration::from_micros(200));
                let result = match method {
                    "blocking" => Some(collector.collect_history(Eager)?),
                    "bounded" if streak >= 3 => Some(collector.collect_history(Eager)?),
                    "try" | "bounded" => collector.try_collect_history_with(Watermark, Eager)?,
                    "off" => continue,
                    _ => panic!("unknown mode"),
                };
                match result {
                    Some(stats) => {
                        deleted += stats.files_removed;
                        streak = 0;
                    }
                    None => {
                        busy += 1;
                        streak += 1;
                    }
                }
            }
            Ok((busy, deleted))
        });
        for i in 0..128 {
            let t = Instant::now();
            let mut tx = writer.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
            tx.put(i, i);
            if i % 4 == 0 {
                send.send(()).unwrap();
            }
            tx.commit()?;
            lat.push(t.elapsed().as_micros());
        }
        drop(send);
        gc.join().unwrap()
    })?;
    let foreground = start.elapsed().as_secs_f64();
    let drain = writer.collect_history(Eager)?.files_removed;
    let total = start.elapsed().as_secs_f64();
    assert_eq!(deleted + drain, 128);
    assert_eq!(writer.len(), 128);
    lat.sort_unstable();
    println!(
        "{mode},128,{:.3},{:.3},{:.1},{},{},{},{},{busy},{drain}",
        foreground * 1000.,
        total * 1000.,
        128. / total,
        lat[63],
        lat[121],
        lat[126],
        lat[127]
    );
    Ok(())
}

#[test]
fn key_range_covers_points_and_absent_blind_writes() -> io::Result<()> {
    for changed in [2, 3, 5, 7, 8, 9] {
        let dir = tempfile::tempdir()?;
        let mut reader = Tree::open(dir.path(), 1)?;
        reader.load_sorted(0, [(3, 30), (7, 70)])?;
        let mut writer = Tree::open(dir.path(), 1)?;
        let mut tx = reader.begin_transaction(KeyRange, CachePolicy::Disabled)?;
        tx.range(&3, &7)?;
        for key in [2, 3, 7] {
            tx.get(&key)?;
        }
        tx.put(5, 50);
        tx.put(8, 80);
        let mut w = writer.begin_write();
        w.put(changed, 99);
        w.commit()?;
        if changed == 9 {
            tx.commit()?;
        } else {
            assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
        }
    }
    Ok(())
}

#[test]
fn visitor_failure_stops_at_prefix_and_session_remains_usable() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut tree = Tree::open(dir.path(), 1)?;
    tree.load_sorted(0, (0..8192).map(|k| (k, k)))?;
    let mut view = tree.read_session(CachePolicy::Disabled)?;
    let mut seen = 0;
    let err = view
        .try_visit_range(&0, &8191, |k, v| {
            assert_eq!((k, v), (seen, seen));
            if k == 2049 {
                return Err(io::Error::other("visitor stopped"));
            }
            seen += 1;
            Ok(())
        })
        .unwrap_err();
    assert_eq!(err.to_string(), "visitor stopped");
    assert_eq!(seen, 2049);
    assert_eq!(view.get(&2050)?, Some(2050));
    Ok(())
}

#[test]
fn paced_cleanup_rechecks_deferred_pins() -> io::Result<()> {
    for mode in [Watermark, ReferenceCounting, MarkAndSweep] {
        let dir = tempfile::tempdir()?;
        let mut tree = Tree::open(dir.path(), 1)?;
        let mut other = Tree::open(dir.path(), 1)?;
        let history = dir.path().join("history");
        std::fs::create_dir_all(&history)?;
        for g in 0..5 {
            std::fs::File::create(history.join(format!("{g}.pin")))?;
        }
        tree.collect_history_paced(mode, 0, 0)?;
        assert_eq!(std::fs::read_dir(&history)?.count(), 5);
        let pin = other.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        for remaining in [3, 1, 1] {
            let stats = tree.collect_history_paced(mode, 0, 2)?;
            assert_eq!(stats.oldest_active, Some(0));
            assert!(history.join("0.pin").exists());
            assert_eq!(std::fs::read_dir(&history)?.count(), remaining);
        }
        drop(pin);
        tree.collect_history_paced(mode, 0, 2)?;
        assert_eq!(std::fs::read_dir(&history)?.count(), 0);
        tree.refresh()?;
    }
    Ok(())
}

#[test]
fn borrowed_string_routes_survive_fifo_eviction_and_depth_changes() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut tree = DurableBPlusTree::<String, u64, Postcard>::open(dir.path(), 1)?;
    tree.load_sorted(0, (0..8192).map(|i| (format!("{i:064}"), i)))?;
    for pages in [1, 3, 128] {
        let mut view = tree.read_session(CachePolicy::All {
            pages,
            bytes: 1 << 20,
        })?;
        for i in 0..512 {
            let k = i * 7919 % 8300;
            assert_eq!(
                view.get_with_cache_depth(&format!("{k:064}"), (i % 6) as usize)?,
                (k < 8192).then_some(k)
            );
        }
        assert!(view.stats().evictions > 0);
    }
    Ok(())
}

#[test]
fn point_tracking_survives_later_ranges_and_gaps() -> io::Result<()> {
    for strategy in [KeyRange, VersionHistory] {
        for changed in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] {
            let dir = tempfile::tempdir()?;
            let mut writer = Tree::open(dir.path(), 1)?;
            writer.load_sorted(0, [(2, 20), (4, 40), (7, 70)])?;
            let mut reader = Tree::open(dir.path(), 1)?;
            let mut tx = reader.begin_transaction(strategy, CachePolicy::Disabled)?;
            tx.get_after_range(&1)?;
            tx.range(&2, &4)?;
            for k in 2..=4 {
                tx.get_after_range(&k)?;
            }
            tx.range(&7, &8)?;
            tx.get_after_range(&5)?;
            tx.get_after_range(&8)?;
            tx.range(&9, &6)?;
            tx.put(9, 90);
            let mut w = writer.begin_write();
            w.put(changed, 99);
            w.commit()?;
            if matches!(changed, 6 | 10) {
                tx.commit()?;
            } else {
                assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
            }
        }
    }
    Ok(())
}

#[test]
fn paced_count_matches_full_backlog_at_quarter_boundaries() -> io::Result<()> {
    for (deltas, stages, cap) in [
        (9, 0, 3),
        (10, 1, 3),
        (10, 2, 3),
        (10, 3, 3),
        (15, 14, 3),
        (15, 1, 0),
        (15, 1, u64::MAX),
    ] {
        let dir = tempfile::tempdir()?;
        let tree = Tree::open(dir.path(), 1)?;
        let path = dir.path().join("history");
        std::fs::create_dir_all(&path)?;
        for g in 0..deltas {
            std::fs::File::create(path.join(format!("{g}.delta")))?;
        }
        for g in 0..stages {
            std::fs::File::create(path.join(format!("stage-{g}.delta.tmp")))?;
        }
        let gc = tree.collect_history_paced(Watermark, 0, cap)?;
        assert_eq!(gc.files_removed, u64::div_ceil(deltas + stages, 4).min(cap));
    }
    Ok(())
}

#[test]
fn damaged_sidecar_index_blocks_even_disjoint_writes() -> io::Result<()> {
    for truncate in [true, false] {
        let dir = tempfile::tempdir()?;
        let mut reader = Tree::open(dir.path(), 1)?;
        let mut writer = Tree::open(dir.path(), 1)?;
        let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        tx.put(2, 42);
        writer.load_sorted(0, [(1, 10)])?;
        let path = dir.path().join("history/0.delta");
        let mut raw = std::fs::read(&path)?;
        if truncate {
            raw.clear();
        } else {
            *raw.last_mut().unwrap() ^= 1;
        }
        std::fs::write(path, raw)?;
        assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::InvalidData);
        writer.refresh()?;
        assert_eq!(writer.get(&2)?, None);
    }
    Ok(())
}

#[test]
fn reconstructed_pin_paths_delete_only_canonical_names() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let tree = Tree::open(dir.path(), 1)?;
    let history = dir.path().join("history");
    std::fs::create_dir_all(&history)?;
    let keep = ["00.pin", "+1.pin", "18446744073709551616.pin", "0.pin.bak"];
    let stale = ["0.pin", "1.pin", "18446744073709551615.pin"];
    for name in keep.into_iter().chain(stale) {
        std::fs::write(history.join(name), b"test")?;
    }
    tree.collect_history_paced(Watermark, 0, 1)?;
    assert_eq!(std::fs::read_dir(&history)?.count(), keep.len() + 2);
    tree.collect_history(Eager)?;
    for name in stale {
        assert!(!history.join(name).exists());
    }
    for name in keep {
        assert_eq!(std::fs::read(history.join(name))?, b"test");
    }
    Ok(())
}

#[test]
fn singleton_history_search_checks_fences_and_gaps() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let open = || Tree::open(dir.path(), 1);
    let mut writer = open()?;
    let keys = [0, 2, 3, 64, 65, 66, 128, 129, 130, 192, 193, 194, u64::MAX];
    let mut handles = keys.map(|_| open().unwrap());
    let mut pending = Vec::new();
    for (k, db) in keys.into_iter().zip(&mut handles) {
        let mut tx = db.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        assert_eq!(tx.get(&k)?, None);
        pending.push((k, tx));
    }
    writer.load_sorted(0, (1..=97).map(|i| (i * 2, i)))?;
    for (k, tx) in pending {
        if (2..=194).contains(&k) && k % 2 == 0 {
            assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
        } else {
            tx.commit()?;
        }
    }
    Ok(())
}

#[test]
fn page_prefix_preserves_lookup_and_cache_charges() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, String, Postcard>::open(dir.path(), 1)?;
    db.load_sorted(
        0,
        (0..1024).map(|i| (2 * i, "q".repeat((i / 64 * 40) as usize))),
    )?;
    let policy = CachePolicy::All {
        pages: 5,
        bytes: 8192,
    };
    let mut normal = db.read_session(policy)?;
    let mut varied = db.read_session(policy)?;
    let mut bounded = db.read_session(policy)?;
    for i in 0..2049 {
        let k = i * 7919 % 2049;
        let depth = i as usize % 5;
        let expected = normal.get_with_cache_depth(&k, depth)?;
        let got = match i % 3 {
            0 => varied.get_with_read_prefix::<4>(&k, depth)?,
            1 => varied.get_with_read_prefix::<2048>(&k, depth)?,
            _ => varied.get_with_read_prefix::<4096>(&k, depth)?,
        };
        assert_eq!(got, expected);
        assert_eq!(normal.stats(), varied.stats());
        let unit = [1, 257, 4096, 65536][i as usize % 4];
        assert_eq!(
            bounded.get_with_page_prefix(&k, depth, std::num::NonZeroU64::new(unit).unwrap())?,
            expected
        );
        assert_eq!(normal.stats(), bounded.stats());
    }
    Ok(())
}

#[test]
fn sorted_batch_matches_get_across_fences_gaps_and_evictions() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 11)?;
    let mut empty = db.read_session(CachePolicy::Disabled)?;
    assert_eq!(empty.get_sorted_batch(&[0, 1])?, [None, None]);
    drop(empty);
    db.load_sorted(0, (1..4100).map(|i| (2 * i, i)))?;
    let keys: Vec<_> = (0..8210).flat_map(|k| [k, k]).chain([u64::MAX]).collect();
    for policy in [
        CachePolicy::Disabled,
        CachePolicy::All {
            pages: 1,
            bytes: 4096,
        },
        CachePolicy::Branches {
            pages: 128,
            bytes: 65536,
        },
    ] {
        let mut view = db.read_session(policy)?;
        let before = view.stats();
        assert!(view.get_sorted_batch(&[])?.is_empty());
        assert_eq!(
            view.get_sorted_batch(&[4, 3]).unwrap_err().kind(),
            io::ErrorKind::InvalidInput
        );
        assert_eq!(view.stats(), before);
        let got = view.get_sorted_batch(&keys)?;
        assert_eq!(view.get_sparse_sorted_batch(&keys)?, got);
        assert_eq!(
            view.get_sparse_sorted_batch(&[3, 2]).unwrap_err().kind(),
            io::ErrorKind::InvalidInput
        );
        let expected = keys
            .iter()
            .map(|k| view.get(k))
            .collect::<io::Result<Vec<_>>>()?;
        for stride in [17, 32, 127, 257, 1025] {
            let sparse: Vec<_> = keys.iter().copied().step_by(stride).collect();
            let want: Vec<_> = expected.iter().copied().step_by(stride).collect();
            assert_eq!(view.get_sorted_batch(&sparse)?, want);
            assert_eq!(view.get_sparse_sorted_batch(&sparse)?, want);
        }
        assert_eq!(got, expected);
    }
    Ok(())
}

#[test]
fn local_lookup_crosses_ancestor_fences_in_both_directions() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    assert_eq!(
        db.read_session(CachePolicy::Disabled)?.local_lookup()(&7)?,
        None
    );
    db.load_sorted(0, (1..4100).map(|i| (i * 2, i)))?;
    for policy in [
        CachePolicy::Disabled,
        CachePolicy::All {
            pages: 1,
            bytes: 4096,
        },
    ] {
        let mut session = db.read_session(policy)?;
        let mut lookup = session.local_lookup();
        for k in (0..8210)
            .chain((0..8210).rev())
            .chain([2, 2, 8198, u64::MAX, 0, 512, 511, 510])
        {
            let want = (k % 2 == 0 && (2..8200).contains(&k)).then_some(k / 2);
            assert_eq!(lookup(&k)?, want);
        }
    }
    Ok(())
}

#[test]
fn point_cursor_keeps_later_keys_and_resets_each_generation() -> io::Result<()> {
    use persist_collections::ConcurrencyControl::VersionHistory;
    for changed in [false, true] {
        let dir = tempfile::tempdir()?;
        let mut db = Tree::open(dir.path(), 1)?;
        let mut reader = Tree::open(dir.path(), 1)?;
        let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        for k in [1, 3, 255, 511] {
            assert_eq!(tx.get(&k)?, None);
        }
        for generation in 0..2 {
            let mut w = db.begin_write();
            for k in 0..256 {
                w.put(k * 2, generation);
            }
            if generation == 0 && changed {
                w.put(3, 7);
            }
            w.commit()?;
        }
        if changed {
            assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
        } else {
            tx.commit()?;
        }
    }
    Ok(())
}

#[test]
fn range_cursor_keeps_inclusive_ends_across_generations() -> io::Result<()> {
    use persist_collections::ConcurrencyControl::VersionHistory;
    for key in [99, 100, 110, 111, 199, 200, 210, 211] {
        let dir = tempfile::tempdir()?;
        let mut db = Tree::open(dir.path(), 1)?;
        let mut reader = Tree::open(dir.path(), 1)?;
        let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        for (lo, hi) in [(200, 210), (105, 110), (100, 105)] {
            assert!(tx.range(&lo, &hi)?.is_empty());
        }
        for generation in 0..2 {
            let mut w = db.begin_write();
            for k in (0..300).filter(|k| !(99..=111).contains(k) && !(199..=211).contains(k)) {
                w.put(k, generation);
            }
            if generation == 0 {
                w.put(key, 7);
            }
            w.commit()?;
        }
        if (100..=110).contains(&key) || (200..=210).contains(&key) {
            assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
        } else {
            tx.commit()?;
        }
    }
    Ok(())
}

#[test]
fn scratch_reuse_after_callback_error_never_reads_another_file() -> io::Result<()> {
    use persist_collections::ScanBuffers;
    fn check<const P: bool>(mut scratch: ScanBuffers<P>) -> io::Result<()> {
        for value in [10, 11, 12] {
            let dir = tempfile::tempdir()?;
            let mut db = Tree::open(dir.path(), 1)?;
            db.load_sorted(0, (0..8192).map(|k| (k, value)))?;
            let mut session = db.read_session(CachePolicy::Disabled)?;
            let mut next = 0;
            let result = session.try_visit_range_buffered(&0, &8191, &mut scratch, |k, v| {
                assert_eq!((k, v), (next, value));
                next += 1;
                if value == 10 && next == 4000 {
                    return Err(io::Error::other("stop"));
                }
                Ok(())
            });
            if value == 10 {
                assert_eq!(result.unwrap_err().to_string(), "stop");
                assert_eq!(next, 4000);
            } else {
                result?;
                assert_eq!(next, 8192);
            }
        }
        Ok(())
    }
    check(ScanBuffers::dual(65536, 16384)?)?;
    check(ScanBuffers::streaming(65536, 16384)?)?;
    check(ScanBuffers::<false>::adaptive_dual(513, 65536, 16384)?)?;
    check(ScanBuffers::<true>::adaptive_dual(usize::MAX, 513, 0)?)?;
    check(ScanBuffers::<false>::adaptive_dual(0, 3, 0)?)?;
    check(ScanBuffers::dual(0, 0)?)
}

#[test]
fn zero_boundary_keeps_deltas_but_counts_stages() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut reader = Tree::open(dir.path(), 1)?;
    let mut writer = Tree::open(dir.path(), 1)?;
    let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    assert_eq!(tx.get(&7)?, None);
    writer.load_sorted(0, [(7, 42)])?;
    let path = dir.path().join("history");
    let delta = path.join("0.delta");
    let before = std::fs::read(&delta)?;
    for i in 0..5 {
        std::fs::File::create(path.join(format!("stage-{i}.delta.tmp")))?;
    }
    for (keep, count) in [(0, 2), (1, 1)] {
        let gc = writer.collect_history_paced(Watermark, keep, 16)?;
        assert_eq!(gc.oldest_active, Some(0));
        assert_eq!(gc.files_removed, count);
        assert_eq!(std::fs::read(&delta)?, before);
    }
    assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    Ok(())
}

#[test]
fn paced_stages_use_full_count_and_preserve_long_basenames() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let db = Tree::open(dir.path(), 1)?;
    let history = dir.path().join("history");
    std::fs::create_dir_all(&history)?;
    for i in 0..17 {
        std::fs::write(history.join(format!("stage-{i:080}.delta.tmp")), b"stage")?;
    }
    let other = history.join("stage-untouched.delta");
    std::fs::write(&other, b"other")?;
    for (cap, expected) in [(0, 0), (4, 4), (3, 3), (16, 3)] {
        let gc = db.collect_history_paced(Watermark, 0, cap)?;
        assert_eq!(gc.files_removed, expected);
        assert_eq!(gc.bytes_reclaimed, 5 * expected);
    }
    assert_eq!(std::fs::read(other)?, b"other");
    assert_eq!(std::fs::read_dir(history)?.count(), 8);
    Ok(())
}

#[test]
fn full_leaf_search_preserves_hits_gaps_and_snapshot() -> io::Result<()> {
    for len in [0, 1, 15, 16, 17, 256, 513] {
        let dir = tempfile::tempdir()?;
        let mut db = Tree::open(dir.path(), 1)?;
        if len > 0 {
            db.load_sorted(0, (1..=len).map(|i| (i * 3, i)))?;
        }
        let mut view = db.read_session(CachePolicy::All {
            pages: 128,
            bytes: 65536,
        })?;
        let mut writer = db.begin_write();
        writer.put(3, 999);
        writer.commit()?;
        for key in (0..=3 * len + 1).chain([u64::MAX]) {
            let want = (key >= 3 && key <= 3 * len && key % 3 == 0).then_some(key / 3);
            assert_eq!(view.get_with_full_leaf_search(&key)?, want);
            assert_eq!(view.get(&key)?, want);
        }
    }
    Ok(())
}

#[test]
fn selective_watermark_checks_future_and_revisits_deferred_pins() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut tree = Tree::open(dir.path(), 1)?;
    let mut observer = Tree::open(dir.path(), 1)?;
    let pin = observer.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    for k in 0..8 {
        let mut tx = tree.begin_write();
        tx.put(k, k);
        tx.commit()?;
    }
    let path = dir.path().join("history");
    for k in 1..=8 {
        std::fs::write(path.join(format!("{k}.pin")), [])?;
    }
    let future = std::fs::File::create_new(path.join("9.pin"))?;
    future.lock_shared()?;
    assert_eq!(
        tree.collect_watermark_selective(0, 0).unwrap_err().kind(),
        io::ErrorKind::InvalidData
    );
    drop(future);
    for _ in 0..9 {
        let stats = tree.collect_watermark_selective(0, 1)?;
        assert_eq!(stats.oldest_active, Some(0));
        assert_eq!(stats.files_removed, 0);
    }
    assert!(path.join("0.pin").exists());
    for k in 1..=9 {
        assert!(!path.join(format!("{k}.pin")).exists());
    }
    drop(pin);
    assert_eq!(tree.collect_watermark_selective(0, 1)?.oldest_active, None);
    Ok(())
}

#[test]
fn ramp_obeys_caps_preserves_pins_and_resets_after_idle() -> io::Result<()> {
    use persist_collections::HistoryRamp;
    for mode in [Watermark, ReferenceCounting, MarkAndSweep] {
        let dir = tempfile::tempdir()?;
        let mut tree = Tree::open(dir.path(), 1)?;
        let mut reader = Tree::open(dir.path(), 1)?;
        let pin = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        let mut tx = tree.begin_write();
        tx.put(1, 1);
        tx.commit()?;
        let path = dir.path().join("history");
        for i in 0..12 {
            std::fs::File::create_new(path.join(format!("stage-{i}.delta.tmp")))?;
        }
        let mut zero = HistoryRamp::new(u64::MAX, 0);
        assert_eq!(zero.collect(&tree, mode, 0)?.files_removed, 0);
        let mut ramp = HistoryRamp::new(0, 2);
        assert_eq!(ramp.collect(&tree, mode, 0)?.files_removed, 1);
        assert_eq!(ramp.next_limit(), 2);
        let future = std::fs::File::create_new(path.join("2.pin"))?;
        future.lock_shared()?;
        assert!(ramp.collect(&tree, mode, 0).is_err());
        assert_eq!(ramp.next_limit(), 2);
        drop(future);
        for _ in 0..12 {
            let result = ramp.collect(&tree, mode, 0)?;
            assert_eq!(result.oldest_active, Some(0));
            assert!(result.files_removed <= 2);
        }
        assert_eq!(ramp.next_limit(), 1);
        assert!(path.join("0.delta").exists());
        drop(pin);
        assert_eq!(ramp.collect(&tree, mode, 0)?.files_removed, 1);
    }
    Ok(())
}

#[test]
fn mixed_batches_match_reference_after_rollback_and_reopen() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 11)?;
    let mut model: BTreeMap<u64, u64> = (0..2048).map(|k| (2 * k, k)).collect();
    db.load_sorted(0, model.clone())?;
    let mut seed = 17u64;
    for round in 0..16 {
        let mut expected = model.clone();
        let mut batch = db.begin_write();
        for i in 0..32 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let key = match i {
                0 => 0,
                1 => u64::MAX,
                _ => (seed >> 32) % 4096,
            };
            if seed >> 63 == 0 {
                batch.remove(key);
                expected.remove(&key);
            } else {
                batch.put(key, seed);
                expected.insert(key, seed);
            }
            assert_eq!(batch.get(&key)?, expected.get(&key).copied());
        }
        assert_eq!(
            batch.range(&100, &500)?,
            expected
                .range(100..=500)
                .map(|(&k, &v)| (k, v))
                .collect::<Vec<_>>()
        );
        if round % 4 == 3 {
            batch.rollback();
        } else {
            batch.commit()?;
            model = expected;
        }
        drop(db);
        db = Tree::open(dir.path(), 11)?;
        assert_eq!(
            db.range(&0, &u64::MAX)?,
            model.iter().map(|(&k, &v)| (k, v)).collect::<Vec<_>>()
        );
        let keys: Vec<_> = (0..4096).step_by(13).chain([u64::MAX, u64::MAX]).collect();
        let mut view = db.read_session(CachePolicy::All {
            pages: 2,
            bytes: 8192,
        })?;
        assert_eq!(
            view.get_sorted_batch(&keys)?,
            keys.iter()
                .map(|k| model.get(k).copied())
                .collect::<Vec<_>>()
        );
    }
    Ok(())
}

#[test]
#[ignore = "release mixed workload with durable single-key commits"]
fn mixed_latency() -> io::Result<()> {
    use std::time::Instant;
    for writes in [0, 5, 50] {
        let dir = tempfile::tempdir()?;
        let mut db = Tree::open(dir.path(), 11)?;
        db.load_sorted(0, (0..16384).map(|k| (k, k)))?;
        let mut seed = 17u64;
        let mut times = Vec::with_capacity(2000);
        let mut expected: Vec<u64> = (0..16384).collect();
        for i in 0..2200 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let k = (seed >> 32) % 16384;
            let start = Instant::now();
            if (i * 37) % 100 < writes {
                let mut batch = db.begin_write();
                batch.put(k, seed);
                batch.commit()?;
                expected[k as usize] = seed;
            } else {
                assert_eq!(db.get(&k)?, Some(expected[k as usize]));
            }
            if i >= 200 {
                times.push(start.elapsed().as_nanos());
            }
        }
        drop(db);
        assert_eq!(
            Tree::open(dir.path(), 11)?.range(&0, &u64::MAX)?,
            (0u64..).zip(expected).collect::<Vec<_>>()
        );
        times.sort_unstable();
        let ms = times.iter().sum::<u128>() as f64 / 1e6;
        println!(
            "mix,{writes},{ms:.3},{:.1},{},{},{},{}",
            2000000.0 / ms,
            times[999],
            times[1899],
            times[1979],
            times[1997]
        );
    }
    Ok(())
}

fn contention_rounds(rounds: usize) -> io::Result<()> {
    use std::time::Instant;
    for hot in [false, true] {
        let dir = tempfile::tempdir()?;
        let mut db = Tree::open(dir.path(), 1)?;
        db.load_sorted(0, (0..5).map(|k| (k, 0)))?;
        let mut clients = (0..4)
            .map(|_| Tree::open(dir.path(), 1))
            .collect::<io::Result<Vec<_>>>()?;
        let mut counts = [0u64; 5];
        let mut times = Vec::new();
        let start = Instant::now();
        for round in 0..rounds {
            let mut pending = Vec::new();
            for (i, client) in clients.iter_mut().enumerate() {
                client.refresh()?;
                let key = if hot && (round + i) % 5 != 0 {
                    0
                } else {
                    i as u64 + 1
                };
                let mut tx = client.begin_transaction(KeyRange, CachePolicy::Disabled)?;
                let value = tx.get(&key)?.unwrap();
                assert_eq!(value, counts[key as usize]);
                tx.put(key, value + 1);
                pending.push((key, tx));
            }
            let gate = std::sync::Barrier::new(4);
            let mut won = [false; 5];
            std::thread::scope(|s| -> io::Result<()> {
                let gate = &gate;
                let jobs: Vec<_> = pending
                    .into_iter()
                    .map(|(key, tx)| {
                        s.spawn(move || {
                            gate.wait();
                            let before = Instant::now();
                            let result = tx.commit();
                            (key as usize, result, before.elapsed().as_nanos())
                        })
                    })
                    .collect();
                for job in jobs {
                    let (key, result, ns) = job.join().unwrap();
                    times.push(ns);
                    match result {
                        Ok(_) => {
                            assert!(!won[key]);
                            won[key] = true;
                            counts[key] += 1;
                        }
                        Err(e) if e.kind() == io::ErrorKind::WouldBlock && key == 0 => {}
                        Err(e) => return Err(e),
                    }
                }
                Ok(())
            })?;
            assert_eq!(won[0], hot);
        }
        let elapsed = start.elapsed().as_secs_f64();
        let expected: Vec<_> = (0u64..).zip(counts).collect();
        db.refresh()?;
        assert_eq!(db.range(&0, &u64::MAX)?, expected);
        drop(clients);
        drop(db);
        assert_eq!(Tree::open(dir.path(), 1)?.range(&0, &u64::MAX)?, expected);
        let wins = counts.iter().sum::<u64>();
        times.sort_unstable();
        println!(
            "cont,{hot},{},{wins},{:.3},{:.1},{},{}",
            times.len(),
            elapsed * 1000.,
            wins as f64 / elapsed,
            times[times.len() / 2 - 1],
            times[(times.len() * 99).div_ceil(100) - 1]
        );
    }
    Ok(())
}

#[test]
fn contention_reopen() -> io::Result<()> {
    contention_rounds(5)
}

#[test]
#[ignore = "release concurrent commit benchmark"]
fn contention_latency() -> io::Result<()> {
    contention_rounds(50)
}

#[test]
fn repeated_ranges_keep_overlay_and_detect_phantoms() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut a = Tree::open(dir.path(), 1)?;
    a.load_sorted(0, [(1, 1)])?;
    let mut b = Tree::open(dir.path(), 1)?;
    let mut tx = a.begin_transaction(KeyRange, CachePolicy::Disabled)?;
    assert!(tx.range(&2, &8)?.is_empty());
    tx.put(5, 42);
    assert_eq!(tx.range(&2, &8)?, [(5, 42)]);
    tx.remove(5);
    assert!(tx.range(&2, &8)?.is_empty());
    let mut writer = b.begin_write();
    writer.put(8, 9);
    writer.commit()?;
    assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    assert_eq!(b.range(&2, &8)?, [(8, 9)]);
    Ok(())
}

#[test]
fn minimum_batch_respects_pins_caps_and_available_work() -> io::Result<()> {
    use persist_collections::HistoryRamp;
    for mode in [Watermark, ReferenceCounting, MarkAndSweep] {
        let dir = tempfile::tempdir()?;
        let mut tree = Tree::open(dir.path(), 1)?;
        let mut reader = Tree::open(dir.path(), 1)?;
        let mut pin = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        assert_eq!(pin.get(&1)?, None);
        let mut tx = tree.begin_write();
        tx.put(1, 1);
        tx.commit()?;
        let path = dir.path().join("history");
        for i in 0..8 {
            std::fs::File::create_new(path.join(format!("stage-{i}.delta.tmp")))?;
        }
        for (cap, expected) in [(0, 0), (5, 5), (16, 3), (16, 0)] {
            let mut ramp = HistoryRamp::new(cap, cap).with_minimum_batch(u64::MAX);
            assert_eq!(ramp.collect(&tree, mode, 0)?.files_removed, expected);
            assert!(path.join("0.delta").exists());
        }
        assert_eq!(pin.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    }
    Ok(())
}

#[test]
fn adaptive_lookup_preserves_pinned_values_across_locality_changes() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut tree = Tree::open(dir.path(), 1)?;
    tree.load_sorted(0, (0..16384).map(|i| (2 * i, i)))?;
    let mut view = tree.read_session(CachePolicy::All {
        pages: 32,
        bytes: 65536,
    })?;
    let mut lookup = view.adaptive_lookup();
    for round in 0..4 {
        for i in 0..1024 {
            let key = if round % 2 == 0 {
                i * 7919 % 32768
            } else {
                i % 32
            };
            assert_eq!(lookup(&key)?, (key % 2 == 0).then_some(key / 2));
        }
        if round == 0 {
            let mut tx = tree.begin_write();
            tx.put(0, 99);
            tx.commit()?;
        }
    }
    assert_eq!(lookup(&0)?, Some(0));
    assert_eq!(lookup(&u64::MAX)?, None);
    drop(lookup);
    assert!(view.stats().evictions > 64);
    assert_eq!(tree.get(&0)?, Some(99));
    Ok(())
}

#[test]
fn cached_scan_keeps_only_pinned_branches_across_scans() -> io::Result<()> {
    let mut buf = persist_collections::ScanBuffers::dual(1024, 512)?;
    for offset in [0, 10000] {
        let dir = tempfile::tempdir()?;
        let mut db = Tree::open(dir.path(), 11)?;
        db.load_sorted(0, (0..8192).map(|k| (k, k + offset)))?;
        let policy = CachePolicy::Branches {
            pages: 32,
            bytes: 65536,
        };
        let old = db.read_session(policy)?;
        let mut tx = db.begin_write();
        tx.put(4050, 99999);
        tx.commit()?;
        for (index, mut view) in [
            db.read_session(policy)?,
            db.read_session(CachePolicy::Branches {
                pages: 1,
                bytes: 512,
            })?,
            old,
        ]
        .into_iter()
        .enumerate()
        {
            assert_eq!(
                view.scan_cache_stats(),
                persist_collections::ScanCacheStats::default()
            );
            let preloaded = view.stats().pages;
            for (lo, hi) in [(4000, 5000), (0, 8191), (4050, 4050), (5, 3), (4000, 5000)] {
                let before = view.scan_cache_stats();
                let mut rows = Vec::new();
                view.try_visit_range_cached(&lo, &hi, &mut buf, |k, v| {
                    rows.push((k, v));
                    Ok(())
                })?;
                let after = view.scan_cache_stats();
                if lo > hi {
                    assert_eq!(after, before);
                } else if before.misses == 0 {
                    assert_eq!(usize::try_from(after.hits).ok(), Some(preloaded));
                    assert!(after.misses > 0);
                }
                assert_eq!(rows, view.range(&lo, &hi)?);
                assert_eq!(view.stats().hits, 0);
                assert_eq!(view.stats().misses, 0);
            }
            if index == 1 {
                assert!(view.stats().pages <= 1 && view.stats().bytes <= 512);
            } else {
                assert!(view.stats().pages > 1);
                assert!(view.stats().pages <= 32 && view.stats().bytes <= 65536);
                let scans = view.scan_cache_stats();
                assert!(scans.hits > 0);
                view.get(&4050)?;
                assert!(view.stats().hits > 1);
                assert_eq!(view.scan_cache_stats(), scans);
            }
        }
    }
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn data_barrier_overwrites_only_one_slot_and_reopens_torn_prefixes() -> io::Result<()> {
    use persist_collections::AnchorSync;
    let dir = tempfile::tempdir()?;
    let path = dir.path().join("anchor");
    let mut tree = Tree::open(dir.path(), 1)?.with_anchor_sync(AnchorSync::Data);
    tree.load_sorted(0, [(1, 1), (2, 1)])?;
    for generation in 2..=3 {
        let old = std::fs::read(&path)?;
        let mut tx = tree.begin_write();
        tx.put(1, generation);
        tx.put(2, generation);
        assert_eq!(tx.commit()?, generation);
        let new = std::fs::read(&path)?;
        assert_eq!((old.len(), new.len()), (128, 128));
        let start = (generation as usize % 2) * 64;
        let other = 64 - start;
        assert_eq!(old[other..other + 64], new[other..other + 64]);
        let mut image = old;
        for n in 0..=64 {
            image[start..start + n].copy_from_slice(&new[start..start + n]);
            std::fs::write(&path, &image)?;
            let reopened = Tree::open(dir.path(), 1)?;
            let g = reopened.generation();
            assert!(g == generation - 1 || g == generation);
            if n == 64 {
                assert_eq!(g, generation);
            }
            assert_eq!(reopened.get(&1)?, Some(g));
            assert_eq!(reopened.get(&2)?, Some(g));
        }
    }
    Ok(())
}

#[cfg(target_os = "linux")]
mod redo {
    use super::*;
    type Store = persist_collections::RedoTree<u64, u64, Postcard>;
    fn read(store: &Store, key: u64) -> io::Result<Option<u64>> {
        store.lookup(CachePolicy::Disabled)?(&key)
    }

    #[test]
    fn frozen_overlay_survives_rotation_checkpoint_and_reopen() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let open = || {
            Store::open_bounded(
                dir.path(),
                17,
                persist_collections::RedoLimits {
                    keys: 3,
                    bytes: 4096,
                },
            )
        };
        let mut db = open()?;
        let empty = db.read_session(CachePolicy::Disabled)?;
        db.load_sorted([(2, 20), (4, 40), (6, 60)])?;
        db.put_group(vec![(1, 10), (4, 41), (4, 42)])?;
        db.put(7, 70)?;
        let mut old = db.read_session(CachePolicy::Disabled)?;
        db.put(3, 30)?;
        db.put(4, 43)?;
        let mut current = db.read_session(CachePolicy::Disabled)?;
        db.checkpoint()?;
        db.put(5, 50)?;
        drop(db);
        let mut reopened = open()?;
        reopened.checkpoint()?;
        drop(reopened);
        let mut empty = empty;
        assert!(empty.range(&0, &9)?.is_empty());
        let frozen = [(1, 10), (2, 20), (4, 42), (6, 60), (7, 70)];
        for lo in 0..=8 {
            assert_eq!(
                old.get(&lo)?,
                frozen.iter().find(|r| r.0 == lo).map(|r| r.1)
            );
            for hi in 0..=8 {
                assert!(
                    old.range(&lo, &hi)?
                        .into_iter()
                        .eq(frozen.into_iter().filter(|(k, _)| lo <= *k && *k <= hi))
                );
            }
        }
        assert_eq!(
            current.range(&1, &7)?,
            [(1, 10), (2, 20), (3, 30), (4, 43), (6, 60), (7, 70)]
        );
        assert_eq!(
            open()?.read_session(CachePolicy::Disabled)?.get(&5)?,
            Some(50)
        );
        Ok(())
    }

    #[test]
    fn exclusive_replay_before_and_after_checkpoint() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("puts.redo");
        let open = || Store::open(dir.path(), 17);
        let mut db = open()?;
        assert!(open().is_err());
        db.load_sorted([(1, 10), (2, 20)])?;
        for (k, v) in [(1, 11), (3, 30), (1, 12)] {
            db.put(k, v)?;
        }
        assert_eq!(read(&db, 1)?, Some(12));
        drop(db);
        let log = std::fs::read(&path)?;
        let mut db = open()?;
        db.checkpoint()?;
        assert!(db.load_sorted([(1, 999)]).is_err());
        assert_eq!(std::fs::metadata(&path)?.len(), 0);
        drop(db);
        // Root durable, old log not retired yet.
        std::fs::write(&path, &log)?;
        let mut db = open()?;
        for (k, v) in [(1, 12), (2, 20), (3, 30)] {
            assert_eq!(read(&db, k)?, Some(v));
        }
        db.put(1, 13)?;
        db.checkpoint()?;
        assert!(db.load_sorted([(1, 999)]).is_err());
        db.put(4, 40)?;
        drop(db);
        let db = open()?;
        assert_eq!(read(&db, 1)?, Some(13));
        assert_eq!(read(&db, 4)?, Some(40));
        drop(db);
        std::fs::remove_file(path)?;
        assert!(open().is_err());
        Ok(())
    }

    #[cfg(feature = "mmap")]
    #[test]
    fn mapped_overlay_rotates_and_reopens() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let open = || {
            Store::open_bounded(
                dir.path(),
                17,
                persist_collections::RedoLimits {
                    keys: 4,
                    bytes: 4096,
                },
            )
        };
        let mut db = open()?;
        db.load_sorted((0..256).map(|i| (i, i)))?;
        let policy = CachePolicy::All {
            pages: 128,
            bytes: 65536,
        };
        for i in 0..10 {
            // SAFETY: private directory, only this handle modifies the base.
            unsafe {
                db.map_lookup(policy, persist_collections::AccessPattern::Normal)?;
            }
            db.put_group(vec![(i, 300 + i), (i, 400 + i)])?;
            for key in [i, 200, 900] {
                let expected = read(&db, key)?;
                assert_eq!(db.lookup_reused(policy)?(&key)?, expected);
            }
        }
        db.release_lookup();
        assert!(db.retained_stats().is_none());
        // SAFETY: same exclusive ownership until checkpoint.
        unsafe {
            db.map_lookup(policy, persist_collections::AccessPattern::Normal)?;
        }
        db.checkpoint()?;
        assert!(db.retained_stats().is_none());
        drop(db);
        let db = open()?;
        for i in 0..10 {
            assert_eq!(read(&db, i)?, Some(400 + i));
        }
        Ok(())
    }

    #[test]
    fn retained_overlay_tracks_updates_releases_and_publication() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut db = Store::open_bounded(
            dir.path(),
            17,
            persist_collections::RedoLimits {
                keys: 4,
                bytes: 4096,
            },
        )?;
        let policy = CachePolicy::All {
            pages: 128,
            bytes: 65536,
        };
        assert_eq!(db.lookup_reused(policy)?(&3)?, None);
        assert!(db.retained_stats().is_some());
        db.load_sorted((0..256).map(|i| (i, i)))?;
        assert!(db.retained_stats().is_none());
        db.put(1, 77)?;
        assert_eq!(db.lookup_reused(policy)?(&1)?, Some(77));
        assert!(db.retained_stats().is_none());
        assert_eq!(db.lookup_reused(policy)?(&2)?, Some(2));
        let before = db.retained_stats();
        db.put(2, 222)?;
        assert_eq!(db.lookup_reused(policy)?(&2)?, Some(222));
        assert_eq!(db.retained_stats(), before);
        assert_eq!(db.lookup_reused(policy)?(&900)?, None);
        db.put_group(vec![(900, 9), (900, 10)])?;
        assert_eq!(db.lookup_reused(policy)?(&900)?, Some(10));
        for i in 0..25 {
            db.put(i, 1000 + i)?;
            let fresh = {
                let mut get = db.lookup(CachePolicy::Disabled)?;
                (0..30).map(|k| get(&k)).collect::<io::Result<Vec<_>>>()?
            };
            let mut get = db.lookup_reused(policy)?;
            for (k, v) in fresh.into_iter().enumerate() {
                assert_eq!(get(&(k as u64))?, v);
            }
        }
        drop(db.lookup_reused(CachePolicy::Disabled)?);
        assert!(db.retained_stats().is_none());
        assert_eq!(db.lookup_reused(policy)?(&200)?, Some(200));
        db.checkpoint()?;
        assert!(db.retained_stats().is_none());
        assert_eq!(db.lookup_reused(policy)?(&900)?, Some(10));
        db.release_lookup();
        assert!(db.retained_stats().is_none());
        Ok(())
    }

    #[test]
    fn grouped_prefix_matches_individual_frames() -> io::Result<()> {
        let serial = tempfile::tempdir()?;
        let batch = tempfile::tempdir()?;
        let mut one = Store::open(serial.path(), 17)?;
        let mut many = Store::open(batch.path(), 17)?;
        let rows = vec![(2, 20), (1, 12), (2, 21)];
        one.put(1, 11)?;
        many.put(1, 11)?;
        let mut ends = vec![one.pending_usage()?.1 as usize];
        for &(k, v) in &rows {
            one.put(k, v)?;
            ends.push(one.pending_usage()?.1 as usize);
        }
        many.put_group(rows)?;
        assert_eq!(read(&many, 2)?, Some(21));
        drop(one);
        drop(many);
        let file = batch.path().join("puts.redo");
        let bytes = std::fs::read(&file)?;
        assert_eq!(bytes, std::fs::read(serial.path().join("puts.redo"))?);
        for cut in ends[0]..=bytes.len() {
            std::fs::write(&file, &bytes[..cut])?;
            let db = Store::open(batch.path(), 17)?;
            assert_eq!(read(&db, 1)?, Some(if cut >= ends[2] { 12 } else { 11 }));
            assert_eq!(
                read(&db, 2)?,
                if cut < ends[1] {
                    None
                } else if cut < ends[3] {
                    Some(20)
                } else {
                    Some(21)
                }
            );
        }
        Ok(())
    }

    #[test]
    fn group_preflight_before_rotation() -> io::Result<()> {
        use persist_collections::{RedoLimits, RedoSync};
        for sync in [RedoSync::Data, RedoSync::FileOnWrite] {
            let dir = tempfile::tempdir()?;
            let mut db = Store::open_with_sync(
                dir.path(),
                17,
                RedoLimits {
                    keys: 2,
                    bytes: 128,
                },
                sync,
            )?;
            db.put_group(vec![])?;
            db.put(1, 10)?;
            let before = db.pending_usage()?;
            for rows in [vec![(1, 2), (2, 3), (3, 4)], vec![(2, 2); 5]] {
                assert_eq!(
                    db.put_group(rows).unwrap_err().kind(),
                    io::ErrorKind::InvalidInput
                );
                assert_eq!(db.pending_usage()?, before);
            }
            db.put_group(vec![(2, 20), (3, 30)])?;
            drop(db);
            let recovered = Store::open(dir.path(), 17)?;
            for i in 1..=3 {
                assert_eq!(read(&recovered, i)?, Some(i * 10));
            }
        }
        Ok(())
    }

    #[test]
    fn recover_every_partial_append_and_reject_corruption() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("puts.redo");
        let open = || Store::open(dir.path(), 17);
        let mut db = open()?;
        db.put(1, 11)?;
        let first = std::fs::metadata(&path)?.len() as usize;
        db.put(1, 12)?;
        drop(db);
        let log = std::fs::read(&path)?;
        assert!(Store::open(dir.path(), 18).is_err());
        for n in first..=log.len() {
            std::fs::write(&path, &log[..n])?;
            let mut db = open()?;
            assert_eq!(read(&db, 1)?, Some(if n == log.len() { 12 } else { 11 }));
            db.put(3, 33)?;
            drop(db);
            assert_eq!(read(&open()?, 3)?, Some(33));
        }
        for n in [0, 20, 28, log.len() - 1] {
            let mut corrupt = log.clone();
            corrupt[n] ^= 1;
            std::fs::write(&path, &corrupt)?;
            assert!(open().is_err());
            assert_eq!(std::fs::read(&path)?, corrupt);
        }
        Ok(())
    }

    #[test]
    fn bounded_replay_and_preflight_preserve_every_acknowledged_put() -> io::Result<()> {
        use persist_collections::RedoLimits;
        let dir = tempfile::tempdir()?;
        let open = |keys, bytes| Store::open_bounded(dir.path(), 17, RedoLimits { keys, bytes });
        let mut db = open(2, 1024)?;
        db.put(1, 1)?;
        let frame = std::fs::metadata(dir.path().join("puts.redo"))?.len();
        db.put(1, 2)?;
        assert_eq!(db.pending_usage()?, (1, 2 * frame));
        db.put(2, 3)?;
        drop(db);
        let log = dir.path().join("puts.redo");
        let before = std::fs::read(&log)?;
        assert!(open(1, 1024).is_err());
        assert!(open(2, 3 * frame - 1).is_err());
        assert_eq!(std::fs::read(&log)?, before);
        let mut db = open(2, 1024)?;
        db.put(3, 4)?;
        assert_eq!(db.pending_usage()?, (1, frame));
        db.checkpoint()?;
        drop(db);
        let mut db = open(2, frame)?;
        db.put(1, 5)?;
        assert!(db.put(1, u64::MAX).is_err());
        assert_eq!(read(&db, 1)?, Some(5));
        for v in 6..22 {
            db.put(1, v)?;
            assert_eq!(db.pending_usage()?, (1, frame));
            assert_eq!(std::fs::metadata(&log)?.len(), frame);
        }
        drop(db);
        let db = open(2, frame)?;
        for (k, v) in [(1, 21), (2, 3), (3, 4)] {
            assert_eq!(read(&db, k)?, Some(v));
        }
        Ok(())
    }
}

#[cfg(target_os = "linux")]
#[test]
fn shared_descriptors_keep_independent_offsets_and_last_pin() -> io::Result<()> {
    use persist_collections::{PipelinedRedo, RedoLayerCache, RedoLimits};
    let dir = tempfile::tempdir()?;
    let mut db = PipelinedRedo::<u64, u64, Postcard>::open(
        dir.path(),
        17,
        RedoLimits {
            keys: 2,
            bytes: 4096,
        },
    )?;
    db.load_sorted((0..8192).map(|i| (i, i)))?;
    db.put_group(vec![(0, 88), (1, 99)])?;
    db.put(2, 77)?;
    let mut cache = RedoLayerCache::default();
    let mut views = (0..8)
        .map(|_| db.shared_read_session(CachePolicy::Disabled, &mut cache))
        .collect::<io::Result<Vec<_>>>()?;
    let mut last = views.pop().unwrap();
    drop(cache);
    db.put(3, 111)?;
    db.checkpoint()?;
    drop(db);
    let guard = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(dir.path().join("base/readers.0.lock"))?;
    std::thread::scope(|scope| {
        for (i, mut view) in views.into_iter().enumerate() {
            scope.spawn(move || {
                for j in 0..64 {
                    let start = 3 + ((j * 181 + i * 991) % 8000) as u64;
                    assert_eq!(view.get(&start).unwrap(), Some(start));
                    assert!(
                        view.range(&start, &(start + 127))
                            .unwrap()
                            .into_iter()
                            .eq((start..start + 128).map(|k| (k, k)))
                    );
                }
            });
        }
    });
    assert!(matches!(
        guard.try_lock(),
        Err(std::fs::TryLockError::WouldBlock)
    ));
    assert_eq!(last.range(&0, &3)?, [(0, 88), (1, 99), (2, 77), (3, 3)]);
    drop(last);
    guard.try_lock()?;
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn shared_sessions_isolate_rotations_and_independent_stores() -> io::Result<()> {
    use persist_collections::{PipelinedRedo, RedoLayerCache, RedoLimits, RedoReadSession};
    fn is_send<T: Send>() {}
    is_send::<PipelinedRedo<u64, std::cell::Cell<u64>, Postcard>>();
    is_send::<RedoReadSession<u64, std::cell::Cell<u64>, Postcard>>();
    let mut cache = RedoLayerCache::default();
    let open = |dir: &std::path::Path| {
        PipelinedRedo::<u64, u64, Postcard>::open(
            dir,
            1,
            RedoLimits {
                keys: 2,
                bytes: 1024,
            },
        )
    };
    let mut saved = Vec::new();
    for seed in [10, 20] {
        let dir = tempfile::tempdir()?;
        let mut db = open(dir.path())?;
        db.load_sorted([(0, 0), (1, 0), (2, 0), (4, 4)])?;
        db.put_group(vec![(1, seed), (2, seed + 1)])?;
        db.put(3, 3)?;
        let mut a = db.shared_read_session(CachePolicy::Disabled, &mut cache)?;
        db.put(1, seed + 2)?;
        let mut b = db.shared_read_session(CachePolicy::Disabled, &mut cache)?;
        assert_eq!(a.get(&1)?, Some(seed));
        assert_eq!(b.get(&1)?, Some(seed + 2));
        let mut copy = db.read_session(CachePolicy::Disabled)?;
        for lo in 0..6 {
            for hi in 0..6 {
                assert_eq!(b.range(&lo, &hi)?, copy.range(&lo, &hi)?);
            }
        }
        db.put(5, 5)?;
        let mut c = db.shared_read_session(CachePolicy::Disabled, &mut cache)?;
        assert_eq!(c.get(&2)?, Some(seed + 1));
        assert_eq!(c.get(&1)?, Some(seed + 2));
        db.checkpoint()?;
        drop(db);
        let mut db = open(dir.path())?;
        db.put_group(vec![(1, seed + 3), (2, seed + 4)])?;
        db.put(7, 7)?;
        let mut d = db.shared_read_session(CachePolicy::Disabled, &mut cache)?;
        assert_eq!(d.get(&1)?, Some(seed + 3));
        saved.push((dir, a, seed));
    }
    drop(cache);
    for (_dir, mut view, seed) in saved {
        assert_eq!(
            view.range(&0, &4)?,
            [(0, 0), (1, seed), (2, seed + 1), (3, 3), (4, 4)]
        );
    }
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn pipeline_pinned_layers_survive_parallel_reads_and_publication() -> io::Result<()> {
    use persist_collections::{PipelinedRedo, RedoLimits};
    for prepare in [false, true] {
        let dir = tempfile::tempdir()?;
        let open = || {
            PipelinedRedo::<u64, u64, Postcard>::open(
                dir.path(),
                17,
                RedoLimits {
                    keys: 2,
                    bytes: 1024,
                },
            )
        };
        let mut db = open()?;
        if prepare {
            db = db.with_preparation();
        }
        db.load_sorted((0..4096).map(|k| (k, k)))?;
        db.put(1, 10)?;
        db.put(2, 20)?;
        let mut before = db.read_session(CachePolicy::Disabled)?;
        db.put(4096, 41)?;
        db.put(1, 11)?;
        let mut a = db.read_session(CachePolicy::Disabled)?;
        let mut b = db.read_session(CachePolicy::Branches {
            pages: 16,
            bytes: 65536,
        })?;
        let task = std::thread::spawn(move || -> io::Result<()> {
            for i in 0..128 {
                let key = 100 + (i * 37) % 3900;
                assert_eq!(a.get(&key)?, Some(key));
                assert_eq!(a.get(&1)?, Some(11));
                assert_eq!(a.range(&4095, &4096)?, [(4095, 4095), (4096, 41)]);
            }
            Ok(())
        });
        for k in 0..16 {
            db.put(k, 100 + k)?;
        }
        db.checkpoint()?;
        drop(db);
        let mut newest = open()?.read_session(CachePolicy::Disabled)?;
        assert_eq!(newest.get(&1)?, Some(101));
        assert_eq!(before.get(&4096)?, None);
        assert_eq!(before.get(&1)?, Some(10));
        assert_eq!(b.range(&0, &3)?, [(0, 0), (1, 11), (2, 20), (3, 3)]);
        assert_eq!(b.get(&4096)?, Some(41));
        assert_eq!(b.range(&4, &4095)?.len(), 4092);
        task.join().unwrap()?;
    }
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn pipeline_prioritizes_current_puts_and_replays_sealed_first() -> io::Result<()> {
    use persist_collections::{PipelinedRedo, RedoLimits};
    let dir = tempfile::tempdir()?;
    let open = || {
        PipelinedRedo::<u64, u64, Postcard>::open(
            dir.path(),
            17,
            RedoLimits {
                keys: 2,
                bytes: 1024,
            },
        )
    };
    let mut db = open()?;
    assert!(open().is_err());
    db.load_sorted([(1, 1), (2, 2), (3, 3), (4, 4)])?;
    db.put(1, 10)?;
    db.put(2, 20)?;
    let old = dir.path().join("segment-00000000000000000000");
    let sealed = std::fs::read(&old)?;
    db.put(3, 30)?;
    db.put(1, 11)?;
    {
        let mut get = db.lookup(CachePolicy::Disabled)?;
        for (k, v) in [(1, 11), (2, 20), (3, 30), (4, 4)] {
            assert_eq!(get(&k)?, Some(v));
        }
    }
    drop(db);
    // Simulate a durable root with retirement of the prior segment lost.
    std::fs::write(&old, sealed)?;
    let mut db = open()?;
    assert!(!old.exists());
    for i in 0..32 {
        db.put(i % 4, i + 100)?;
        assert_eq!(db.lookup(CachePolicy::Disabled)?(&(i % 4))?, Some(i + 100));
    }
    db.checkpoint()?;
    drop(db);
    let mut db = open()?;
    let mut get = db.lookup(CachePolicy::Disabled)?;
    for k in 0..4 {
        assert_eq!(get(&k)?, Some(k + 128));
    }
    assert_eq!(get(&4)?, Some(4));
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn pipeline_recovers_unpublished_segment_before_partial_active_tail() -> io::Result<()> {
    use persist_collections::{PipelinedRedo, RedoLimits};
    let limits = RedoLimits {
        keys: 3,
        bytes: 1024,
    };
    let open = |path: &std::path::Path| PipelinedRedo::<u64, u64, Postcard>::open(path, 17, limits);
    let first = "segment-00000000000000000000";
    let second = "segment-00000000000000000001";
    let source = tempfile::tempdir()?;
    let mut writer = open(source.path())?;
    writer.put(1, 11)?;
    let prefix = std::fs::metadata(source.path().join(first))?.len() as usize;
    writer.put(2, 22)?;
    drop(writer);
    let image = std::fs::read(source.path().join(first))?;
    for cut in [0, prefix - 1, prefix, image.len() - 1, image.len()] {
        let dir = tempfile::tempdir()?;
        let mut old = open(dir.path())?;
        old.put(1, 10)?;
        old.put(2, 20)?;
        old.put(3, 30)?;
        drop(old);
        // Both epochs exist, but no worker has published the older one.
        std::fs::write(dir.path().join(second), &image[..cut])?;
        let mut db = open(dir.path())?;
        assert!(!dir.path().join(first).exists());
        let mut get = db.lookup(CachePolicy::Disabled)?;
        assert_eq!(get(&1)?, Some(if cut >= prefix { 11 } else { 10 }));
        assert_eq!(get(&2)?, Some(if cut == image.len() { 22 } else { 20 }));
        assert_eq!(get(&3)?, Some(30));
    }
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn prepared_epoch_handles_explicit_checkpoint_reuse_and_restart() -> io::Result<()> {
    use persist_collections::{PipelinedRedo, RedoLimits};
    let dir = tempfile::tempdir()?;
    let open = || {
        PipelinedRedo::<u64, u64, Postcard>::open(
            dir.path(),
            17,
            RedoLimits {
                keys: 1,
                bytes: 1024,
            },
        )
    };
    let mut db = open()?.with_preparation();
    db.put(1, 10)?;
    db.put(2, 20)?;
    db.checkpoint()?;
    let segment = |epoch: u64| dir.path().join(format!("segment-{epoch:020}"));
    assert!(!segment(0).exists());
    assert_eq!(std::fs::metadata(segment(2))?.len(), 0);
    // The root has advanced since the worker prepared epoch 2.
    db.put(1, 11)?;
    db.put(3, 30)?;
    db.put(4, 40)?;
    assert_eq!(db.lookup(CachePolicy::Disabled)?(&2)?, Some(20));
    drop(db);
    assert!(!segment(2).exists());
    assert!(std::fs::metadata(segment(3))?.len() > 0);
    assert_eq!(std::fs::metadata(segment(4))?.len(), 0);
    let mut recovered = open()?;
    for (key, value) in [(1, 11), (2, 20), (3, 30), (4, 40)] {
        assert_eq!(recovered.lookup(CachePolicy::Disabled)?(&key)?, Some(value));
    }
    recovered.put(5, 50)?;
    drop(recovered);
    assert_eq!(open()?.lookup(CachePolicy::Disabled)?(&5)?, Some(50));
    Ok(())
}

#[test]
fn latest_capture_adopts_stale_handles_but_validates_changes_after_capture() -> io::Result<()> {
    use persist_collections::ConcurrencyControl::{Generation, KeyRange, VersionHistory};
    for mode in [Generation, KeyRange, VersionHistory] {
        let dir = tempfile::tempdir()?;
        let mut first = Tree::open(dir.path(), 1)?;
        let mut second = Tree::open(dir.path(), 1)?;
        first.load_sorted(0, [(1, 10), (2, 20)])?;
        assert!(
            matches!(second.begin_transaction(mode,CachePolicy::Disabled),Err(e) if e.kind()==io::ErrorKind::WouldBlock)
        );
        assert_eq!(second.generation(), 0);
        let mut tx = second.begin_latest_transaction(mode, CachePolicy::Disabled)?;
        assert_eq!(tx.get(&1)?, Some(10));
        let mut other = first.begin_write();
        other.put(1, 11);
        other.commit()?;
        assert_eq!(tx.get(&1)?, Some(10));
        tx.put(1, 12);
        assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
        let mut tx = second.begin_latest_transaction(mode, CachePolicy::Disabled)?;
        assert_eq!(tx.get(&1)?, Some(11));
        tx.put(1, 13);
        tx.commit()?;
        assert_eq!(second.get(&1)?, Some(13));
    }
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn linux_access_hints_preserve_pinned_reads() -> io::Result<()> {
    use persist_collections::AccessPattern::{Normal, Random, Sequential};
    let dir = tempfile::tempdir()?;
    let mut tree = Tree::open(dir.path(), 1)?;
    let empty = tree.read_session(CachePolicy::Disabled)?;
    empty.advise_access(Random)?;
    drop(empty);
    tree.load_sorted(0, (0..256).map(|i| (i, i)))?;
    let mut reader = tree.read_session(CachePolicy::Disabled)?;
    let mut batch = tree.begin_write();
    batch.put(7, 99);
    batch.commit()?;
    for hint in [Random, Sequential, Normal, Random] {
        reader.advise_access(hint)?;
        assert_eq!(reader.get(&7)?, Some(7));
        assert_eq!(reader.get(&256)?, None);
        assert_eq!(reader.range(&6, &8)?, [(6, 6), (7, 7), (8, 8)]);
    }
    assert_eq!(tree.get(&7)?, Some(99));
    Ok(())
}

#[test]
fn postcard_binary_values_reopen_vectors_in_both_directions() -> io::Result<()> {
    use persist_collections::BinaryValue;
    let dir = tempfile::tempdir()?;
    let open = || DurableBPlusTree::<u64, Vec<u8>, Postcard>::open(dir.path(), 1);
    let mut original = open()?;
    original.load_sorted(0, (0..128).map(|i| (i, vec![i as u8; i as usize])))?;
    drop(original);
    let mut fast = DurableBPlusTree::<u64, BinaryValue, Postcard>::open(dir.path(), 1)?;
    let mut old = fast.read_session(CachePolicy::Disabled)?;
    let mut tx = fast.begin_write();
    tx.put(5, BinaryValue(vec![255; 4097]));
    tx.commit()?;
    assert_eq!(old.get(&5)?, Some(BinaryValue(vec![5; 5])));
    drop(old);
    fast.compact(fast.generation())?;
    drop(fast);
    let reopened = open()?;
    for i in 0..128 {
        let expected = if i == 5 {
            vec![255; 4097]
        } else {
            vec![i as u8; i as usize]
        };
        assert_eq!(reopened.get(&i)?, Some(expected));
    }
    Ok(())
}

#[test]
fn borrowed_binary_lookup_preserves_cache_and_snapshot() -> io::Result<()> {
    use persist_collections::BinaryValue;
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, BinaryValue, Postcard>::open(dir.path(), 1)?;
    let page = std::num::NonZeroU64::new(4096).unwrap();
    let mut empty = db.read_session(CachePolicy::Disabled)?;
    assert_eq!(empty.get_binary(&0, page)?, None);
    drop(empty);
    db.load_sorted(
        0,
        (0..128).map(|i| {
            let n = [0, 127, 128, 4097][i as usize % 4];
            (2 * i + 1, BinaryValue(vec![i as u8; n]))
        }),
    )?;
    let arena = std::fs::read(dir.path().join("pages.0"))?;
    for policy in [
        CachePolicy::Disabled,
        CachePolicy::Branches {
            pages: 2,
            bytes: 8192,
        },
        CachePolicy::All {
            pages: 4,
            bytes: 65536,
        },
    ] {
        let mut owned = db.read_session(policy)?;
        let mut borrowed = db.read_session(policy)?;
        for i in 0..514 {
            let key = i * 97 % 257;
            let unit = if i % 2 == 0 {
                page
            } else {
                std::num::NonZeroU64::new(257).unwrap()
            };
            let span = std::cell::Cell::new(None);
            let got = borrowed.get_binary_with_span(&key, unit, |range| {
                assert!(span.replace(Some(range)).is_none());
            })?;
            assert_eq!(got, owned.get_with_page_prefix(&key, usize::MAX, unit)?);
            if let Some(range) = span.take() {
                assert!(!matches!(policy, CachePolicy::All { .. }));
                let record = &arena[range.start as usize..range.end as usize];
                assert_eq!(
                    u32::from_le_bytes(record[..4].try_into().unwrap()) as usize + 4,
                    record.len()
                );
            } else {
                assert!(key == 0 || matches!(policy, CachePolicy::All { .. }));
            }
            assert_eq!(borrowed.stats(), owned.stats());
        }
    }
    let mut reader = db.read_session(CachePolicy::Disabled)?;
    let hit = reader.get_binary(&7, page)?;
    let mut tx = db.begin_write();
    tx.put(7, BinaryValue(vec![1]));
    tx.commit()?;
    assert_eq!(reader.get_binary(&7, page)?, hit);
    drop(reader);
    assert_eq!(hit, Some(BinaryValue(vec![3; 4097])));
    Ok(())
}

#[cfg(all(feature = "mmap", target_os = "linux"))]
#[test]
fn mapped_prefix_survives_append_and_switch_back() -> io::Result<()> {
    use persist_collections::AccessPattern;
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 11)?;
    db.load_sorted(0, (0..4096).map(|i| (i, i)))?;
    let mut old = db.read_session(CachePolicy::Disabled)?;
    // SAFETY: private directory, only a cooperating append writer and a pinned arena.
    unsafe {
        old.map_committed(AccessPattern::Random)?;
    }
    let mut tx = db.begin_write();
    tx.put(1, 13);
    tx.commit()?;
    assert_eq!(old.get(&1)?, Some(1));
    assert_eq!(old.get(&4096)?, None);
    assert_eq!(old.get(&4095)?, Some(4095));
    old.use_positioned_reads();
    assert_eq!(old.get(&1)?, Some(1));
    assert_eq!(db.read_session(CachePolicy::Disabled)?.get(&1)?, Some(13));
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn point_hints_keep_order_stats_and_snapshot() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut tree = Tree::open(dir.path(), 11)?;
    let unit = std::num::NonZeroU64::new(4096).unwrap();
    let keys = [40, 1, 3999, 1, 9999];
    assert_eq!(
        tree.read_session(CachePolicy::Disabled)?
            .prefetch_keys(&keys, unit),
        0
    );
    tree.load_sorted(0, (1..4000).map(|k| (k, k + 1)))?;
    let mut old = tree.read_session(CachePolicy::Branches {
        pages: 64,
        bytes: 1 << 20,
    })?;
    let mut tx = tree.begin_write();
    tx.put(1, 123);
    tx.commit()?;
    for chunk in keys.chunks(2) {
        let stats = old.stats();
        let none = old.plan_key_prefixes(chunk, unit, unit, unit.get() - 1);
        assert_eq!((none.requests(), none.pages(), none.issue_if(0)), (0, 0, 0));
        let plan = old.plan_key_prefixes(chunk, unit, unit, unit.get() * 2);
        assert!(plan.pages() <= 2 && plan.requests() as u64 <= plan.pages());
        let mut repeated = chunk.to_vec();
        repeated.extend_from_slice(chunk);
        let same = old.plan_key_prefixes(&repeated, unit, unit, unit.get() * 2);
        assert_eq!(
            (plan.requests(), plan.pages()),
            (same.requests(), same.pages())
        );
        assert_eq!(plan.issue_if(3), 0);
        let requests = same.requests();
        assert!(same.issue_if(1) <= requests);
        assert!(old.prefetch_keys(chunk, unit) <= chunk.len());
        assert!(old.prefetch_key_prefixes(chunk, unit) <= chunk.len());
        assert!(old.prefetch_key_prefixes(chunk, std::num::NonZeroU64::MAX) <= chunk.len());
        assert_eq!(old.stats(), stats);
        for k in chunk {
            assert_eq!(old.get(k)?, (*k < 4000).then_some(k + 1));
        }
    }
    Ok(())
}

#[test]
fn buffered_rewrite_preserves_file_pins_and_history() -> io::Result<()> {
    fn image(limit: Option<std::num::NonZeroUsize>) -> io::Result<Vec<u8>> {
        let dir = tempfile::tempdir()?;
        let mut db = Tree::open(dir.path(), 1)?.with_leaf_boundary(std::num::NonZeroU32::new(512));
        db.load_sorted(0, (0..4096).map(|k| (2 * k, k)))?;
        let mut old = db.read_session(CachePolicy::Disabled)?;
        let mut observer = Tree::open(dir.path(), 1)?;
        let mut tx = observer.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        assert_eq!(tx.get(&2)?, Some(1));
        tx.put(99999, 1);
        let mut changes = db.begin_write();
        for i in 0..4096 {
            if i % 3 == 0 {
                changes.remove(i * 2);
            }
            changes.put(i * 2 + 1, i);
        }
        changes.put(2, 99);
        match limit {
            Some(n) => changes.commit_buffered(n)?,
            None => changes.commit()?,
        };
        assert_eq!(old.get(&2)?, Some(1));
        assert!(tx.commit().is_err());
        let reopened = Tree::open(dir.path(), 1)?;
        let mut view = reopened.read_session(CachePolicy::Disabled)?;
        assert_eq!(view.get(&2)?, Some(99));
        assert_eq!(view.get(&0)?, None);
        assert_eq!(view.get(&8191)?, Some(4095));
        std::fs::read(dir.path().join("pages.0"))
    }
    let expected = image(None)?;
    for n in [1, 100, 512, 4096, 65536] {
        assert_eq!(image(std::num::NonZeroUsize::new(n))?, expected);
    }
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn binary_windows_preserve_missing_duplicate_and_pinned_results() -> io::Result<()> {
    use persist_collections::{BinaryBatch, BinaryValue, adaptive::AdaptivePrefetch};
    let dir = tempfile::tempdir()?;
    let mut tree = DurableBPlusTree::<u64, BinaryValue, Postcard>::open(dir.path(), 17)?;
    tree.load_sorted(
        0,
        (0u64..400).map(|n| (2 * n, BinaryValue(n.to_le_bytes().to_vec()))),
    )?;
    let mut reader = tree.read_session(CachePolicy::Branches {
        pages: 64,
        bytes: 65536,
    })?;
    let mut tx = tree.begin_write();
    tx.put(2, BinaryValue(vec![0]));
    tx.commit()?;
    let page = std::num::NonZeroU64::new(4096).unwrap();
    let keys = [798, 2, 3, 2, 700, 0, 1000, 540, 123];
    let expected = keys
        .iter()
        .map(|k| reader.get_binary(k, page))
        .collect::<io::Result<Vec<_>>>()?;
    assert_eq!(expected[1], Some(BinaryValue(1u64.to_le_bytes().to_vec())));
    assert_eq!(
        reader.get_binary_batch(&keys, page, BinaryBatch::Direct)?,
        expected
    );
    let mut controller = AdaptivePrefetch::new(true, 3, 0).unwrap();
    for size in [1usize, 2, 4, 8, 64, usize::MAX] {
        let keys_per_window = size.try_into().unwrap();
        for bytes in [0, 4095, 4096, 16384, u64::MAX] {
            let plan = BinaryBatch::Ahead {
                keys: keys_per_window,
                bytes,
            };
            assert_eq!(reader.get_binary_batch(&keys, page, plan)?, expected);
            for prefix in [page, std::num::NonZeroU64::MAX] {
                let plan = BinaryBatch::Ahead {
                    keys: keys_per_window,
                    bytes,
                };
                assert_eq!(
                    reader.get_binary_batch_with_prefix(&keys, page, plan, prefix)?,
                    expected
                );
            }
            let plan = BinaryBatch::Adaptive {
                keys: keys_per_window,
                bytes,
                controller: &mut controller,
            };
            assert_eq!(reader.get_binary_batch(&keys, page, plan)?, expected);
        }
    }
    assert!(
        reader
            .get_binary_batch(&[], page, BinaryBatch::Direct)?
            .is_empty()
    );
    Ok(())
}

#[test]
fn inline_history_mixed_chain_preserves_conflicts_and_gc() -> io::Result<()> {
    for strategy in [Watermark, ReferenceCounting, MarkAndSweep] {
        let dir = tempfile::tempdir()?;
        let open = || Tree::open(dir.path(), 1);
        let mut writer = open()?;
        writer.load_sorted(0, [(1, 10)])?;
        let (mut a, mut b, mut c) = (open()?, open()?, open()?);
        let mut changed = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        let mut phantom = b.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        let mut unchanged = c.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        assert_eq!(changed.get(&1)?, Some(10));
        assert!(phantom.range(&40, &45)?.is_empty());
        assert!(unchanged.range(&2, &12)?.is_empty());
        for (key, value, budget) in [(42, 3, 4096usize), (15, 5, 1), (1, 20, 4096)] {
            let mut w = writer.begin_write();
            w.put(key, value);
            w.commit_inline_history(budget.try_into().unwrap())?;
            if key == 15 {
                writer.compact(writer.generation())?;
            }
        }
        assert_eq!(
            writer.collect_history_with(strategy, Eager)?.files_removed,
            0
        );
        assert_eq!(
            changed.commit().unwrap_err().kind(),
            io::ErrorKind::WouldBlock
        );
        assert_eq!(
            phantom.commit().unwrap_err().kind(),
            io::ErrorKind::WouldBlock
        );
        unchanged.commit()?;
        assert_eq!(
            writer.collect_history_with(strategy, Eager)?.files_removed,
            2
        );
        let db = open()?;
        assert_eq!(db.get(&1)?, Some(20));
        assert_eq!(db.get(&42)?, Some(3));
    }
    Ok(())
}

#[test]
fn inline_history_corruption_fails_closed() -> io::Result<()> {
    for part in 0..4 {
        let dir = tempfile::tempdir()?;
        let mut writer = Tree::open(dir.path(), 1)?;
        writer.load_sorted(0, [(1, 10)])?;
        let mut reader = Tree::open(dir.path(), 1)?;
        let mut pin = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        pin.get(&1)?;
        let mut batch = writer.begin_write();
        batch.put(1, 11);
        batch.commit_inline_history(4096.try_into().unwrap())?;
        let path = dir.path().join("pages.0");
        let mut bytes = std::fs::read(&path)?;
        let magic = bytes.windows(8).rposition(|w| w == b"PCDELTA2").unwrap();
        let len = u64::from_le_bytes(bytes[magic - 12..magic - 4].try_into().unwrap()) as usize;
        let at = [magic + 8 - len, magic - 45, magic - 12, magic + 7][part];
        bytes[at] ^= 1;
        std::fs::write(path, bytes)?;
        assert_eq!(pin.commit().unwrap_err().kind(), io::ErrorKind::InvalidData);
    }
    Ok(())
}

#[test]
fn inline_history_unpublished_tail_and_retry() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let open = || Tree::open(dir.path(), 1);
    let anchor = dir.path().join("anchor");
    let pages = dir.path().join("pages.0");
    let mut writer = open()?;
    writer.load_sorted(0, [(1, 10), (2, 20)])?;
    let old = std::fs::read(&anchor)?;
    let size = std::fs::metadata(&pages)?.len() as usize;
    let mut reader = open()?;
    let pin = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    let mut batch = writer.begin_write();
    batch.put(1, 11);
    batch.put(2, 21);
    batch.commit_inline_history(4096.try_into().unwrap())?;
    pin.rollback();
    drop(writer);
    drop(reader);
    let new = std::fs::read(&anchor)?;
    let image = std::fs::read(&pages)?;
    assert!(image[size..].windows(8).any(|w| w == b"PCDELTA2"));
    std::fs::write(&anchor, &old)?;
    for cut in size..=image.len() {
        std::fs::write(&pages, &image[..cut])?;
        let db = open()?;
        assert_eq!(db.generation(), 1);
        assert_eq!((db.get(&1)?, db.get(&2)?), (Some(10), Some(20)));
    }
    for cut in 0..=new.len() {
        let mut torn = old.clone();
        torn[..cut].copy_from_slice(&new[..cut]);
        std::fs::write(&anchor, torn)?;
        let db = open()?;
        let pair = (db.get(&1)?, db.get(&2)?);
        assert!(matches!(
            (db.generation(), pair),
            (1, (Some(10), Some(20))) | (2, (Some(11), Some(21)))
        ));
    }
    std::fs::write(&anchor, old)?;
    std::fs::write(&pages, &image[..image.len() - 1])?;
    let mut writer = open()?;
    let mut batch = writer.begin_write();
    batch.put(2, 31);
    batch.commit()?;
    let db = open()?;
    assert_eq!((db.get(&1)?, db.get(&2)?), (Some(10), Some(31)));
    Ok(())
}

#[test]
fn inline_history_large_batch_falls_back_and_aba_is_valid() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let open = || Tree::open(dir.path(), 1);
    let mut writer = open()?;
    writer.load_sorted(0, [(1, 10)])?;
    let mut reader = open()?;
    let mut pin = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    assert_eq!(pin.get(&1)?, Some(10));
    let mut batch = writer.begin_write();
    for k in 1..=100 {
        batch.put(k, k);
    }
    batch.commit_inline_history(usize::MAX.try_into().unwrap())?;
    assert!(dir.path().join("history/1.delta").is_file());
    let mut batch = writer.begin_write();
    batch.put(1, 10);
    batch.commit_inline_history(4096.try_into().unwrap())?;
    assert!(!dir.path().join("history/2.delta").exists());
    pin.commit()?;
    Ok(())
}

#[test]
fn transaction_history_layout_preserves_conflicts() -> io::Result<()> {
    use persist_collections::ConcurrencyControl::{Generation, KeyRange};
    for mode in [Generation, KeyRange, VersionHistory] {
        for inline in [false, true] {
            for case in 0..4 {
                let dir = tempfile::tempdir()?;
                let open = || Tree::open(dir.path(), 1);
                let mut a = open()?;
                a.load_sorted(0, [(1, 10)])?;
                let (mut b, mut c) = (open()?, open()?);
                let mut guard = c.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
                assert_eq!(guard.get(&2)?, None);
                let mut tx = b.begin_transaction(mode, CachePolicy::Disabled)?;
                match case {
                    0 => assert_eq!(tx.get(&2)?, None),
                    1 => assert!(tx.range(&2, &4)?.is_empty()),
                    2 => tx.put(2, 99),
                    _ => assert_eq!(tx.get(&1)?, Some(10)),
                }
                tx.put(5, 50);
                let mut w = a.begin_transaction(mode, CachePolicy::Disabled)?;
                w.put(2, 20);
                let limit = 4096.try_into().unwrap();
                if inline {
                    w.commit_inline_history(limit)?;
                } else {
                    w.commit()?;
                }
                let r = if inline {
                    tx.commit_inline_history(limit)
                } else {
                    tx.commit()
                };
                let conflict = case != 3 || mode == Generation;
                if conflict {
                    assert_eq!(r.unwrap_err().kind(), io::ErrorKind::WouldBlock);
                } else {
                    r?;
                }
                assert_eq!(
                    guard.commit().unwrap_err().kind(),
                    io::ErrorKind::WouldBlock
                );
                let db = open()?;
                assert_eq!(db.get(&2)?, Some(20));
                assert_eq!(db.get(&5)?, (!conflict).then_some(50));
                let count = std::fs::read_dir(dir.path().join("history"))?
                    .flatten()
                    .filter(|e| e.path().extension().is_some_and(|x| x == "delta"))
                    .count();
                assert_eq!(
                    count,
                    if inline {
                        0
                    } else {
                        1 + usize::from(!conflict)
                    }
                );
            }
        }
    }
    Ok(())
}

#[test]
fn certify_point_groups_and_reject_skew() -> io::Result<()> {
    use persist_collections::CowTransactions;
    use std::time::Duration;
    for mode in 0..8 {
        let case = mode % 4;
        let ceiling = if mode < 4 { 0 } else { u64::MAX };
        let dir = tempfile::tempdir()?;
        let open = || Tree::open(dir.path(), 1);
        open()?.load_sorted(0, [(1, 1), (2, 2)])?;
        let (mut a, mut b, mut c) = (open()?, open()?, open()?);
        let mut pin = c.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        pin.range(&1, &4)?;
        let mut x = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        let mut y = b.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        match case {
            0 => {
                x.put(1, 11);
                y.remove(2);
            }
            1 => {
                x.put(1, 11);
                y.remove(1);
            }
            2 => {
                x.get(&2)?;
                y.get(&1)?;
                x.remove(1);
                y.remove(2);
            }
            _ => {
                assert_eq!(x.get(&3)?, None);
                y.put(3, 30);
                x.put(1, 11);
                y.get(&1)?;
            }
        }
        let (tx, rx) = CowTransactions::channel(open()?, 2);
        let worker = std::thread::spawn(move || {
            rx.serve(
                2.try_into().unwrap(),
                Duration::from_secs(10),
                persist_collections::HistoryPlacement::Inline {
                    limit: 4096.try_into().unwrap(),
                    ceiling,
                },
            )
        });
        let (p, q) = std::thread::scope(|scope| {
            let first = scope.spawn(|| x.commit_grouped(&tx));
            let second = y.commit_grouped(&tx);
            (first.join().unwrap(), second)
        });
        drop(tx);
        worker.join().unwrap()?;
        let results = [p, q];
        assert_eq!(
            results.iter().filter(|r| matches!(r, Ok(2))).count(),
            if case == 0 { 2 } else { 1 }
        );
        for e in results.iter().filter_map(|r| r.as_ref().err()) {
            assert_eq!(e.kind(), io::ErrorKind::WouldBlock);
        }
        let db = open()?;
        assert_eq!(db.generation(), 2);
        assert_eq!(dir.path().join("history/1.delta").exists(), ceiling == 0);
        let first = results[0].is_ok();
        let expected = match (case, first) {
            (0, _) => vec![(1, 11)],
            (1, true) | (3, true) => vec![(1, 11), (2, 2)],
            (1, false) | (2, true) => vec![(2, 2)],
            (2, false) => vec![(1, 1)],
            _ => vec![(1, 1), (2, 2), (3, 30)],
        };
        assert_eq!(db.range(&1, &4)?, expected);
        assert_eq!(pin.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    }
    Ok(())
}

#[test]
fn grouped_transactions_validate_stale_snapshots_and_queue_identity() -> io::Result<()> {
    use persist_collections::{ConcurrencyControl::KeyRange, CowTransactions};
    let dir = tempfile::tempdir()?;
    let open = || Tree::open(dir.path(), 1);
    open()?.load_sorted(0, [(1, 10)])?;
    let (tx, rx) = CowTransactions::channel(open()?, 2);
    let other = tempfile::tempdir()?;
    let mut foreign = Tree::open(other.path(), 1)?;
    let wrong = foreign.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    assert_eq!(
        wrong.commit_grouped(&tx).unwrap_err().kind(),
        io::ErrorKind::InvalidInput
    );
    let (mut a, mut b, mut c) = (open()?, open()?, open()?);
    let wrong = a.begin_transaction(KeyRange, CachePolicy::Disabled)?;
    assert_eq!(
        wrong.commit_grouped(&tx).unwrap_err().kind(),
        io::ErrorKind::Unsupported
    );
    let mut range = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    range.range(&1, &3)?;
    assert_eq!(
        range.commit_grouped(&tx).unwrap_err().kind(),
        io::ErrorKind::Unsupported
    );
    let mut stale = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    stale.put(1, 40);
    let mut independent = b.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    independent.put(2, 20);
    let mut w = c.begin_write();
    w.put(1, 11);
    w.commit()?;
    let worker = std::thread::spawn(move || {
        rx.serve(2.try_into().unwrap(), std::time::Duration::ZERO, None)
    });
    assert_eq!(
        stale.commit_grouped(&tx).unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
    assert_eq!(independent.commit_grouped(&tx)?, 3);
    assert_eq!(b.generation(), 3);
    let read = b.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    assert_eq!(read.commit_grouped(&tx)?, 3);
    drop(tx);
    worker.join().unwrap()?;
    assert_eq!(open()?.range(&1, &3)?, [(1, 11), (2, 20)]);
    Ok(())
}

#[test]
fn rejected_group_member_remains_retryable_on_publication_error() -> io::Result<()> {
    use persist_collections::{
        CertificationWindow, ConflictReply, CowTransactions, SaveOutcomeUnknown,
    };
    use std::time::Duration;
    for notify in [ConflictReply::Immediate, ConflictReply::AfterPublication] {
        let dir = tempfile::tempdir()?;
        let open = || Tree::open(dir.path(), 1);
        open()?.load_sorted(0, [(1, 10)])?;
        let (mut a, mut b) = (open()?, open()?);
        let mut x = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        let mut y = b.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        x.put(1, 11);
        y.put(1, 12);
        std::fs::create_dir_all(dir.path().join("history/1.delta"))?;
        let (tx, rx) = CowTransactions::channel(open()?, 2);
        let worker = std::thread::spawn(move || {
            rx.serve_with(
                2.try_into().unwrap(),
                CertificationWindow::ConflictAware(Duration::from_secs(10)),
                notify,
                None,
            )
        });
        let errors = std::thread::scope(|scope| {
            let first = scope.spawn(|| x.commit_grouped(&tx));
            let second = y.commit_grouped(&tx);
            [first.join().unwrap().unwrap_err(), second.unwrap_err()]
        });
        let unknown = |e: &io::Error| e.get_ref().is_some_and(|e| e.is::<SaveOutcomeUnknown>());
        assert!(unknown(&worker.join().unwrap().unwrap_err()));
        assert_eq!(errors.iter().filter(|e| unknown(e)).count(), 1);
        assert_eq!(
            errors
                .iter()
                .filter(|e| e.kind() == io::ErrorKind::WouldBlock)
                .count(),
            1
        );
        assert_eq!(open()?.get(&1)?, Some(10));
        let later = a.begin_latest_transaction(VersionHistory, CachePolicy::Disabled)?;
        assert_eq!(
            later.commit_grouped(&tx).unwrap_err().kind(),
            io::ErrorKind::BrokenPipe
        );
    }
    Ok(())
}

#[test]
fn grouped_range_phantoms_include_endpoints_and_deletions() -> io::Result<()> {
    use persist_collections::CowTransactions;
    for deleting in [false, true] {
        for shared in [false, true] {
            let dir = tempfile::tempdir()?;
            let open = || Tree::open(dir.path(), 1);
            let initial = if deleting {
                vec![(1, 10), (3, 30), (5, 50)]
            } else {
                vec![(5, 50)]
            };
            open()?.load_sorted(0, initial)?;
            let (mut a, mut b) = (open()?, open()?);
            let mut x = a.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
            let mut y = b.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
            assert!(x.range(&3, &1)?.is_empty());
            let high = if shared { 3 } else { 2 };
            let low = if shared { 1 } else { 3 };
            let expected = if deleting {
                if shared { 2 } else { 1 }
            } else {
                0
            };
            assert_eq!(x.range(&1, &high)?.len(), expected);
            assert_eq!(y.range(&low, &3)?.len(), expected);
            if deleting {
                x.remove(1);
                y.remove(3);
            } else {
                x.put(1, 10);
                y.put(3, 30);
            }
            let (tx, rx) = CowTransactions::channel(open()?, 2);
            let worker = std::thread::spawn(move || {
                rx.serve(
                    2.try_into().unwrap(),
                    std::time::Duration::from_secs(10),
                    Some(4096.try_into().unwrap()),
                )
            });
            let results = std::thread::scope(|scope| {
                let first = scope.spawn(|| x.commit_grouped_ranges(&tx));
                let second = y.commit_grouped_ranges(&tx);
                [first.join().unwrap(), second]
            });
            drop(tx);
            worker.join().unwrap()?;
            let db = open()?;
            assert_eq!(db.generation(), 2);
            assert_eq!(
                results.iter().filter(|r| r.is_err()).count(),
                usize::from(shared)
            );
            for (key, r) in [1, 3].into_iter().zip(results) {
                let present = deleting ^ r.is_ok();
                match r {
                    Ok(g) => assert_eq!(g, 2),
                    Err(e) => assert_eq!(e.kind(), io::ErrorKind::WouldBlock),
                }
                assert_eq!(db.get(&key)?, present.then_some(key * 10));
            }
        }
    }
    Ok(())
}

#[test]
fn grouped_range_checks_stale_versions_in_both_layouts() -> io::Result<()> {
    check_stale_ranges(false, false)
}

#[test]
fn admission_counter_changes_cannot_bypass_range_validation() -> io::Result<()> {
    check_stale_ranges(true, false)
}

#[test]
fn partial_mvcc_stream_tracks_unvisited_suffix_at_group_commit() -> io::Result<()> {
    check_stale_ranges(true, true)
}

fn check_stale_ranges(feedback: bool, partial: bool) -> io::Result<()> {
    use persist_collections::CowTransactions;
    for inline in [None, Some(4096.try_into().unwrap())] {
        let dir = tempfile::tempdir()?;
        let open = || Tree::open(dir.path(), 1);
        let mut writer = open()?;
        writer.load_sorted(0, [(1, 10), (4, 40)])?;
        let (tx, rx) = CowTransactions::channel(open()?, 2);
        let worker = std::thread::spawn(move || {
            if feedback {
                use persist_collections::{CertificationWindow, ConflictReply};
                let mut counter = 0;
                rx.serve_with_admission(
                    2.try_into().unwrap(),
                    CertificationWindow::Fixed(std::time::Duration::from_millis(1)),
                    ConflictReply::AfterPublication,
                    inline,
                    || {
                        counter += 1;
                        counter
                    },
                )?;
                assert_eq!(counter, 4);
                Ok(())
            } else {
                rx.serve(2.try_into().unwrap(), std::time::Duration::ZERO, inline)
            }
        });
        for deleting in [false, true] {
            let mut reader = open()?;
            let mut r = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
            if partial {
                let stop = |k, v| {
                    assert_eq!((k, v), (1, 10));
                    Err(io::Error::other("stop early"))
                };
                let err = if deleting {
                    r.try_visit_range(&1, &3, stop)
                } else {
                    r.try_visit_range_with_window(&1, &3, 0, stop)
                }
                .unwrap_err();
                assert_eq!(err.to_string(), "stop early");
            } else {
                assert_eq!(r.range(&2, &2)?.len(), usize::from(deleting));
            }
            r.range(&4, &6)?;
            r.put(5, 50);
            let mut w = writer.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
            if deleting {
                w.remove(2);
            } else {
                w.put(2, 20);
            }
            w.commit_grouped_ranges(&tx)?;
            assert_eq!(
                r.commit_grouped_ranges(&tx).unwrap_err().kind(),
                io::ErrorKind::WouldBlock
            );
        }
        drop(tx);
        worker.join().unwrap()?;
        assert_eq!(open()?.range(&0, &6)?, [(1, 10), (4, 40)]);
    }
    Ok(())
}

#[test]
fn streaming_overlay_stops_at_every_error_and_preserves_edits() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    db.load_sorted(0, [(2, 2), (4, 4), (6, 6), (8, 8)])?;
    for snapshot in [false, true] {
        let mut batch = if snapshot {
            db.begin_snapshot_write(CachePolicy::Disabled)?
        } else {
            db.begin_write()
        };
        for k in [0, 1, 3, 4, 7, 9, 10] {
            batch.put(k, k + 20);
        }
        for k in [2, 5, 8, 11] {
            batch.remove(k);
        }
        let expected = [
            (0, 20),
            (1, 21),
            (3, 23),
            (4, 24),
            (6, 6),
            (7, 27),
            (9, 29),
            (10, 30),
        ];
        for window in [0, 1, 4096] {
            for stop in 1..=expected.len() {
                let mut seen = Vec::new();
                let result = batch.try_visit_range_with_window(&0, &11, window, |k, v| {
                    seen.push((k, v));
                    if seen.len() == stop {
                        return Err(io::Error::other("halt"));
                    }
                    Ok(())
                });
                assert_eq!(result.unwrap_err().to_string(), "halt");
                assert_eq!(seen, expected[..stop]);
            }
        }
        for lo in 0..=11 {
            for hi in 0..=11 {
                let mut rows = Vec::new();
                batch.try_visit_range(&lo, &hi, |k, v| {
                    rows.push((k, v));
                    Ok(())
                })?;
                assert_eq!(rows, batch.range(&lo, &hi)?);
            }
        }
        assert_eq!(batch.range(&0, &11)?, expected);
    }
    Ok(())
}

#[test]
fn streaming_abort_still_protects_unvisited_gap() -> io::Result<()> {
    use persist_collections::ConcurrencyControl::KeyRange;
    for strategy in [KeyRange, VersionHistory] {
        let dir = tempfile::tempdir()?;
        let mut writer = Tree::open(dir.path(), 1)?;
        writer.load_sorted(0, [(1, 10), (10, 100)])?;
        let mut reader = Tree::open(dir.path(), 1)?;
        let mut tx = reader.begin_transaction(strategy, CachePolicy::Disabled)?;
        tx.put(3, 30);
        tx.try_visit_range(&1, &9, |k, _| {
            assert_eq!(k, 1);
            Err(io::Error::other("stop"))
        })
        .unwrap_err();
        let mut batch = writer.begin_write();
        batch.put(9, 90);
        batch.commit()?;
        assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
        assert_eq!(writer.get(&3)?, None);
    }
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn base_handles_follow_owner_generation_and_private_puts() -> io::Result<()> {
    use persist_collections::{PipelinedRedo, RedoLayerCache, RedoLimits};
    let mut cache = RedoLayerCache::default();
    let mut views = Vec::new();
    let dirs = [tempfile::tempdir()?, tempfile::tempdir()?];
    for (i, dir) in dirs.iter().enumerate() {
        let mut db = PipelinedRedo::<u64, u64, Postcard>::open(
            dir.path(),
            17,
            RedoLimits {
                keys: 8,
                bytes: 4096,
            },
        )?;
        let v = i as u64 * 10;
        db.load_sorted([(1, v)])?;
        views.push((
            v,
            db.shared_read_session(CachePolicy::Disabled, &mut cache)?,
        ));
        db.put(1, v + 1)?;
        views.push((
            v + 1,
            db.shared_read_session(CachePolicy::Disabled, &mut cache)?,
        ));
        db.checkpoint()?;
        views.push((
            v + 1,
            db.shared_read_session(CachePolicy::Disabled, &mut cache)?,
        ));
        views.push((
            v + 1,
            db.shared_read_session(CachePolicy::Disabled, &mut cache)?,
        ));
    }
    drop(cache);
    for (v, mut view) in views {
        assert_eq!(view.get(&1)?, Some(v));
    }
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn frozen_cache_keeps_latest_puts_across_epochs() -> io::Result<()> {
    use persist_collections::{PipelinedRedo, RedoLayout, RedoLimits, RedoSync};
    for policy in [
        CachePolicy::Disabled,
        CachePolicy::Branches {
            pages: 64,
            bytes: 65536,
        },
        CachePolicy::All {
            pages: 2,
            bytes: 65536,
        },
        CachePolicy::All {
            pages: 256,
            bytes: 65536,
        },
    ] {
        let dir = tempfile::tempdir()?;
        let open = || {
            PipelinedRedo::<u64, u64, Postcard>::open_with_layout(
                dir.path(),
                17,
                RedoLimits {
                    keys: 2,
                    bytes: 4096,
                },
                RedoSync::Data,
                RedoLayout::Fixed,
            )
        };
        let mut db = open()?.with_frozen_cache(policy);
        db.load_sorted((0..2048).map(|k| (k, k)))?;
        db.start_preparation()?;
        let mut expected: Vec<_> = (0..2048).collect();
        for (step, key) in [1, 2, 3, 4, 1, 3, 4, 5, 6, 7, 1, 7].into_iter().enumerate() {
            let v = 10000 + step as u64;
            db.put(key, v)?;
            expected[key as usize] = v;
            for _ in 0..2 {
                let mut get = db.lookup(CachePolicy::Disabled)?;
                for k in [1, 2, 3, 4, 5, 6, 7, 100, 511, 1023, 2047, 2048] {
                    assert_eq!(get(&k)?, expected.get(k as usize).copied());
                }
            }
            if step == 2 {
                let stats = db.frozen_stats().unwrap();
                assert!(stats.misses > 0);
                match policy {
                    CachePolicy::Disabled => assert_eq!(stats.hits, 0),
                    CachePolicy::All { pages: 2, .. } => {
                        assert!(stats.pages <= 2 && stats.evictions > 0)
                    }
                    _ => assert!(stats.hits > 0),
                }
            }
            if step == 6 {
                assert!(db.checkpoint_prepared()?);
                assert!(db.frozen_stats().is_none());
            }
        }
        db.checkpoint()?;
        assert!(db.frozen_stats().is_none());
        drop(db);
        let mut db = open()?;
        let mut get = db.lookup(CachePolicy::Disabled)?;
        for (k, v) in expected.into_iter().enumerate() {
            assert_eq!(get(&(k as u64))?, Some(v));
        }
    }
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn reuse_only_transfers_a_matching_pin_and_expires_at_publication() -> io::Result<()> {
    use persist_collections::{PipelinedRedo, RedoLimits};
    let all = CachePolicy::All {
        pages: 256,
        bytes: 65536,
    };
    for (handoff, policy) in [(true, all), (false, all), (true, CachePolicy::Disabled)] {
        let dir = tempfile::tempdir()?;
        let mut db = PipelinedRedo::<u64, u64, Postcard>::open(
            dir.path(),
            17,
            RedoLimits {
                keys: 2,
                bytes: 4096,
            },
        )?
        .with_frozen_cache(policy);
        if handoff {
            db = db.with_cache_handoff();
        }
        db.load_sorted((0..2048).map(|k| (k, k)))?;
        db.put(1, 101)?;
        assert_eq!(db.lookup_reused(all)?(&1)?, Some(101));
        assert!(db.retained_stats().is_none());
        assert_eq!(db.lookup_reused(all)?(&2)?, Some(2));
        db.release_lookup();
        assert!(db.retained_stats().is_none());
        for _ in 0..3 {
            assert_eq!(db.lookup_reused(all)?(&2)?, Some(2));
        }
        let before = db.retained_stats().unwrap();
        assert!(before.hits > 0);
        db.put(2, 102)?;
        db.put(3, 103)?;
        assert!(db.retained_stats().is_none());
        let moved = db.frozen_stats().unwrap();
        if handoff && policy == all {
            assert_eq!(before, moved);
        } else {
            assert_eq!(moved.hits, 0);
        }
        db.release_lookup();
        db.put(2, 202)?;
        for (k, v) in [(1, 101), (2, 202), (3, 103), (4, 4)] {
            assert_eq!(db.lookup_reused(all)?(&k)?, Some(v));
        }
        db.checkpoint()?;
        assert!(db.frozen_stats().is_none() && db.retained_stats().is_none());
        assert_eq!(db.lookup_reused(all)?(&2)?, Some(202));
        assert_eq!(db.lookup_reused(CachePolicy::Disabled)?(&2)?, Some(202));
        assert_eq!(db.retained_stats().unwrap().pages, 0);
    }
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn reused_pages_follow_the_new_root_through_rotations() -> io::Result<()> {
    use persist_collections::{PipelinedRedo, RedoLimits};
    for (pages, mapped) in [(1, false), (256, false), (1, true), (256, true)] {
        if mapped && !cfg!(feature = "mmap") {
            continue;
        }
        let dir = tempfile::tempdir()?;
        let policy = CachePolicy::All {
            pages,
            bytes: 65536,
        };
        let open = || {
            PipelinedRedo::<u64, u64, Postcard>::open(
                dir.path(),
                17,
                RedoLimits {
                    keys: 2,
                    bytes: 4096,
                },
            )
        };
        let mut db = open()?
            .with_frozen_cache(policy)
            .with_cache_handoff()
            .with_pinned_page_reuse();
        #[cfg(feature = "mmap")]
        if mapped {
            use persist_collections::FrozenPrefault;
            // SAFETY: this temporary store has no external writers.
            db = unsafe { db.with_frozen_mapping(persist_collections::AccessPattern::Random) };
            db = db.with_frozen_prefault(if pages == 1 {
                FrozenPrefault::Inline { bytes: 1 }
            } else {
                FrozenPrefault::Worker { bytes: usize::MAX }
            });
        }
        let mut expected: Vec<u64> = (0..512).collect();
        db.load_sorted((0..512).map(|k| (k, k)))?;
        for i in 0..17 {
            let k = i * 29 % 512;
            db.put(k, 1000 + i)?;
            expected[k as usize] = 1000 + i;
            if i == 4 && pages == 256 {
                let stats = db.frozen_stats().unwrap();
                assert!(stats.pages > 1);
                assert_eq!(stats.hits, 0);
            }
            let mut get = db.lookup_reused(policy)?;
            for (j, v) in expected.iter().enumerate() {
                assert_eq!(get(&(j as u64))?, Some(*v));
            }
            assert_eq!(get(&512)?, None);
            drop(get);
            if let Some(stats) = db.frozen_stats() {
                assert!(stats.pages <= pages && stats.bytes <= 65536);
            }
        }
        db.checkpoint()?;
        drop(db);
        let mut reopened = open()?;
        let mut get = reopened.lookup_reused(policy)?;
        for (j, v) in expected.iter().enumerate() {
            assert_eq!(get(&(j as u64))?, Some(*v));
        }
    }
    Ok(())
}

#[test]
fn inline_ceiling_counts_footer_before_publication() -> io::Result<()> {
    let run = |ceiling: Option<u64>, transaction: bool| -> io::Result<(Vec<u8>, u64)> {
        let dir = tempfile::tempdir()?;
        let open = || Tree::open(dir.path(), 1);
        let mut writer = open()?;
        let mut reader = open()?;
        let mut pin = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        assert_eq!(pin.get(&1)?, None);
        let limit = std::num::NonZeroUsize::MAX;
        if transaction {
            let mut tx = writer.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
            tx.put(1, 42);
            tx.commit_inline_history_below(limit, ceiling.unwrap())?;
        } else {
            let mut batch = writer.begin_write();
            batch.put(1, 42);
            match ceiling {
                None => batch.commit_inline_history(limit)?,
                Some(n) => batch.commit_inline_history_below(limit, n)?,
            };
        }
        assert_eq!(pin.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
        let removed = writer.collect_history_with(Watermark, Eager)?.files_removed;
        assert_eq!(open()?.get(&1)?, Some(42));
        Ok((std::fs::read(dir.path().join("pages.0"))?, removed))
    };
    let baseline = run(None, false)?;
    assert_eq!(baseline.1, 0);
    let magic = b"PCDELTA2";
    let end = (baseline
        .0
        .windows(magic.len())
        .position(|w| w == magic)
        .unwrap()
        + magic.len()) as u64;
    for transaction in [false, true] {
        assert_eq!(run(Some(end), transaction)?, baseline);
        assert_eq!(run(Some(end - 1), transaction)?.1, 1);
        assert_eq!(run(Some(0), transaction)?.1, 1);
    }
    Ok(())
}

#[test]
#[cfg(target_os = "linux")]
fn binary_redo_reads_prefer_pending_across_checkpoints() -> io::Result<()> {
    use persist_collections::{BinaryValue, RedoTree};
    let dir = tempfile::tempdir()?;
    let open = || RedoTree::<u64, BinaryValue, Postcard>::open(dir.path(), 1);
    let unit = std::num::NonZeroU64::new(4096).unwrap();
    let mut db = open()?;
    db.load_sorted((0..256).map(|k| (k, BinaryValue(vec![k as u8; 1024]))))?;
    let keys = [0, 3, 255, 300, 301, 3];
    for phase in 0..4 {
        match phase {
            1 => db.put_atomic(vec![
                (3, BinaryValue(vec![])),
                (300, BinaryValue(vec![9; 8193])),
            ])?,
            2 => {
                drop(db);
                db = open()?;
            }
            3 => db.checkpoint()?,
            _ => {}
        }
        for policy in [
            CachePolicy::Disabled,
            CachePolicy::Branches {
                pages: 8,
                bytes: 32768,
            },
            CachePolicy::All {
                pages: 8,
                bytes: 32768,
            },
        ] {
            for k in keys {
                let want = db.lookup_reused(policy)?(&k)?;
                let got = db.lookup_binary_reused(policy, unit)?(&k)?;
                assert_eq!(got, want);
                if phase > 0 && k == 3 {
                    assert_eq!(got, Some(BinaryValue(vec![])));
                }
            }
        }
    }
    Ok(())
}

#[cfg(feature = "mmap")]
#[test]
#[cfg(target_os = "linux")]
fn borrowed_redo_mapping_tracks_each_publication() -> io::Result<()> {
    use persist_collections::{AccessPattern, BinaryValue, RedoTree};
    let dir = tempfile::tempdir()?;
    let mut db = RedoTree::<u64, BinaryValue, Postcard>::open(dir.path(), 1)?;
    let policy = CachePolicy::Branches {
        pages: 8,
        bytes: 32768,
    };
    let unit = std::num::NonZeroU64::new(4096).unwrap();
    db.load_sorted((0..128).map(|k| (k, BinaryValue(vec![0; 1024]))))?;
    for version in 0..3u8 {
        // SAFETY: this private store has one writer; checkpoint drops the pin.
        unsafe {
            db.map_lookup(policy, AccessPattern::Random)?;
        }
        let get = |db: &mut RedoTree<u64, BinaryValue, Postcard>, key| {
            db.lookup_binary_reused(policy, unit)?(&key)
        };
        assert_eq!(get(&mut db, 42)?, Some(BinaryValue(vec![version; 1024])));
        assert_eq!(get(&mut db, 999)?, None);
        db.put_atomic(vec![(42, BinaryValue(vec![version + 1; 1024]))])?;
        assert_eq!(
            get(&mut db, 42)?,
            Some(BinaryValue(vec![version + 1; 1024]))
        );
        db.checkpoint()?;
        assert!(db.retained_stats().is_none());
    }
    Ok(())
}

#[test]
#[cfg(target_os = "linux")]
fn eager_lookup_replaces_old_session_and_respects_pending() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = persist_collections::RedoTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    let p = CachePolicy::All {
        pages: 8,
        bytes: 4096,
    };
    db.load_sorted((0..128).map(|k| (k, k)))?;
    db.prepare_lookup(p)?;
    assert!(db.retained_stats().is_some());
    assert_eq!(db.lookup_reused(p)?(&12)?, Some(12));
    db.put_atomic(vec![(12, 42)])?;
    db.prepare_lookup(p)?;
    let fresh = db.retained_stats().unwrap();
    assert_eq!(db.lookup_reused(p)?(&12)?, Some(42));
    assert_eq!(db.retained_stats(), Some(fresh));
    db.checkpoint()?;
    assert!(db.retained_stats().is_none());
    db.prepare_lookup(p)?;
    assert_eq!(db.lookup_reused(p)?(&12)?, Some(42));
    db.release_lookup();
    assert!(db.retained_stats().is_none());
    Ok(())
}

#[test]
#[cfg(target_os = "linux")]
fn replay_mixed_frame_sizes_discards_torn_tail_before_reappend() -> io::Result<()> {
    use persist_collections::{BinaryValue, RedoLimits, RedoRecovery, RedoSync, RedoTree};
    for recovery in [RedoRecovery::Serial, RedoRecovery::Overlap] {
        let dir = tempfile::tempdir()?;
        let open = || {
            RedoTree::<u64, BinaryValue, Postcard>::open_with_recovery(
                dir.path(),
                1,
                RedoLimits {
                    keys: 6,
                    bytes: u64::MAX,
                },
                RedoSync::Data,
                recovery,
            )
        };
        let mut db = open()?;
        for (i, n) in [7, 32768, 3, 8192, 1].into_iter().enumerate() {
            db.put_atomic(vec![(i as u64, BinaryValue(vec![i as u8; n]))])?;
        }
        let log = dir.path().join("puts.redo");
        let prefix = std::fs::metadata(&log)?.len();
        db.put_atomic(vec![(2, BinaryValue(vec![9; 400]))])?;
        drop(db);
        let f = std::fs::OpenOptions::new().write(true).open(&log)?;
        f.set_len(f.metadata()?.len() - 1)?;
        drop(f);
        let mut db = open()?;
        assert_eq!(std::fs::metadata(&log)?.len(), prefix);
        assert_eq!(
            db.lookup_reused(CachePolicy::Disabled)?(&2)?,
            Some(BinaryValue(vec![2; 3]))
        );
        db.put_atomic(vec![(5, BinaryValue(vec![5; 9]))])?;
        drop(db);
        let mut db = open()?;
        {
            let mut get = db.lookup_reused(CachePolicy::Disabled)?;
            for (i, n) in [7, 32768, 3, 8192, 1, 9].into_iter().enumerate() {
                assert_eq!(get(&(i as u64))?, Some(BinaryValue(vec![i as u8; n])));
            }
        }
        db.put_atomic(vec![(5, BinaryValue(vec![42]))])?;
        drop(db);
        let mut db = open()?;
        assert_eq!(
            db.lookup_reused(CachePolicy::Disabled)?(&5)?,
            Some(BinaryValue(vec![42]))
        );
        drop(db);
        let mut bytes = std::fs::read(&log)?;
        *bytes.last_mut().unwrap() ^= 1;
        std::fs::write(&log, &bytes)?;
        assert!(open().is_err());
        assert_eq!(std::fs::read(&log)?, bytes);
    }
    Ok(())
}

#[test]
#[cfg(target_os = "linux")]
fn decoded_ranges_survive_eviction_and_overlay_checkpoint() -> io::Result<()> {
    use persist_collections::RedoTree;
    let dir = tempfile::tempdir()?;
    let mut db = RedoTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    let all = CachePolicy::All {
        pages: 512,
        bytes: 1 << 20,
    };
    assert!(db.read_session(all)?.range_cached(&0, &100)?.is_empty());
    db.load_sorted((1..8193).map(|i| (2 * i, i)))?;
    db.put_atomic(vec![(0, 11), (512, 55), (513, 44), (20000, 5)])?;
    let mut sessions = [
        CachePolicy::Disabled,
        CachePolicy::All {
            pages: 1,
            bytes: 1 << 20,
        },
        CachePolicy::Branches {
            pages: 2,
            bytes: 1 << 20,
        },
        all,
    ]
    .map(|policy| db.read_session(policy))
    .into_iter()
    .collect::<io::Result<Vec<_>>>()?;
    db.checkpoint()?;
    db.put_atomic(vec![(512, 99)])?;
    for s in &mut sessions {
        for (a, b) in [
            (0, 0),
            (1, 1),
            (0, 20001),
            (512, 512),
            (500, 780),
            (3, 2),
            (20001, u64::MAX),
            (0, 513),
        ] {
            let expected = s.range(&a, &b)?;
            assert_eq!(s.range_cached(&a, &b)?, expected);
            assert_eq!(s.get(&512)?, Some(55));
            assert_eq!(s.range_cached(&a, &b)?, expected);
        }
    }
    assert_eq!(
        db.read_session(all)?.range_cached(&512, &513)?,
        [(512, 99), (513, 44)]
    );
    Ok(())
}

#[test]
fn second_touch_only_controls_leaf_admission() -> io::Result<()> {
    use persist_collections::SecondTouchFilter;
    let mut marks = SecondTouchFilter::new(1.try_into().unwrap());
    for k in [0, u64::MAX, 0] {
        assert!(!marks.admit(k));
    }
    assert!(marks.admit(0));
    assert!(!marks.admit(0));
    marks.clear();
    assert!(!marks.admit(0));
    let dir = tempfile::tempdir()?;
    let mut tree = Tree::open(dir.path(), 1)?;
    tree.load_sorted(0, (0..8192).map(|i| (i, i + 1)))?;
    let mut s = tree.read_session(CachePolicy::All {
        pages: 64,
        bytes: 1 << 20,
    })?;
    let expected = s.range(&111, &111)?;
    marks.clear();
    let mut calls = 0;
    for n in [1, 2, 2] {
        let rows = s.range_with_admission(&111, &111, |addr| {
            calls += 1;
            marks.admit(addr)
        })?;
        assert_eq!(rows, expected);
        assert_eq!(calls, n);
    }
    let prior = s.stats();
    assert_eq!(s.get(&111)?, Some(112));
    assert_eq!(s.stats().misses, prior.misses);
    assert_eq!(
        s.range_with_admission(&0, &8189, |_| false)?,
        s.range(&0, &8189)?
    );
    Ok(())
}

#[test]
fn branch_priority_respects_both_limits_during_mixed_scans() -> io::Result<()> {
    use persist_collections::PageEviction;
    let dir = tempfile::tempdir()?;
    let mut tree = Tree::open(dir.path(), 1)?;
    tree.load_sorted(0, (0..8192).map(|k| (k, k + 1)))?;
    for (pages, bytes) in [
        (0, 4096),
        (1, 1 << 20),
        (3, 1 << 20),
        (512, 4096),
        (512, 1 << 20),
    ] {
        let mut s = tree.read_session_with_eviction(
            CachePolicy::All { pages, bytes },
            PageEviction::BranchPriority,
        )?;
        for k in (0..8100).step_by(47) {
            assert_eq!(s.get(&k)?, Some(k + 1));
            assert_eq!(
                s.range_cached(&k, &(k + 87))?,
                (k..=k + 87).map(|x| (x, x + 1)).collect::<Vec<_>>()
            );
            assert!(s.stats().pages <= pages && s.stats().bytes <= bytes);
        }
    }
    Ok(())
}

#[test]
fn borrowed_ranges_copy_only_owned_snapshot_results() -> io::Result<()> {
    use persist_collections::BinaryValue;
    let dir = tempfile::tempdir()?;
    let mut tree = DurableBPlusTree::<u64, BinaryValue, Postcard>::open(dir.path(), 1)?;
    let branch = CachePolicy::Branches {
        pages: 1,
        bytes: 1 << 20,
    };
    assert!(tree.read_session(branch)?.range_binary(&0, &9)?.is_empty());
    let row = |i: u64| {
        (
            i * 2,
            BinaryValue(vec![
                i as u8;
                match i % 23 {
                    0 => 0,
                    1 => 8193,
                    _ => 33,
                }
            ]),
        )
    };
    tree.load_sorted(0, (1..4097).map(row))?;
    let mut retained = Vec::new();
    for policy in [
        CachePolicy::Disabled,
        branch,
        CachePolicy::All {
            pages: 2,
            bytes: 1 << 20,
        },
    ] {
        let mut s = tree.read_session(policy)?;
        for pass in 0..2 {
            #[cfg(all(feature = "mmap", target_os = "linux"))]
            if pass == 1 {
                // SAFETY: no writer modifies the private tree until s drops.
                unsafe {
                    s.map_committed(persist_collections::AccessPattern::Random)?;
                }
            }
            let _ = pass;
            for (a, b) in [
                (0, 1),
                (1, 2),
                (46, 46),
                (47, 47),
                (51, 50),
                (2, 8192),
                (160, 256),
                (8193, u64::MAX),
            ] {
                let rows = s.range_binary(&a, &b)?;
                #[cfg(unix)]
                {
                    assert!(s.configure_aligned_reads(8192, 8192));
                    assert_eq!(
                        rows,
                        s.range_binary_with_boundary(&a, &b, 4096.try_into().unwrap())?
                    );
                }
                assert_eq!(rows, s.range(&a, &b)?);
                if a == 160 {
                    retained = rows;
                }
            }
        }
    }
    drop(tree);
    drop(dir);
    assert!(retained.into_iter().eq((80..=128).map(row)));
    Ok(())
}

#[cfg(all(target_os = "linux", feature = "mmap"))]
#[test]
fn borrowed_index_is_bounded_sorted_and_pinned() -> io::Result<()> {
    use persist_collections::{AccessPattern, BinaryValue};
    let dir = tempfile::tempdir()?;
    let mut tree = DurableBPlusTree::<u64, BinaryValue, Postcard>::open(dir.path(), 1)?;
    let empty = tree.read_session(CachePolicy::Disabled)?;
    assert!(empty.mapped_binary_index(0)?.unwrap().get(&0).is_none());
    drop(empty);
    let row = |i: u64| {
        (
            2 * i,
            BinaryValue(vec![i as u8; if i.is_multiple_of(7) { 0 } else { 1024 }]),
        )
    };
    tree.load_sorted(0, (0..2048).map(row))?;
    let mut s = tree.read_session(CachePolicy::Disabled)?;
    let budget = 2048 * size_of::<(u64, &[u8])>();
    assert!(s.mapped_binary_index(budget).is_err());
    // SAFETY: the test exclusively owns the store and only appends via
    // the pinned tree protocol until the mapping drops.
    unsafe {
        s.map_committed(AccessPattern::Random)?;
    }
    assert!(s.mapped_binary_index(budget - 1)?.is_none());
    let index = s.mapped_binary_index(budget)?.unwrap();
    assert_eq!(index.reserved_bytes(), budget);
    for i in 0..2048 {
        assert_eq!(index.get(&(i * 2)), Some(row(i).1.0.as_slice()));
        assert_eq!(index.get(&(i * 2 + 1)), None);
    }
    for (a, b) in [
        (1, 0),
        (3, 3),
        (62, 64),
        (127, 4088),
        (4094, u64::MAX),
        (0, u64::MAX),
    ] {
        let mut expected = tree.read_session(CachePolicy::Disabled)?;
        assert!(
            index
                .range(&a, &b)
                .iter()
                .map(|&(k, v)| (k, BinaryValue(v.to_vec())))
                .eq(expected.range(&a, &b)?)
        );
    }
    let mut tx = tree.begin_snapshot_write(CachePolicy::Disabled)?;
    tx.put(2, BinaryValue(vec![55]));
    tx.commit()?;
    assert_eq!(index.get(&2), Some(row(1).1.0.as_slice()));
    assert_eq!(
        tree.read_session(CachePolicy::Disabled)?.get(&2)?,
        Some(BinaryValue(vec![55]))
    );
    Ok(())
}

#[cfg(all(target_os = "linux", feature = "mmap"))]
#[test]
fn sparse_fences_match_dense_index_across_gaps_and_republication() -> io::Result<()> {
    use persist_collections::{AccessPattern, BinaryValue};
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, BinaryValue, Postcard>::open(dir.path(), 1)?;
    let empty = db.read_session(CachePolicy::Disabled)?;
    assert_eq!(empty.mapped_leaf_index(0)?.unwrap().get(&0)?, None);
    drop(empty);
    db.load_sorted(
        0,
        (1..=4096u64).map(|i| (3 * i, BinaryValue(vec![i as u8; (i % 17) as usize * 40]))),
    )?;
    let mut session = db.read_session(CachePolicy::Disabled)?;
    assert!(session.mapped_leaf_index(1 << 20).is_err());
    // SAFETY: this private store only appends under the pinned session.
    unsafe {
        session.map_committed(AccessPattern::Random)?;
    }
    assert!(session.mapped_leaf_index(0)?.is_none());
    let dense = session.mapped_binary_index(1 << 20)?.unwrap();
    let sparse = session.mapped_leaf_index(1 << 15)?.unwrap();
    assert!(sparse.reserved_bytes() <= 1 << 15);
    assert!(session.mapped_binary_index(1 << 15)?.is_none());
    let mut tx = db.begin_snapshot_write(CachePolicy::Disabled)?;
    tx.put(3, BinaryValue(vec![88]));
    tx.commit()?;
    for k in 0..=12291 {
        assert_eq!(sparse.get(&k)?, dense.get(&k));
    }
    for (a, b) in (0..=12291).step_by(11).map(|k| (k, k + 99)).chain([
        (0, 0),
        (6, 3),
        (0, u64::MAX),
        (3, 3),
        (1, 2),
        (12288, 12289),
    ]) {
        let mut rows = Vec::new();
        sparse.visit(&a, &b, |k, v| rows.push((k, v)))?;
        assert_eq!(rows, dense.range(&a, &b));
    }
    Ok(())
}

#[cfg(all(target_os = "linux", feature = "mmap"))]
#[test]
fn mapping_advice_preserves_live_borrowed_indexes() -> io::Result<()> {
    use persist_collections::{AccessPattern, BinaryValue};
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, BinaryValue, Postcard>::open(dir.path(), 1)?;
    db.load_sorted(0, (0..512).map(|i| (i, BinaryValue(vec![i as u8; 1024]))))?;
    let mut s = db.read_session(CachePolicy::Disabled)?;
    assert_eq!(
        s.advise_mapping(AccessPattern::Normal).unwrap_err().kind(),
        io::ErrorKind::InvalidInput
    );
    // SAFETY: no file changes while this private session is mapped.
    unsafe {
        s.map_committed(AccessPattern::Sequential)?;
    }
    let plan = persist_collections::IndexAccess {
        build: AccessPattern::Normal,
        query: AccessPattern::Random,
    };
    assert!(s.mapped_leaf_index_with_access(0, plan)?.is_none());
    assert!(s.mapped_binary_index_with_access(0, plan)?.is_none());
    let dense = s.mapped_binary_index_with_access(1 << 20, plan)?.unwrap();
    let sparse = s.mapped_leaf_index_with_access(1 << 20, plan)?.unwrap();
    let retained = dense.get(&50).unwrap();
    for hint in [
        AccessPattern::Random,
        AccessPattern::Normal,
        AccessPattern::Sequential,
        AccessPattern::Random,
    ] {
        s.advise_mapping(hint)?;
        assert_eq!(retained, &[50; 1024]);
        let mut rows = Vec::new();
        sparse.visit(&31, &127, |k, v| rows.push((k, v)))?;
        assert_eq!(rows, dense.range(&31, &127));
        assert_eq!(sparse.get(&50)?, Some(retained));
    }
    s.use_positioned_reads();
    assert!(s.advise_mapping(AccessPattern::Random).is_err());
    assert_eq!(s.get(&50)?, Some(BinaryValue(vec![50; 1024])));
    Ok(())
}

#[cfg(unix)]
#[test]
fn aligned_reads_preserve_snapshot_and_fallback() -> io::Result<()> {
    use persist_collections::BinaryValue;
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, BinaryValue, Postcard>::open(dir.path(), 1)?
        .with_predicted_leaf_budget(8192.try_into().unwrap())
        .with_leaf_boundary(8192.try_into().ok());
    db.load_sorted(
        0,
        (0..512).map(|i| {
            (
                i,
                BinaryValue(vec![i as u8; if i == 255 { 19321 } else { 1024 }]),
            )
        }),
    )?;
    let mut reference = db.read_session(CachePolicy::Disabled)?;
    let mut session = db.read_session(CachePolicy::Disabled)?;
    let mut cached = db.read_session(CachePolicy::Branches {
        pages: 4,
        bytes: 8192,
    })?;
    let mut planned = persist_collections::ScanBuffers::dual(32768, 0)?;
    let mut density =
        persist_collections::LeafDensity::new(8192.try_into().unwrap(), 1.try_into().unwrap());
    let version = cached.generation();
    let mut observed = Vec::new();
    cached.try_visit_range_planned(&1, &200, 0, &mut planned, &mut density, |k, v| {
        observed.push((k, v));
        Ok(())
    })?;
    assert_eq!(observed, reference.range_binary(&1, &200)?);
    let predicted = density.predict(version);
    assert!(predicted.get() > 1);
    assert_eq!(density.predict(version + 1).get(), 1);
    cached.try_visit_range_planned(&3, &3, 1, &mut planned, &mut density, |_, _| Ok(()))?;
    assert_eq!(density.predict(version), predicted);
    assert!(
        cached
            .try_visit_range_planned(&210, &511, 302, &mut planned, &mut density, |k, _| {
                if k == 265 {
                    Err(io::Error::other("stop"))
                } else {
                    Ok(())
                }
            })
            .is_err()
    );
    assert_eq!(density.predict(version), predicted);
    for estimate in [0, 1, 32, usize::MAX, 7, 0] {
        planned.plan_range(estimate, 7.try_into().unwrap(), 8192.try_into().unwrap());
        let mut actual = Vec::new();
        cached.try_visit_range_cached(&223, &270, &mut planned, |k, v| {
            actual.push((k, v));
            Ok(())
        })?;
        assert_eq!(actual, reference.range_binary(&223, &270)?);
    }
    for hint in [0, 8192, 257, 16384, u64::MAX] {
        let mut buffers = persist_collections::ScanBuffers::dual(32768, 0)?
            .with_leaf_boundary(std::num::NonZeroU64::new(hint));
        for (a, b) in [(0, 511), (240, 270), (500, 512), (4, 1), (0, 12)] {
            let mut rows = Vec::new();
            session.try_visit_range_buffered(&a, &b, &mut buffers, |k, v| {
                rows.push((k, v));
                Ok(())
            })?;
            assert_eq!(rows, reference.range_binary(&a, &b)?);
            for initial in [4, 8192, 32768] {
                let mut early =
                    persist_collections::ScanBuffers::<false>::adaptive_dual(initial, 32768, 512)?
                        .with_leaf_boundary(std::num::NonZeroU64::new(hint))
                        .with_aligned_descent(true);
                for _ in 0..2 {
                    let mut actual = Vec::new();
                    cached.try_visit_range_cached(&a, &b, &mut early, |k, v| {
                        actual.push((k, v));
                        Ok(())
                    })?;
                    assert_eq!(actual, rows);
                }
            }
        }
    }
    let unit = 4096.try_into().unwrap();
    for (size, cap, ok) in [
        (0, 0, false),
        (8192, 8191, false),
        (8192, 8192, true),
        (16384, 16384, true),
        (usize::MAX, usize::MAX, false),
    ] {
        assert_eq!(session.configure_aligned_reads(size, cap), ok);
        for (a, b) in [(0, 511), (223, 270), (511, 512), (7, 6)] {
            assert_eq!(
                session.range_binary_with_boundary(&a, &b, unit)?,
                reference.range_binary(&a, &b)?
            );
        }
        for i in [0, 511, 255, 256, 24, 190, 512, 1, 255, 0] {
            assert_eq!(session.get_binary(&i, unit)?, reference.get(&i)?);
        }
    }
    Ok(())
}

#[cfg(all(target_os = "linux", feature = "mmap"))]
#[test]
fn adaptive_batch_reuses_only_an_existing_mapping() -> io::Result<()> {
    use persist_collections::{AccessPattern, BinaryValue, adaptive::PairedLatency};
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, BinaryValue, Postcard>::open(dir.path(), 1)?;
    db.load_sorted(0, (0..512).map(|i| (i, BinaryValue(vec![i as u8; 1024]))))?;
    let mut s = db.read_session(CachePolicy::Disabled)?;
    assert!(s.configure_aligned_reads(8192, 8192));
    let keys = [0, 511, 512, 511, 23];
    let expected = keys
        .iter()
        .map(|k| s.get(k))
        .collect::<io::Result<Vec<_>>>()?;
    let unit = 4096.try_into().unwrap();
    let mut control = PairedLatency::new(true, 4, 0).unwrap();
    assert_eq!(
        s.adaptive_binary_batch(&keys, unit, true, &mut control)?,
        (expected.clone(), false)
    );
    assert!(!control.active());
    // SAFETY: the private tree remains unchanged throughout this session.
    unsafe {
        s.map_committed(AccessPattern::Random)?;
    }
    for _ in 0..4 {
        for warm in [false, true, true, true, true, true, true] {
            let chosen = warm && control.use_alternative();
            let (values, mapped) = s.adaptive_binary_batch(&keys, unit, warm, &mut control)?;
            assert_eq!(values, expected);
            assert_eq!(mapped, chosen);
            s.advise_mapping(AccessPattern::Random)?;
        }
    }
    let mut heat =
        persist_collections::adaptive::ReadHeat::new(1.try_into().unwrap(), 4, 0).unwrap();
    for _ in 0..8 {
        let (rows, _) = s.observed_binary_batch(&keys, unit, &mut heat)?;
        assert_eq!(rows, expected);
    }
    heat.reset();
    assert!(!s.observed_binary_batch(&keys, unit, &mut heat)?.1);
    s.use_positioned_reads();
    assert!(!s.observed_binary_batch(&keys, unit, &mut heat)?.1);
    assert!(!heat.warm());
    assert_eq!(
        s.adaptive_binary_batch(&keys, unit, true, &mut control)?,
        (expected, false)
    );
    Ok(())
}

#[cfg(unix)]
#[test]
fn committed_tail_stays_with_its_snapshot() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 11)?;
    let mut empty = db.read_session(CachePolicy::Disabled)?;
    assert_eq!(empty.cache_committed_tail(1024)?, 0);
    drop(empty);
    db.load_sorted(0, (1..4100).map(|i| (i, i)))?;
    let mut old = db.read_session(CachePolicy::Disabled)?;
    let extent = old.cache_committed_tail(usize::MAX)?;
    assert!(extent > 1024);
    let mut change = db.begin_write();
    change.put(1, 9001);
    change.remove(4099);
    change.commit()?;
    db.compact(db.generation())?;
    for budget in [extent, 1, 3, 4, extent / 2, extent - 1, 0, usize::MAX] {
        assert_eq!(old.cache_committed_tail(budget)?, extent.min(budget));
        for key in [0, 1, 17, 2011, 4098, 4099, 4100] {
            assert_eq!(old.get(&key)?, (1..4100).contains(&key).then_some(key));
        }
    }
    let mut new = db.read_session(CachePolicy::Disabled)?;
    new.cache_committed_tail(usize::MAX)?;
    assert_eq!(new.get(&1)?, Some(9001));
    assert_eq!(new.get(&4099)?, None);
    Ok(())
}
