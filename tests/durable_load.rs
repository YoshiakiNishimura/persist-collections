#![cfg(feature = "postcard")]
use persist_collections::{DurableBPlusTree, MapChange, Postcard};
use std::io;
type Tree = DurableBPlusTree<u64, u64, Postcard>;

#[test]
fn streamed_load_handles_boundaries_and_reopen() -> io::Result<()> {
    for n in [0, 1, 15, 16, 17, 255, 256, 257, 4097] {
        let dir = tempfile::tempdir()?;
        let mut db = Tree::open(dir.path(), 1)?;
        assert_eq!(db.get(&0)?, None);
        let rows = (0..n).map(|k| (k, k + 42));
        let generation = db.load_sorted(0, rows.clone())?;
        assert_eq!(generation, u64::from(n != 0));
        let mut fresh = Tree::open(dir.path(), 1)?;
        assert_eq!(fresh.len(), n);
        assert_eq!(fresh.range(&0, &u64::MAX)?, rows.collect::<Vec<_>>());
        fresh.publish(generation, [MapChange::Associate { key: n, value: 1 }])?;
        assert_eq!(fresh.get(&n)?, Some(1));
    }
    Ok(())
}

#[test]
fn failed_or_stale_import_cannot_publish_a_partial_tree() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    let mut stale = Tree::open(dir.path(), 1)?;
    for bad in [32, 1] {
        let rows = (0..=32).map(|i| (i, i)).chain([(bad, 99)]);
        assert_eq!(
            db.load_sorted(0, rows).unwrap_err().kind(),
            io::ErrorKind::InvalidInput
        );
        assert!(Tree::open(dir.path(), 1)?.is_empty());
    }
    db.load_sorted(0, [(3, 9)])?;
    assert_eq!(
        stale.load_sorted(0, [(1, 1)]).unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
    assert_eq!(
        db.load_sorted(1, [(4, 9)]).unwrap_err().kind(),
        io::ErrorKind::AlreadyExists
    );
    assert_eq!(Tree::open(dir.path(), 1)?.range(&0, &9)?, [(3, 9)]);
    Ok(())
}

// Stop during serialization after an unpublished page prefix reaches disk.
struct Interrupted;
impl persist_collections::SnapshotFormat for Interrupted {
    fn decode<T: serde::de::DeserializeOwned>(reader: impl io::Read) -> io::Result<T> {
        Postcard::decode(reader)
    }
    fn encode<T: serde::Serialize + ?Sized>(writer: impl io::Write, data: &T) -> io::Result<()> {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static CALLS: AtomicUsize = AtomicUsize::new(0);
        // Buffered bulk imports must cross a full 64 KiB block before the
        // parent kills the process. Direct transfers still stop at page two.
        let stop = if std::env::var_os("PC_TEST_BULK").is_some() {
            1024
        } else {
            1
        };
        if CALLS.fetch_add(1, Ordering::SeqCst) == stop {
            if let Some(marker) = std::env::var_os("PC_TEST_MARKER") {
                std::fs::write(marker, b"ready")?;
                std::thread::sleep(std::time::Duration::from_secs(30));
                return Err(io::Error::other("parent did not kill child"));
            }
            return Err(io::ErrorKind::StorageFull.into());
        }
        Postcard::encode(writer, data)
    }
}

#[test]
fn interrupted_import() {
    let child = std::env::var_os("PC_TEST_MARKER");
    let scratch = child.is_none().then(|| tempfile::tempdir().unwrap());
    let dir = child
        .as_ref()
        .map(|s| std::path::Path::new(s).parent().unwrap())
        .unwrap_or_else(|| scratch.as_ref().unwrap().path());
    let mut db = DurableBPlusTree::<u64, u64, Interrupted>::open(dir, 1).unwrap();
    if child.is_some() && !db.is_empty() {
        db.publish(1, transfer()).unwrap();
        panic!("unexpected publication");
    }
    let err = db.load_sorted(0, (0..32768).map(|k| (k, k))).unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::StorageFull);
    let mut clean = Tree::open(dir, 1).unwrap();
    assert!(clean.is_empty());
    clean.load_sorted(0, [(1, 1)]).unwrap();
    assert_eq!(clean.range(&0, &100).unwrap(), [(1, 1)]);
}

#[test]
fn killed_import_recovers_then_retries() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    kill_during_write(dir.path(), true)?;
    assert!(dir.path().join("pages.0").metadata()?.len() > 0);
    let mut clean = Tree::open(dir.path(), 1)?;
    assert_eq!(clean.generation(), 0);
    clean.load_sorted(0, [(7, 8)])?;
    assert_eq!(Tree::open(dir.path(), 1)?.range(&0, &100)?, [(7, 8)]);
    Ok(())
}

fn transfer() -> [MapChange<u64, u64>; 2] {
    [
        MapChange::Associate { key: 1, value: 90 },
        MapChange::Associate { key: 2, value: 10 },
    ]
}

#[test]
fn killed_transfer_never_debits_only_one_location() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    Tree::open(dir.path(), 1)?.load_sorted(0, [(1, 100), (2, 0)])?;
    let pages = dir.path().join("pages.0");
    let before = pages.metadata()?.len();
    kill_during_write(dir.path(), false)?;
    assert!(pages.metadata()?.len() > before);
    let mut reopened = Tree::open(dir.path(), 1)?;
    assert_eq!(reopened.generation(), 1);
    assert_eq!(reopened.range(&1, &2)?, [(1, 100), (2, 0)]);
    reopened.publish(1, transfer())?;
    assert_eq!(
        Tree::open(dir.path(), 1)?.range(&1, &2)?,
        [(1, 90), (2, 10)]
    );
    Ok(())
}

fn kill_during_write(dir: &std::path::Path, bulk: bool) -> io::Result<()> {
    use std::{
        process::Command,
        time::{Duration, Instant},
    };
    let marker = dir.join("ready");
    let mut command = Command::new(std::env::current_exe()?);
    if bulk {
        command.env("PC_TEST_BULK", "1");
    }
    let mut child = command
        .args(["--exact", "interrupted_import"])
        .env("PC_TEST_MARKER", &marker)
        .spawn()?;
    let start = Instant::now();
    while !marker.exists() {
        if child.try_wait()?.is_some() {
            panic!("writer exited before interruption point");
        }
        if start.elapsed() > Duration::from_secs(15) {
            let _ = child.kill();
            let _ = child.wait();
            panic!("writer did not reach interruption point");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    child.kill()?;
    assert!(!child.wait()?.success());
    Ok(())
}

#[test]
fn byte_budget_preserves_ranges_and_reopened_updates() -> io::Result<()> {
    type Bytes = DurableBPlusTree<u64, Vec<u8>, Postcard>;
    for budget in [1usize, 256, 4096, usize::MAX] {
        let dir = tempfile::tempdir()?;
        let mut db = Bytes::open(dir.path(), 1)?;
        let mut rows: Vec<_> = (0..513u64)
            .map(|k| (k, vec![k as u8; ((k * 47) % 1300) as usize]))
            .collect();
        let target = budget.try_into().unwrap();
        assert!(
            db.load_sorted_with_leaf_budget(0, rows.iter().cloned().chain([(0, vec![])]), target)
                .is_err()
        );
        assert_eq!(db.generation(), 0);
        db.load_sorted_with_leaf_budget(0, rows.iter().cloned(), target)?;
        drop(db);
        let mut tree = Bytes::open(dir.path(), 1)?;
        assert_eq!(tree.range(&0, &u64::MAX)?, rows);
        let mut old = tree.read_session(persist_collections::CachePolicy::Disabled)?;
        for (k, v) in &rows {
            assert_eq!(old.get(k)?.as_ref(), Some(v));
        }
        let mut batch = tree.begin_write();
        batch.put(256, vec![1, 2]);
        batch.remove(257);
        batch.commit()?;
        assert_eq!(old.range(&250, &260)?, rows[250..=260]);
        rows[256].1 = vec![1, 2];
        rows.remove(257);
        drop(old);
        assert_eq!(Bytes::open(dir.path(), 1)?.range(&0, &u64::MAX)?, rows);
    }
    Ok(())
}

#[test]
fn bounded_scan_matches_prefix_across_splits() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    db.load_sorted(0, (0..4097).map(|k| (2 * k, k)))?;
    let stale = Tree::open(dir.path(), 1)?;
    let mut pinned = db.read_session(persist_collections::CachePolicy::Disabled)?;
    db.publish(
        db.generation(),
        [
            MapChange::Remove { key: 30 },
            MapChange::Associate { key: 31, value: 7 },
        ],
    )?;
    let mut current = db.read_session(persist_collections::CachePolicy::Disabled)?;
    assert_eq!(pinned.range_limit(&30, &31, 1)?, [(30, 15)]);
    assert_eq!(current.range_limit(&30, &31, 1)?, [(31, 7)]);
    for (a, b) in [
        (0, 8192),
        (31, 31),
        (3, 1),
        (19, 6000),
        (8193, 9000),
        (15, 65),
    ] {
        let all = db.range(&a, &b)?;
        let prior = pinned.range(&a, &b)?;
        for n in [0, 1, 15, 16, 17, 256, usize::MAX] {
            assert_eq!(
                current.range_rev_limit(&a, &b, n)?,
                all.iter().rev().take(n).copied().collect::<Vec<_>>()
            );
            assert_eq!(
                pinned.range_rev_limit(&a, &b, n)?,
                prior.iter().rev().take(n).copied().collect::<Vec<_>>()
            );
            assert_eq!(db.range_limit(&a, &b, n)?, all[..n.min(all.len())]);
            assert_eq!(current.range_limit(&a, &b, n)?, all[..n.min(all.len())]);
            assert_eq!(pinned.range_limit(&a, &b, n)?, prior[..n.min(prior.len())]);
        }
    }
    assert_eq!(
        stale.range_limit(&0, &10, 0).unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
    Ok(())
}

#[test]
fn covering_range_keeps_ties_and_the_pinned_version() -> io::Result<()> {
    use persist_collections::{CachePolicy, build_covering_index};
    let rows = (0..1025u64).rev().map(|i| (i % 3, i, i * 2));
    let index = build_covering_index(rows, |(group, id, amount)| Ok(((group, id), amount)))?;
    assert_eq!(
        build_covering_index([1, 1], |id| Ok((id, id)))
            .unwrap_err()
            .kind(),
        io::ErrorKind::InvalidInput
    );
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<(u64, u64), u64, Postcard>::open(dir.path(), 1)?;
    db.load_sorted(0, index)?;
    let mut view = db.read_session(CachePolicy::Disabled)?;
    db.publish(db.generation(), [MapChange::Remove { key: (1, 1) }])?;
    let (lo, hi) = ((1, 0), (1, u64::MAX));
    let expected = (1..1025u64).step_by(3).map(|i| i * 2).collect::<Vec<_>>();
    let n = expected.len() as u64;
    let collect = |out: &mut Vec<u64>, _: &(u64, u64), value| {
        out.push(value);
        Ok(())
    };
    assert_eq!(
        view.try_fold_covered_range(&lo, &hi, n, Vec::new(), collect)?,
        expected
    );
    for bad in [n - 1, n + 1] {
        assert_eq!(
            view.try_fold_covered_range(&lo, &hi, bad, Vec::new(), collect)
                .unwrap_err()
                .kind(),
            io::ErrorKind::InvalidData
        );
    }
    assert_eq!(
        view.try_fold_covered_range(&hi, &lo, 0, 7, |_, _, _| unreachable!())?,
        7
    );
    assert_eq!(
        view.try_fold_covered_range(&lo, &hi, n, (), |(), _, _| Err(io::Error::other("stop")))
            .unwrap_err()
            .kind(),
        io::ErrorKind::Other
    );
    let mut next = db.read_session(CachePolicy::Disabled)?;
    assert_eq!(
        next.try_fold_covered_range(&lo, &hi, n - 1, Vec::new(), collect)?,
        expected[1..]
    );
    Ok(())
}

#[test]
fn indexed_lookup_checks_identity_in_one_generation() -> io::Result<()> {
    use persist_collections::CachePolicy;
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    db.load_sorted(0, [(1, 11), (2, 12), (3, 11), (4, 0), (11, 1)])?;
    let mut view = db.read_session(CachePolicy::Disabled)?;
    db.publish(db.generation(), [MapChange::Remove { key: 11 }])?;
    let decode = |id| (id >= 10).then_some(id);
    let verify = |index: &u64, _: &u64, row: &u64| index == row;
    assert_eq!(view.get_indexed(&1, decode, verify)?, Some((11, 1)));
    assert_eq!(view.get_indexed(&5, |_| unreachable!(), verify)?, None);
    for key in [2, 3, 4] {
        assert_eq!(
            view.get_indexed(&key, decode, verify).unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
    }
    let mut next = db.read_session(CachePolicy::Disabled)?;
    assert_eq!(
        next.get_indexed(&1, decode, verify).unwrap_err().kind(),
        io::ErrorKind::InvalidData
    );
    Ok(())
}

#[test]
fn pinned_groups_match_the_same_memory_version() -> io::Result<()> {
    use persist_collections::{
        Associate, Auto, CachePolicy, PersistentBPlusTree, apply,
        logical::typed::{scan, try_scan},
    };
    let dir = tempfile::tempdir()?;
    let rows = (0..4097u64).map(|k| (k, k % 7));
    Tree::open(dir.path(), 1)?.load_sorted(0, rows.clone())?;
    let mut db = Tree::open(dir.path(), 1)?;
    let pin = db.read_session(CachePolicy::Disabled)?;
    db.publish(1, [MapChange::Remove { key: 10 }])?;
    let mut mem = PersistentBPlusTree::default();
    for (key, value) in rows {
        apply(&mut mem, Associate { key, value })?;
    }
    let q = scan(&mem)
        .restrict(|(k, _)| (10..=4000).contains(k) && k % 2 == 0)
        .map(|(k, v)| (k, *v))
        .group_by(|x| x.1)
        .fold_groups(0u64, |sum, (k, _)| sum + k);
    let expected = Auto.optimize(&q).execute_ordered();
    assert_eq!(expected.as_slice(), q.execute());
    let got = try_scan(&pin, 10, 4000)
        .restrict(|(k, _)| k % 2 == 0)
        .map(|x| x)
        .group_by(|x| x.1)
        .fold_groups(0u64, |sum, (k, _)| sum + k)
        .try_execute_ordered()?;
    assert_eq!(got, expected);
    assert_eq!(got.get(&7), None);
    assert_eq!(
        got.plan()
            .restrict(|(k, _)| **k == 3)
            .execute_ordered()
            .get(&&3),
        got.get(&3).as_ref()
    );
    assert_eq!(
        try_scan(&pin, 10, 10).try_execute_ordered()?.get(&10),
        Some(&3)
    );
    let latest = db.read_session(CachePolicy::Disabled)?;
    assert!(try_scan(&latest, 10, 10).try_execute()?.is_empty());
    Ok(())
}

#[test]
fn fallible_merge_and_reductions() -> io::Result<()> {
    use persist_collections::{CachePolicy, logical::typed::try_scan};
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    db.load_sorted(0, (0..10).map(|k| (k, k % 3)))?;
    let a = db.read_session(CachePolicy::Disabled)?;
    let b = db.read_session(CachePolicy::Disabled)?;
    let q = try_scan(&a, 0, 6).merge_join(try_scan(&b, 4, 9));
    assert!(q.properties().ascending && q.properties().unique);
    assert_eq!(
        q.try_execute_ordered()?.into_vec(),
        [(4, (1, 1)), (5, (2, 2)), (6, (0, 0))]
    );
    assert_eq!(try_scan(&a, 0, 6).try_count()?, 7);
    assert_eq!(try_scan(&b, 4, 9).try_fold(0, |a, (k, _)| a + k)?, 39);
    Ok(())
}

#[test]
fn self_join_pins_both_sides_across_publication() -> io::Result<()> {
    use persist_collections::{CachePolicy, logical::typed::try_scan};
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    db.load_sorted(0, (0..4097).map(|k| (k, k % 7)))?;
    let mut pin = db.read_session(CachePolicy::Disabled)?;
    assert!(pin.cursor(20, 10).next().is_none());
    let expected = pin.range(&199, &3500)?;
    for width in [0, 1, 31, 512, 8192, usize::MAX] {
        let got = pin
            .cursor_with_window(199, 3500, width)
            .collect::<io::Result<Vec<_>>>()?;
        assert_eq!(got, expected);
    }
    let left = try_scan(&pin, 100, 4096).restrict(|(k, _)| k % 2 == 0);
    db.publish(1, [MapChange::Remove { key: 200 }])?;
    let got = left.merge_join(try_scan(&pin, 199, 3500)).try_execute()?;
    assert_eq!(
        got,
        expected
            .into_iter()
            .filter(|(k, _)| k % 2 == 0)
            .map(|(k, v)| (k, (v, v)))
            .collect::<Vec<_>>()
    );
    assert!(db.get(&200)?.is_none());
    Ok(())
}

/// Compare equivalent full-consumption reads. Alternate the order to spread
/// page-cache warming. No timing threshold belongs in a correctness test.
#[test]
#[ignore = "release scan timings on a temporary tree"]
fn compare_pinned_scans() -> io::Result<()> {
    use persist_collections::{
        CachePolicy,
        logical::typed::{try_scan, try_scan_with_window},
    };
    use std::{hint::black_box, time::Instant};
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    const N: u64 = 131_072;
    db.load_sorted(0, (0..N).map(|k| (k, k % 97)))?;
    let mut pin = db.read_session(CachePolicy::Disabled)?;
    for (lo, hi) in [(1234, 1265), (0, N - 1)] {
        let expected: u64 = (lo..=hi).map(|k| k + k % 97).sum();
        let mut samples: [Vec<u128>; 7] = std::array::from_fn(|_| Vec::new());
        for round in 0..35 {
            for offset in 0..samples.len() {
                let mode = (round + offset) % samples.len();
                let start = Instant::now();
                let result = match mode {
                    0 => {
                        let mut total = 0;
                        pin.try_visit_range(&lo, &hi, |k, v| {
                            total += k + v;
                            Ok(())
                        })?;
                        total
                    }
                    1 => try_scan_with_window(&pin, lo, hi, 0)
                        .try_fold(0, |sum, (k, v)| sum + k + v)?,
                    3 => try_scan_with_window(&pin, lo, hi, 0)
                        .merge_join(try_scan_with_window(&pin, lo, hi, 0))
                        .try_fold(0, |sum, (k, (a, b))| sum + k + a + b)?,
                    2 => try_scan(&pin, lo, hi).try_fold(0, |sum, (k, v)| sum + k + v)?,
                    5 => pin.cursor(lo, hi).try_fold(0, |sum, row| {
                        let (k, v) = row?;
                        Ok::<_, io::Error>(sum + k + v)
                    })?,
                    6 => {
                        let mut previous = None;
                        pin.cursor(lo, hi).try_fold(0, |sum, row| {
                            let (k, v) = row?;
                            if previous.is_some_and(|p| p >= k) {
                                return Err(io::Error::other("key order"));
                            }
                            previous = Some(k);
                            Ok(sum + k + v)
                        })?
                    }
                    _ => try_scan(&pin, lo, hi)
                        .merge_join(try_scan(&pin, lo, hi))
                        .try_fold(0, |sum, (k, (a, b))| sum + k + a + b)?,
                };
                black_box(result);
                let ns = start.elapsed().as_nanos();
                assert_eq!(
                    result,
                    if matches!(mode, 3 | 4) {
                        2 * expected - (lo..=hi).sum::<u64>()
                    } else {
                        expected
                    }
                );
                if round >= 7 {
                    samples[mode].push(ns);
                }
            }
        }
        eprintln!(
            "rows={} visitor/plan0/plan/self0/self/pull/recheck median,p95 ns {:?}",
            hi - lo + 1,
            samples.map(|mut v| {
                v.sort_unstable();
                ((v[13] + v[14]) / 2, v[26])
            })
        );
    }
    Ok(())
}

#[test]
fn scan_estimates_only_change_the_window() -> io::Result<()> {
    use persist_collections::{Auto, CachePolicy, LeafDensity, logical::typed::ScanEstimate};
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    db.load_sorted(0, (0..4097).map(|k| (k, k % 7)))?;
    let mut pin = db.read_session(CachePolicy::Disabled)?;
    let expected = pin.range(&17, &4080)?;
    let density = LeafDensity::new(512.try_into().unwrap(), 32.try_into().unwrap());
    for (rows, budget, want) in [
        (0, 4096, 0),
        (31, 4096, 0),
        (32, 4096, 1024),
        (usize::MAX, 4100, 4096),
        (usize::MAX, 511, 0),
    ] {
        let estimate = ScanEstimate {
            rows,
            break_even_rows: 32,
            budget,
            density: &density,
        };
        assert_eq!(Auto.scan_window(pin.generation(), estimate), want);
        let scan = || Auto.try_scan(&pin, 17, 4080, estimate);
        assert_eq!(scan().try_execute_ordered()?.as_slice(), expected);
        assert_eq!(scan().merge_join(scan()).try_count()?, expected.len());
        assert_eq!(Auto.try_scan(&pin, 5, 3, estimate).try_count()?, 0);
    }
    Ok(())
}
