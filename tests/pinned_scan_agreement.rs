//! Every pinned scan path must return the rows of an ordered-map model for the
//! same generation, whatever the read-ahead window: the range call, the pushed
//! visitor behind unary plans, the pull cursor and both sides of a merge join.
#![cfg(feature = "postcard")]
use persist_collections::{
    Auto, CachePolicy, DurableBPlusTree, LeafDensity, MapChange, Postcard, ReadSession,
    logical::typed::{ScanEstimate, try_scan_with_window},
};
use std::{collections::BTreeMap, io};

type Tree = DurableBPlusTree<u64, u64, Postcard>;
type Pin = ReadSession<u64, u64, Postcard>;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

const WINDOWS: [usize; 8] = [0, 1, 7, 100, 513, 4096, 16 * 1024, 1 << 20];

fn agree(pin: &mut Pin, model: &BTreeMap<u64, u64>, lo: u64, hi: u64) -> io::Result<usize> {
    let expected: Vec<(u64, u64)> = if lo <= hi {
        model.range(lo..=hi).map(|(k, v)| (*k, *v)).collect()
    } else {
        Vec::new()
    };
    assert_eq!(pin.range(&lo, &hi)?, expected, "range {lo}..={hi}");
    let evens = expected.iter().filter(|(k, _)| k % 2 == 0).count();
    let joined: Vec<_> = expected.iter().map(|(k, v)| (*k, (*v, *v))).collect();
    for w in WINDOWS {
        let tag = format!("{lo}..={hi} window {w}");
        // Unary plans push rows through the visitor.
        assert_eq!(
            try_scan_with_window(pin, lo, hi, w).try_execute()?,
            expected,
            "visit {tag}"
        );
        assert_eq!(
            try_scan_with_window(pin, lo, hi, w)
                .restrict(|(k, _)| k % 2 == 0)
                .try_count()?,
            evens,
            "visit+restrict {tag}"
        );
        // The pull cursor serves both sides of a merge.
        assert_eq!(
            pin.cursor_with_window(lo, hi, w)
                .collect::<io::Result<Vec<_>>>()?,
            expected,
            "cursor {tag}"
        );
        assert_eq!(
            try_scan_with_window(pin, lo, hi, w)
                .merge_join(try_scan_with_window(pin, lo, hi, w))
                .try_execute()?,
            joined,
            "merge {tag}"
        );
    }
    Ok(expected.len())
}

fn ranges(rng: &mut Rng, model: &BTreeMap<u64, u64>, span: u64) -> Vec<(u64, u64)> {
    let mut out = vec![
        (0, u64::MAX),
        (0, 0),
        (u64::MAX, u64::MAX),
        (5, 3),
        (span, span * 2),
    ];
    if let (Some((&min, _)), Some((&max, _))) = (model.first_key_value(), model.last_key_value()) {
        out.extend([
            (min, min),
            (max, max),
            (min, max),
            (max, min),
            (max + 1, u64::MAX),
        ]);
        out.push((min.saturating_sub(1), min));
    }
    for _ in 0..40 {
        let a = rng.below(span + 10);
        let len = match rng.below(4) {
            0 => 0,
            1 => rng.below(8),
            2 => rng.below(300),
            _ => rng.below(span + 10),
        };
        out.push((a, a.saturating_add(len)));
    }
    out
}

#[test]
fn every_pinned_path_matches_the_model_across_generations() -> io::Result<()> {
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    for (seed_rows, span) in [(0u64, 50u64), (1, 50), (40, 200), (5000, 20_000)] {
        let dir = tempfile::tempdir()?;
        let mut db = Tree::open(dir.path(), 1)?;
        let mut model = BTreeMap::new();
        // Sparse keys leave gaps for later inserts between existing rows.
        let load: Vec<(u64, u64)> = (0..seed_rows).map(|i| (i * 3 + 1, i % 11)).collect();
        model.extend(load.iter().copied());
        let mut generation = db.load_sorted(0, load)?;
        let mut pins: Vec<(Pin, BTreeMap<u64, u64>)> = Vec::new();
        let mut checked = 0;
        for round in 0..6 {
            let mut pin = db.read_session(CachePolicy::Disabled)?;
            assert_eq!(pin.generation(), generation);
            for (lo, hi) in ranges(&mut rng, &model, span) {
                checked += agree(&mut pin, &model, lo, hi)?;
            }
            pins.push((pin, model.clone()));
            // Scatter updates so later generations interleave old and new leaves.
            let mut changes = Vec::new();
            for _ in 0..(20 + round * 30) {
                let key = rng.below(span);
                if rng.below(3) == 0 {
                    if model.remove(&key).is_some() {
                        changes.push(MapChange::Remove { key });
                    }
                } else {
                    let value = rng.below(1000);
                    model.insert(key, value);
                    changes.push(MapChange::Associate { key, value });
                }
            }
            if !changes.is_empty() {
                generation = db.publish(generation, changes)?;
            }
        }
        // Old pins still answer from their own generation after later publications.
        for (pin, old) in &mut pins {
            for (lo, hi) in ranges(&mut rng, old, span) {
                checked += agree(pin, old, lo, hi)?;
            }
        }
        assert!(seed_rows == 0 || checked > 0);
    }
    Ok(())
}

#[test]
fn estimates_never_change_rows() -> io::Result<()> {
    let mut rng = Rng(7);
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    let model: BTreeMap<u64, u64> = (0..3000).map(|k| (k * 2, k % 13)).collect();
    db.load_sorted(0, model.iter().map(|(k, v)| (*k, *v)))?;
    let pin = db.read_session(CachePolicy::Disabled)?;
    for _ in 0..200 {
        let unit = 1 + rng.below(5000) as usize;
        let prior = 1 + rng.below(400) as usize;
        let density = LeafDensity::new(unit.try_into().unwrap(), prior.try_into().unwrap());
        let estimate = ScanEstimate {
            rows: match rng.below(4) {
                0 => 0,
                1 => usize::MAX,
                _ => rng.below(10_000) as usize,
            },
            break_even_rows: rng.below(200) as usize,
            budget: match rng.below(4) {
                0 => 0,
                1 => usize::MAX / 2,
                _ => rng.below(1 << 20) as usize,
            },
            density: &density,
        };
        let window = Auto.scan_window(pin.generation(), estimate);
        assert!(window <= estimate.budget);
        assert_eq!(window % unit, 0);
        let lo = rng.below(6100);
        let hi = lo + rng.below(700);
        let expected: Vec<_> = model.range(lo..=hi).map(|(k, v)| (*k, *v)).collect();
        assert_eq!(
            Auto.try_scan(&pin, lo, hi, estimate).try_execute()?,
            expected
        );
    }
    Ok(())
}

#[cfg(all(feature = "mmap", target_os = "linux"))]
#[test]
fn mapped_pins_match_the_model() -> io::Result<()> {
    use persist_collections::AccessPattern;
    let mut rng = Rng(99);
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    let mut model: BTreeMap<u64, u64> = (0..4000).map(|k| (k * 3, k % 17)).collect();
    let mut generation = db.load_sorted(0, model.iter().map(|(k, v)| (*k, *v)))?;
    for _ in 0..3 {
        let mut changes = Vec::new();
        for _ in 0..80 {
            let (key, value) = (rng.below(12_000), rng.below(1000));
            model.insert(key, value);
            changes.push(MapChange::Associate { key, value });
        }
        generation = db.publish(generation, changes)?;
    }
    let mut pin = db.read_session(CachePolicy::Disabled)?;
    // SAFETY: the temporary directory has no other writer while the pin lives.
    unsafe { pin.map_committed(AccessPattern::Random)? };
    for (lo, hi) in ranges(&mut rng, &model, 12_000) {
        agree(&mut pin, &model, lo, hi)?;
    }
    Ok(())
}

#[test]
#[ignore = "release timing sweep over read-ahead windows"]
fn sweep_windows() -> io::Result<()> {
    use std::time::Instant;
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    db.load_sorted(0, (0..131_072u64).map(|k| (k, k % 97)))?;
    let pin = db.read_session(CachePolicy::Disabled)?;
    let windows = [
        0usize,
        1 << 10,
        1 << 12,
        1 << 14,
        1 << 16,
        1 << 18,
        1 << 20,
        1 << 22,
    ];
    for (lo, hi) in [
        (1234u64, 1265u64),
        (1000, 1255),
        (1000, 3047),
        (0, 16_383),
        (0, 131_071),
    ] {
        let mut samples = vec![Vec::new(); windows.len()];
        for round in 0..47 {
            for (i, w) in windows.iter().enumerate() {
                let start = Instant::now();
                let sum =
                    try_scan_with_window(&pin, lo, hi, *w).try_fold(0, |s, (k, v)| s + k + v)?;
                let t = start.elapsed().as_nanos();
                std::hint::black_box(sum);
                if round >= 7 {
                    samples[i].push(t);
                }
            }
        }
        let med: Vec<_> = samples
            .iter_mut()
            .map(|v| {
                v.sort();
                v[v.len() / 2]
            })
            .collect();
        println!("rows={} median ns by window {:?}", hi - lo + 1, med);
    }
    Ok(())
}

#[test]
fn pinned_feedback_matches_on_both_paths() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    let rows: Vec<_> = (0..8192).map(|i| (i, i % 13)).collect();
    db.load_sorted(0, rows.iter().copied())?;
    let pin = db.read_session(CachePolicy::Disabled)?;
    let version = pin.generation();
    let fresh = || LeafDensity::new(512.try_into().unwrap(), 1.try_into().unwrap());
    let (mut visit, mut pull) = (fresh(), fresh());
    assert_eq!(
        Auto.scan_window(version, ScanEstimate::new(2, 4096, &visit)),
        1024
    );
    assert_eq!(
        Auto.try_scan_learning(&pin, 0, 8191, 0, 0, &mut visit)
            .try_execute()?,
        rows
    );
    let learned = visit.predict(version);
    assert!(learned.get() > 1);
    assert_eq!(visit.predict(version + 1).get(), 1);
    assert_eq!(
        Auto.scan_window(version, ScanEstimate::new(learned.get(), 4096, &visit)),
        1024
    );
    assert_eq!(
        Auto.try_scan_learning(&pin, 0, 8191, usize::MAX, 4096, &mut pull)
            .merge_join(try_scan_with_window(&pin, 0, 8191, 0))
            .try_execute()?,
        rows.iter().map(|&(k, v)| (k, (v, v))).collect::<Vec<_>>()
    );
    assert_eq!(pull.predict(version), learned);
    assert_eq!(
        Auto.try_scan_learning(&pin, 2, 2, 1, 4096, &mut visit)
            .try_count()?,
        1
    );
    assert_eq!(visit.predict(version), learned);
    Ok(())
}

#[test]
fn batch_ranges_match_each_pinned_slice() -> io::Result<()> {
    use persist_collections::RangeBatch;
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    let rows = (0..1024)
        .map(|k| (k * 2, k))
        .chain([(u64::MAX, 42)])
        .collect::<Vec<_>>();
    db.load_sorted(0, rows.iter().copied())?;
    let mut pin = db.read_session(CachePolicy::Disabled)?;
    db.publish(db.generation(), [MapChange::Associate { key: 1, value: 7 }])?;
    let mut rng = Rng(19);
    for n in 0..32 {
        let mut ranges = vec![
            (50, 90),
            (5, 50),
            (50, 90),
            (17, 18),
            (1, 1),
            (8, 7),
            (u64::MAX, u64::MAX),
        ];
        ranges.extend((0..n).map(|_| (rng.below(2100), rng.below(2100))));
        let expected = ranges
            .iter()
            .map(|&(lo, hi)| {
                rows.iter()
                    .copied()
                    .filter(|&(k, _)| lo <= k && k <= hi)
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        for strategy in [RangeBatch::Given, RangeBatch::Ascending, RangeBatch::Auto] {
            for gap in [0, 1, u64::MAX] {
                let mut actual = vec![Vec::new(); ranges.len()];
                pin.try_visit_ranges_by(
                    &ranges,
                    strategy,
                    |a, b| b.saturating_sub(*a) <= gap,
                    |i, k, v| {
                        actual[i].push((*k, *v));
                        Ok(())
                    },
                )?;
                assert_eq!(actual, expected);
            }
        }
    }
    pin.try_visit_ranges(&[], RangeBatch::Auto, |_, _, _| unreachable!())?;
    let mut calls = 0;
    let error = pin
        .try_visit_ranges(&[(0, 10), (0, 10)], RangeBatch::Auto, |_, _, _| {
            calls += 1;
            Err(io::Error::other("stop"))
        })
        .unwrap_err();
    assert_eq!(error.to_string(), "stop");
    assert_eq!(calls, 1);
    Ok(())
}

#[test]
fn batch_cache_respects_policy_errors_and_pinned_versions() -> io::Result<()> {
    use persist_collections::{RangeBatch, ScanBuffers};
    let dir = tempfile::tempdir()?;
    let mut tree = Tree::open(dir.path(), 1)?;
    tree.load_sorted(0, (0..8192).map(|k| (k, k)))?;
    let branches = CachePolicy::Branches {
        pages: 128,
        bytes: 64 * 1024,
    };
    let ranges = [(4, 12), (0, 3), (6, 8), (6, 8), (20, 19), (8191, 8191)];
    let mut buffers = ScanBuffers::dual(4096, 0)?;
    let mut streaming = ScanBuffers::streaming(16384, 0)?;
    let mut old = tree.read_session(branches)?;
    tree.publish(
        tree.generation(),
        [MapChange::Associate { key: 6, value: 100 }],
    )?;
    for policy in [
        branches,
        CachePolicy::Disabled,
        CachePolicy::All {
            pages: 128,
            bytes: 65536,
        },
    ] {
        let mut pin = tree.read_session(policy)?;
        let initial = pin.stats();
        for strategy in [RangeBatch::Given, RangeBatch::Ascending, RangeBatch::Auto] {
            let mut expected = Vec::new();
            pin.try_visit_ranges(&ranges, strategy, |i, k, v| {
                expected.push((i, *k, *v));
                Ok(())
            })?;
            let mut seen = Vec::new();
            pin.try_visit_ranges_cached(&ranges, strategy, &mut buffers, |i, k, v| {
                seen.push((i, *k, *v));
                Ok(())
            })?;
            assert_eq!(seen, expected);
            let bridge = |hi: &u64, lo: &u64| hi.checked_add(1) == Some(*lo);
            expected.clear();
            pin.try_visit_ranges_by(&ranges, strategy, bridge, |i, k, v| {
                expected.push((i, *k, *v));
                Ok(())
            })?;
            seen.clear();
            let err = pin
                .try_visit_ranges_cached_by(&ranges, strategy, &mut streaming, bridge, |i, k, v| {
                    if seen.len() == 5 {
                        return Err(io::Error::other("stop"));
                    }
                    seen.push((i, *k, *v));
                    Ok(())
                })
                .unwrap_err();
            assert_eq!(err.to_string(), "stop");
            assert_eq!(seen, expected[..5]);
            seen.clear();
            pin.try_visit_ranges_cached_by(
                &ranges,
                strategy,
                &mut streaming,
                bridge,
                |i, k, v| {
                    seen.push((i, *k, *v));
                    Ok(())
                },
            )?;
            assert_eq!(seen, expected);
            assert!(seen.contains(&(2, 6, 100)));
            old.try_visit_ranges_cached(&ranges, strategy, &mut buffers, |_, k, v| {
                assert_eq!(k, v);
                Ok(())
            })?;
        }
        assert_eq!(pin.stats().hits, initial.hits);
        assert_eq!(pin.stats().misses, initial.misses);
        if matches!(policy, CachePolicy::Branches { .. }) {
            assert!(pin.stats().pages > initial.pages);
        } else {
            assert_eq!(pin.stats().pages, initial.pages);
        }
    }
    Ok(())
}
