//! What the adaptive range dispatcher chooses when the concentration of
//! access changes, when only part of the ranges are hot and when its first
//! estimates are pessimistic, by counters rather than by time; and the
//! capacity forecast against an independent solver.
//! Generated keys and values only.
#![cfg(feature = "postcard")]
use persist_collections::{
    CachePolicy, DurableBPlusTree, Postcard, ReadSession, ScanBuffers,
    cache_capacity::{
        AdaptiveRanges, BranchForecast, Evaluation, MeasuredCost, MemoryBudget, RangeCosts,
        RangeStrategy, Retention, Sizing,
    },
};
use std::{
    io,
    num::{NonZeroU32, NonZeroU64, NonZeroUsize},
};

type Tree = DurableBPlusTree<u64, Vec<u8>, Postcard>;
type Pin = ReadSession<u64, Vec<u8>, Postcard>;
type Auto = AdaptiveRanges<u64, Vec<u8>, Postcard>;
const KEYS: u64 = 1 << 16;
const ROWS: u64 = 16;
const BUDGET: usize = 64 << 20;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}
fn sizing() -> Sizing<u64, Vec<u8>> {
    Sizing {
        key: |_| Some(0),
        value: |v| Some(v.capacity()),
    }
}
fn nz(n: usize) -> NonZeroUsize {
    NonZeroUsize::new(n).unwrap()
}
/// Fixed proportions, so that no choice below depends on a clock.
fn costs() -> RangeCosts {
    RangeCosts {
        descent_ns: 1500,
        decode_ns: 3000,
        branch_probe_ns: 100,
        full_probe_ns: 300,
        branch_fill_ns: 1500,
        full_fill_ns: 3000,
        branch_bytes: 2400,
        full_bytes: 12_000,
    }
}
fn store() -> io::Result<(tempfile::TempDir, Tree)> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    db.load_sorted(0, (0..KEYS).map(|k| (k, vec![k as u8; 64])))?;
    Ok((dir, db))
}
/// Starts of ranges that share no row, so that a repeat is an exact repeat.
fn scattered(rng: &mut Rng, n: usize) -> Vec<u64> {
    let mut seen = std::collections::BTreeSet::new();
    while seen.len() < n {
        seen.insert(rng.next() % (KEYS / (2 * ROWS)));
    }
    let mut order: Vec<u64> = seen.into_iter().map(|slot| slot * 2 * ROWS).collect();
    for i in (1..order.len()).rev() {
        order.swap(i, (rng.next() % (i as u64 + 1)) as usize);
    }
    order
}
fn seeded(db: &Tree, horizon: usize) -> io::Result<Auto> {
    Ok(AdaptiveRanges::new(
        db.read_session(CachePolicy::Disabled)?,
        MemoryBudget(BUDGET),
        sizing(),
        nz(horizon),
    ))
}
fn improved(db: &Tree, horizon: usize) -> io::Result<Auto> {
    Ok(seeded(db, horizon)?
        .with_retention(Retention::Keep)
        .with_evaluation(Evaluation::Window))
}

struct Tally {
    chosen: [usize; 3],
    switches: usize,
    hits: u64,
    misses: u64,
}
impl Tally {
    fn leaves(&self) -> usize {
        self.chosen[2]
    }
    fn hit_rate(&self) -> f64 {
        self.hits as f64 / (self.hits + self.misses).max(1) as f64
    }
}
fn probes(pin: &Pin) -> (u64, u64) {
    let (point, scan) = (pin.stats(), pin.scan_cache_stats());
    (point.hits + scan.hits, point.misses + scan.misses)
}
fn run(
    auto: &mut Auto,
    scratch: &mut ScanBuffers,
    starts: &[u64],
    c: RangeCosts,
) -> io::Result<Tally> {
    let before = probes(auto.session());
    let mut tally = Tally {
        chosen: [0; 3],
        switches: 0,
        hits: 0,
        misses: 0,
    };
    let mut last = None;
    for lo in starts {
        let mut next = *lo;
        let decision = auto.try_visit(
            lo,
            &(lo + ROWS - 1),
            scratch,
            c,
            |a, b| b - a + 1,
            |k, v| {
                assert_eq!((*k, v.len()), (next, 64));
                next += 1;
                Ok(())
            },
        )?;
        assert_eq!(next, lo + ROWS);
        assert!(auto.session().cache_usage().resident.unwrap().0 <= BUDGET);
        tally.chosen[match decision.strategy {
            RangeStrategy::Buffered => 0,
            RangeStrategy::Branches => 1,
            RangeStrategy::Leaves => 2,
        }] += 1;
        tally.switches += usize::from(last.is_some_and(|s| s != decision.strategy));
        last = Some(decision.strategy);
    }
    let after = probes(auto.session());
    tally.hits = after.0 - before.0;
    tally.misses = after.1 - before.1;
    Ok(tally)
}

/// A cycle of ranges longer than the ratio of decoding to probing: counting
/// savings once per recurrence never pays for the probes of every query,
/// counting both over the same queries does.
#[test]
fn a_long_cycle_is_worth_its_probes_once_both_span_the_window() -> io::Result<()> {
    let (_dir, db) = store()?;
    let mut scratch = ScanBuffers::dual(16 * 1024, 0)?;
    let hot = scattered(&mut Rng(5), 64);
    for period in [4usize, 16, 64] {
        let cycle: Vec<u64> = (0..1024).map(|i| hot[i % period]).collect();
        let mut before = seeded(&db, 512)?;
        let mut after = improved(&db, 512)?;
        run(&mut before, &mut scratch, &cycle, costs())?;
        run(&mut after, &mut scratch, &cycle, costs())?;
        let (old, new) = (
            run(&mut before, &mut scratch, &cycle, costs())?,
            run(&mut after, &mut scratch, &cycle, costs())?,
        );
        // decode_ns / full_probe_ns is 10 in costs().
        assert_eq!(
            old.leaves(),
            if period < 10 { 1024 } else { 0 },
            "period {period}"
        );
        assert_eq!(new.leaves(), 1024, "period {period}");
        assert_eq!(new.misses, 0, "period {period}");
    }
    Ok(())
}

/// Seven of eight ranges come from a hot set, the eighth is new. With
/// the pool kept across a change of path the hot leaves stay resident.
#[test]
fn partly_hot_ranges_keep_their_leaves_across_changes_of_path() -> io::Result<()> {
    let (_dir, db) = store()?;
    let mut scratch = ScanBuffers::dual(16 * 1024, 0)?;
    let mut rng = Rng(77);
    let starts = scattered(&mut rng, 64 + 512);
    let (hot, fresh) = starts.split_at(64);
    let mixed: Vec<u64> = (0..2048)
        .map(|i| {
            if i % 8 == 7 {
                fresh[(i / 8) % 512]
            } else {
                hot[(i * 5) % 64]
            }
        })
        .collect();
    // A probe dear enough that a new range proposes the buffered path.
    let c = RangeCosts {
        branch_probe_ns: 2000,
        ..costs()
    };
    let mut auto = improved(&db, 512)?;
    run(&mut auto, &mut scratch, &mixed[..1024], c)?;
    let late = run(&mut auto, &mut scratch, &mixed[1024..], c)?;
    // Each new range is read buffered, and each hot range through the leaf
    // path, which is taken back at once since its pages are resident.
    assert_eq!(late.leaves(), 1024 * 7 / 8, "{:?}", late.chosen);
    assert!(late.switches > 0);
    assert_eq!(auto.retained(), RangeStrategy::Leaves);
    assert!(late.hit_rate() > 0.85, "{}", late.hit_rate());

    // The same ranges when a change of path starts an empty pool, with
    // two new ranges in a row so that the controller does change path.
    let paired: Vec<u64> = (0..2048)
        .map(|i| {
            if i % 8 >= 6 {
                fresh[(i / 4) % 512]
            } else {
                hot[(i * 5) % 64]
            }
        })
        .collect();
    let mut kept = improved(&db, 512)?;
    let mut emptied = seeded(&db, 512)?.with_evaluation(Evaluation::Window);
    run(&mut kept, &mut scratch, &paired[..1024], c)?;
    run(&mut emptied, &mut scratch, &paired[..1024], c)?;
    let (with, without) = (
        run(&mut kept, &mut scratch, &paired[1024..], c)?,
        run(&mut emptied, &mut scratch, &paired[1024..], c)?,
    );
    assert!(with.switches > 0 && without.switches > 0);
    assert!(
        with.hits > 2 * without.hits,
        "kept {} of {}, emptied {} of {}",
        with.hits,
        with.hits + with.misses,
        without.hits,
        without.hits + without.misses
    );
    Ok(())
}

/// Hot, then new, then hot again: the path follows, the pool is given back
/// only after a whole history of calls that did not use it, and it is
/// never over its budget.
#[test]
fn concentration_changes_are_followed_and_idle_pages_are_given_back() -> io::Result<()> {
    let (_dir, db) = store()?;
    let mut scratch = ScanBuffers::dual(16 * 1024, 0)?;
    let mut rng = Rng(9);
    let starts = scattered(&mut rng, 8 + 256);
    let (hot, fresh) = starts.split_at(8);
    let again: Vec<u64> = (0..128).map(|i| hot[i % 8]).collect();
    let c = RangeCosts {
        branch_probe_ns: 2000,
        ..costs()
    };
    let mut auto = improved(&db, 64)?;
    let first = run(&mut auto, &mut scratch, &again, c)?;
    assert!(first.leaves() >= 100, "{:?}", first.chosen);
    let held = auto.session().cache_usage().resident.unwrap().0;
    assert!(held > 0);

    // A short excursion keeps the pages: the return hits at once.
    run(&mut auto, &mut scratch, &fresh[..16], c)?;
    assert_eq!(auto.retained(), RangeStrategy::Leaves);
    let back = run(&mut auto, &mut scratch, &again, c)?;
    assert!(back.hit_rate() > 0.9, "{}", back.hit_rate());

    // A history of new ranges gives them back.
    let away = run(&mut auto, &mut scratch, &fresh[16..], c)?;
    assert_eq!(away.leaves(), 0, "{:?}", away.chosen);
    assert_eq!(auto.retained(), RangeStrategy::Buffered);
    assert_eq!(auto.session().cache_usage().resident.unwrap().0, 0);
    assert_eq!(auto.session().stats().pages, 0);

    let home = run(&mut auto, &mut scratch, &again, c)?;
    assert!(home.leaves() >= 100, "{:?}", home.chosen);
    Ok(())
}

/// While a pool fills, every leaf is a miss. Measured every scan, that must
/// not read as eviction and end the path before the ranges come back.
#[test]
fn filling_a_pool_is_not_measured_as_eviction() -> io::Result<()> {
    let (_dir, db) = store()?;
    let mut scratch = ScanBuffers::dual(16 * 1024, 0)?;
    let hot = scattered(&mut Rng(31), 128);
    let cycle: Vec<u64> = (0..128 * 6).map(|i| hot[i % 128]).collect();
    // Nothing is told: only the measured decoding separates the paths.
    let unknown = RangeCosts {
        descent_ns: 0,
        decode_ns: 0,
        branch_probe_ns: 0,
        full_probe_ns: 0,
        branch_fill_ns: 0,
        full_fill_ns: 0,
        branch_bytes: 0,
        full_bytes: 0,
    };
    let mut auto = improved(&db, 512)?.with_calibration(NonZeroU64::new(4).unwrap());
    run(&mut auto, &mut scratch, &cycle[..128 * 3], unknown)?;
    let late = run(&mut auto, &mut scratch, &cycle[128 * 3..], unknown)?;
    assert_eq!(late.leaves(), 128 * 3, "{:?}", late.chosen);
    assert_eq!(late.misses, 0);
    assert_eq!(auto.calibration().unwrap().reuse_ppm, 1_000_000);
    Ok(())
}

/// A forecast that expects the root alone to be reused never tries the
/// branches of new ranges. Counting what the buffered descents decoded
/// again shows the reuse, without trying the path.
#[test]
fn shadow_descents_revisit_a_pessimistic_branch_forecast() -> io::Result<()> {
    let (_dir, db) = store()?;
    let mut scratch = ScanBuffers::dual(16 * 1024, 0)?;
    let fresh = scattered(&mut Rng(3), 1024);
    // Widths far above the tree's and room for a few pages: about one
    // probe in four is forecast to hit, worth less than the probe below.
    let widths = [4000u32, 64_000, 1_024_000].map(|w| NonZeroU32::new(w).unwrap());
    let dear = RangeCosts {
        branch_probe_ns: 600,
        full_probe_ns: 900,
        ..costs()
    };
    let start = |shadow: bool| -> io::Result<Auto> {
        let auto = seeded(&db, 512)?
            .with_evaluation(Evaluation::Window)
            .with_calibration(NonZeroU64::new(4).unwrap())
            .with_branch_prior(&widths, nz(BUDGET / 16), nz(128));
        Ok(if shadow {
            auto.with_shadow_descents(nz(4096))
        } else {
            auto
        })
    };
    let mut plain = start(false)?;
    assert!(plain.branch_forecast().unwrap().steady_ppm < 400_000);
    let told = run(&mut plain, &mut scratch, &fresh, dear)?;
    assert_eq!(told.chosen, [1024, 0, 0]);

    let mut shadowed = start(true)?;
    run(&mut shadowed, &mut scratch, &fresh[..768], dear)?;
    assert!(shadowed.shadow_ppm().unwrap() > 400_000);
    let seen = run(&mut shadowed, &mut scratch, &fresh[768..], dear)?;
    assert_eq!(seen.chosen, [0, 256, 0]);
    assert!(seen.hit_rate() > 0.5, "{}", seen.hit_rate());
    Ok(())
}

/// The characteristic-time equations solved in floating point.
fn reference(pages: usize, widths: &[u32]) -> f64 {
    let capacity = pages as f64 - 1.0;
    let total: f64 = widths.iter().map(|w| f64::from(*w)).sum();
    let levels = widths.len() as f64 + 1.0;
    if pages == 0 {
        return 0.0;
    }
    if capacity >= total {
        return 1.0;
    }
    if capacity <= 0.0 {
        return 1.0 / levels;
    }
    let (mut lo, mut hi) = (0.0f64, 1e30f64);
    for _ in 0..400 {
        let mid = (lo + hi) / 2.0;
        let held: f64 = widths
            .iter()
            .map(|w| f64::from(*w) * mid / (f64::from(*w) + mid))
            .sum();
        if held < capacity {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    (1.0 + widths
        .iter()
        .map(|w| lo / (f64::from(*w) + lo))
        .sum::<f64>())
        / levels
}

#[test]
fn forecast_against_an_independent_solver() {
    let mut rng = Rng(0xf1f0);
    let mut worst = 0.0f64;
    let cases = if cfg!(miri) { 200 } else { 20_000 };
    for _ in 0..cases {
        let levels = rng.next() % 6;
        let widths: Vec<u32> = (0..levels)
            .map(|_| 1 + (rng.next() >> (32 + rng.next() % 32)) as u32)
            .collect();
        let total: u64 = widths.iter().map(|w| u64::from(*w)).sum();
        let pages = match rng.next() % 4 {
            0 => (rng.next() % 4) as usize,
            1 => (rng.next() % (total + 3)) as usize,
            2 => (rng.next() % (2 * total + 3)) as usize,
            _ => (rng.next() >> (rng.next() % 64)) as usize,
        };
        let horizon = nz(1 + (rng.next() >> (rng.next() % 64)) as usize);
        let nzw: Vec<NonZeroU32> = widths
            .iter()
            .map(|w| NonZeroU32::new(*w).unwrap())
            .collect();
        let f = BranchForecast::fifo(pages, &nzw, horizon);
        assert!(
            f.steady_ppm <= 1_000_000 && f.starting_ppm <= 1_000_000,
            "{pages} {widths:?}"
        );
        assert!(
            f.starting_ppm <= f.steady_ppm + 1,
            "starts above steady: {pages} {widths:?} {horizon} {f:?}"
        );
        let want = reference(pages, &widths);
        worst = worst.max((f.steady_ppm as f64 / 1e6 - want).abs());
    }
    assert!(
        worst < 0.001,
        "worst gap to the floating point solution {worst}"
    );
    for pages in [0, 1, 2, usize::MAX] {
        for w in [vec![], vec![1], vec![u32::MAX; 8]] {
            for h in [1, 2, usize::MAX] {
                let nzw: Vec<NonZeroU32> = w.iter().map(|w| NonZeroU32::new(*w).unwrap()).collect();
                let f = BranchForecast::fifo(pages, &nzw, nz(h));
                assert!(f.steady_ppm <= 1_000_000 && f.starting_ppm <= 1_000_000);
            }
        }
    }
    // More room never forecasts less reuse.
    let w: Vec<NonZeroU32> = [4u32, 64, 1024, 16384]
        .map(|w| NonZeroU32::new(w).unwrap())
        .to_vec();
    let mut last = 0;
    for pages in 0..20_000 {
        let f = BranchForecast::fifo(pages, &w, nz(512));
        assert!(
            f.steady_ppm >= last,
            "{pages}: {} after {last}",
            f.steady_ppm
        );
        last = f.steady_ppm;
    }
}

/// New ranges propose the branch path and hot ranges the leaf path, turn
/// by turn, so that no proposal is ever repeated by the next request.
/// Each wider path is still taken at its second proposal.
#[test]
fn alternating_wider_proposals_are_both_taken() -> io::Result<()> {
    let (_dir, db) = store()?;
    let mut scratch = ScanBuffers::dual(16 * 1024, 0)?;
    let starts = scattered(&mut Rng(41), 8 + 512);
    let (hot, fresh) = starts.split_at(8);
    // A forecast that every branch is held makes the branch path worth its
    // probe for a range never seen, and the leaf path for one seen before.
    let widths = [4u32, 64].map(|w| NonZeroU32::new(w).unwrap());
    let mut auto = improved(&db, 512)?.with_branch_prior(&widths, nz(400), nz(128));
    let turns: Vec<u64> = (0..256)
        .map(|i| {
            if i % 2 == 0 {
                fresh[i / 2]
            } else {
                hot[(i / 2) % 8]
            }
        })
        .collect();
    // The hot ranges enter the history under probes too dear for any
    // cache, so that neither wider path has been proposed before the turns.
    let dear = RangeCosts {
        branch_probe_ns: 1 << 30,
        full_probe_ns: 1 << 30,
        ..costs()
    };
    let seen = run(&mut auto, &mut scratch, hot, dear)?;
    assert_eq!(seen.chosen, [8, 0, 0]);
    let first = run(&mut auto, &mut scratch, &turns[..8], costs())?;
    // Branches at the second new range, leaves at the second hot one.
    assert_eq!(first.chosen, [2, 3, 3], "{:?}", first.chosen);
    let late = run(&mut auto, &mut scratch, &turns[32..], costs())?;
    assert_eq!(late.chosen, [0, 112, 112], "{:?}", late.chosen);
    assert_eq!(auto.retained(), RangeStrategy::Leaves);
    Ok(())
}

/// The dispatcher times its own lookups and admissions. Which value a
/// clock gives is not asserted, only what was and was not measured.
#[test]
fn probe_and_fill_costs_are_measured_on_the_paths_that_pay_them() -> io::Result<()> {
    let (_dir, db) = store()?;
    let mut scratch = ScanBuffers::dual(16 * 1024, 0)?;
    let hot = scattered(&mut Rng(43), 8);
    // A descent worth far more than any lookup a loaded host can time, so
    // that no choice below depends on what the clock gives.
    let unknown = RangeCosts {
        descent_ns: 1 << 30,
        branch_probe_ns: 0,
        full_probe_ns: 0,
        branch_fill_ns: 0,
        full_fill_ns: 0,
        ..costs()
    };
    // Without calibration no scan is sampled and nothing is measured.
    let mut idle = improved(&db, 64)?.with_measured_costs();
    run(&mut idle, &mut scratch, &hot.repeat(4), unknown)?;
    let none = idle.measured_costs().unwrap();
    assert!(none.clock_ns >= 1);
    for cost in [
        none.branch_probe,
        none.full_probe,
        none.branch_fill,
        none.full_fill,
    ] {
        assert_eq!(cost, MeasuredCost::Unobserved);
    }
    assert!(improved(&db, 64)?.measured_costs().is_none());

    let mut auto = improved(&db, 64)?
        .with_calibration(NonZeroU64::new(4).unwrap())
        .with_measured_costs();
    // New ranges stay buffered: no pool is looked up and nothing is timed.
    let fresh = scattered(&mut Rng(47), 16);
    let cold = run(&mut auto, &mut scratch, &fresh, unknown)?;
    assert_eq!(cold.chosen, [16, 0, 0]);
    let before = auto.measured_costs().unwrap();
    assert_eq!(before.full_probe, MeasuredCost::Unobserved);
    assert_eq!(before.branch_probe, MeasuredCost::Unobserved);

    // Hot ranges take the leaf path, which pays all four costs. The rows
    // are checked by `run` as on every other path.
    let warm = run(&mut auto, &mut scratch, &hot.repeat(8), unknown)?;
    assert!(warm.leaves() >= 48, "{:?}", warm.chosen);
    let seen = auto.measured_costs().unwrap();
    assert_eq!(seen.mass, ROWS);
    for cost in [
        seen.branch_probe,
        seen.full_probe,
        seen.branch_fill,
        seen.full_fill,
    ] {
        assert_ne!(cost, MeasuredCost::Unobserved);
        // Below the limit is planned with as the limit, never as nothing.
        assert!(cost.planned_ns().is_some_and(|ns| ns >= 1), "{cost:?}");
    }
    // A caller's pessimistic value no longer decides once a cost is seen.
    let dear = RangeCosts {
        full_probe_ns: 1 << 40,
        branch_probe_ns: 1 << 40,
        ..unknown
    };
    let kept = run(&mut auto, &mut scratch, &hot.repeat(4), dear)?;
    assert_eq!(kept.chosen, [0, 0, 32]);
    Ok(())
}
