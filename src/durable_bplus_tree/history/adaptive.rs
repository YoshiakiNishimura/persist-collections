//! Timed maintenance shares the query optimizer's cost ranking and hysteresis.
use super::*;
use crate::{
    Auto,
    adaptive::{Choice, Controller},
};
use HistoryGcStrategy::{MarkAndSweep, ReferenceCounting, Watermark};
use persist_collections_proof_kernel::history_gc as kernel;
use std::{
    sync::mpsc::{Receiver, RecvTimeoutError},
    time::{Duration, Instant},
};

const FAST: Duration = Duration::from_millis(250);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HistorySample {
    pub files: u64,
    /// Logical lengths, not allocated disk space.
    pub bytes: u64,
    pub pins: u64,
    pub eligible: u64,
    pub gaps: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HistoryDecision {
    pub sample: HistorySample,
    pub plan: Option<(HistoryGcStrategy, HistoryGcPolicy)>,
    pub result: HistoryGc,
    pub elapsed: Duration,
    pub next_check: Duration,
    pub busy: bool,
}

#[derive(Clone, Debug)]
pub struct AdaptiveHistoryGc {
    control: Controller<HistoryGcStrategy>,
    previous: u64,
    delay: Duration,
    budget: u64,
    // Observed elapsed microseconds per inspected file (EWMA).
    costs: [Option<u64>; 3],
    last: HistoryDecision,
}

impl Auto {
    pub fn adaptive_history_gc(self) -> AdaptiveHistoryGc {
        let control = Controller::new(Watermark);
        AdaptiveHistoryGc {
            control,
            previous: 0,
            delay: FAST,
            budget: 16,
            costs: [None; 3],
            last: HistoryDecision {
                sample: HistorySample::default(),
                plan: None,
                result: HistoryGc::default(),
                elapsed: Duration::ZERO,
                next_check: FAST,
                busy: false,
            },
        }
    }
}

fn mode(s: HistoryGcStrategy) -> kernel::Mode {
    match s {
        Watermark => kernel::Mode::Watermark,
        ReferenceCounting => kernel::Mode::ReferenceCounting,
        MarkAndSweep => kernel::Mode::MarkAndSweep,
    }
}

fn strategy(m: kernel::Mode) -> HistoryGcStrategy {
    match m {
        kernel::Mode::Watermark => Watermark,
        kernel::Mode::ReferenceCounting => ReferenceCounting,
        kernel::Mode::MarkAndSweep => MarkAndSweep,
    }
}

#[cfg(test)]
fn slot(s: HistoryGcStrategy) -> usize {
    kernel::slot(mode(s)) as usize
}

impl AdaptiveHistoryGc {
    pub fn switches(&self) -> u64 {
        self.control.switches()
    }
    pub fn last(&self) -> HistoryDecision {
        self.last
    }

    pub(super) fn plan(
        &mut self,
        s: HistorySample,
    ) -> io::Result<Option<(HistoryGcStrategy, HistoryGcPolicy)>> {
        let growth = kernel::difference(s.files, self.previous);
        self.last.sample = s;
        self.last.plan = None;
        // Gaps can indicate compaction. Only a link walk can distinguish
        // unreferenced files within a pinned span.
        let gate = kernel::gate(s.eligible, s.gaps, s.pins, s.files);
        if gate == 0 {
            return Ok(None);
        }
        let scores = kernel::scores(&self.costs, s.files, mode(self.control.active()));
        let policy = match kernel::policy(s.files, s.bytes, self.budget, growth, s.eligible) {
            0 => HistoryGcPolicy::Eager,
            1 => HistoryGcPolicy::KeepRecent(2),
            _ => HistoryGcPolicy::Incremental {
                max_files: self.budget,
            },
        };
        self.control.step(
            || Some(scores),
            std::convert::identity,
            |scores, old| {
                let (best, incumbent_valid) = kernel::select_mode(mode(old), gate, scores);
                Choice {
                    best: strategy(best),
                    incumbent_valid,
                    payload: (),
                }
            },
            |_, ()| Ok::<_, io::Error>(()),
        )?;
        self.last.plan = Some((self.control.active(), policy));
        Ok(self.last.plan)
    }

    /// One immediate observation. For automatic timing use run, or schedule
    /// the next tick after the returned next_check delay.
    pub fn tick<K, V, F>(&mut self, tree: &DurableBPlusTree<K, V, F>) -> io::Result<HistoryDecision>
    where
        K: Clone + Ord + Serialize + DeserializeOwned,
        V: Serialize + DeserializeOwned,
        F: SnapshotFormat,
    {
        let candidate = self.tick_candidate(tree);
        kernel::publish(self, candidate)?;
        Ok(self.last)
    }

    // Errors preserve all controller feedback. Completed unlinks are separate
    // filesystem effects and are observed afresh on the next pass.
    fn tick_candidate<K, V, F>(&self, tree: &DurableBPlusTree<K, V, F>) -> io::Result<Self>
    where
        K: Clone + Ord + Serialize + DeserializeOwned,
        V: Serialize + DeserializeOwned,
        F: SnapshotFormat,
    {
        let start = Instant::now();
        let anchor = open_lock(&tree.directory)?;
        match anchor.try_lock() {
            Err(fs::TryLockError::WouldBlock) => {
                let mut next = self.clone();
                next.delay =
                    Duration::from_millis(kernel::busy_delay(self.delay.as_millis() as u64));
                next.last = HistoryDecision {
                    sample: Default::default(),
                    plan: None,
                    result: Default::default(),
                    elapsed: start.elapsed(),
                    next_check: next.delay,
                    busy: true,
                };
                return Ok(next);
            }
            Err(fs::TryLockError::Error(e)) => return Err(e),
            Ok(()) => {}
        }
        let mut next = self.clone();
        let result = tree.sweep_locked(anchor, None, Some(&mut next))?;
        let elapsed = start.elapsed();
        let (ns, micros) = kernel::elapsed(elapsed.as_nanos());
        let s = next.last.sample;
        let measured = next
            .last
            .plan
            .map(|(strategy, _)| kernel::slot(mode(strategy)));
        next.costs = kernel::observe_all(self.costs, measured, micros, s.files);
        let (remaining, wait, budget) = kernel::feedback(
            (self.previous, self.delay.as_millis() as u64, self.budget),
            (s.files, s.eligible, s.bytes),
            result.files_removed,
            ns,
            measured.is_some(),
        );
        next.previous = remaining;
        next.delay = Duration::from_millis(wait);
        next.budget = budget;
        next.last.elapsed = elapsed;
        next.last.result = result;
        next.last.next_check = next.delay;
        next.last.busy = false;
        Ok(next)
    }

    /// Blocking maintenance loop for a dedicated thread. Sending a stop
    /// message or dropping the sender wakes the wait. I/O errors propagate.
    pub fn run<K, V, F>(
        &mut self,
        tree: &DurableBPlusTree<K, V, F>,
        stop: Receiver<()>,
    ) -> io::Result<()>
    where
        K: Clone + Ord + Serialize + DeserializeOwned,
        V: Serialize + DeserializeOwned,
        F: SnapshotFormat,
    {
        loop {
            match stop.recv_timeout(self.delay) {
                Err(RecvTimeoutError::Timeout) => {
                    self.tick(tree)?;
                }
                _ => return Ok(()),
            }
        }
    }
}

#[test]
fn sustained_cost_advantage_switches_but_one_sample_does_not() {
    let mut gc = Auto.adaptive_history_gc();
    let s = HistorySample {
        files: 8,
        eligible: 8,
        ..Default::default()
    };
    gc.costs = [Some(90), Some(10), Some(80)];
    assert_eq!(
        gc.plan(s).unwrap(),
        Some((Watermark, HistoryGcPolicy::KeepRecent(2)))
    );
    assert_eq!(gc.plan(s).unwrap().unwrap().0, ReferenceCounting);
    gc.costs = [Some(5), Some(95), Some(80)];
    assert_eq!(gc.plan(s).unwrap().unwrap().0, ReferenceCounting);
    assert_eq!(gc.plan(s).unwrap().unwrap().0, Watermark);
    assert_eq!(gc.switches(), 2);
}

#[test]
fn extracted_ranking_matches_shared_optimizer() {
    use crate::{CostEstimate, Objective};
    let modes = [Watermark, ReferenceCounting, MarkAndSweep];
    for old in modes {
        for files in [0, 1, 2, 100, u64::MAX] {
            for units in [
                [0, 0, 0],
                [10, 15, 40],
                [95, 0, 17],
                [50, 30, 30],
                [u64::MAX; 3],
            ] {
                let orig = modes.map(|m| {
                    let score = units[slot(m)]
                        .saturating_mul(files)
                        .saturating_add(if m == old { 0 } else { 20 });
                    (m, CostEstimate::memory(files, files, score))
                });
                let (expected, _) =
                    crate::optimization::rank(orig, Some(old), |c| Objective::Latency.score(*c))
                        .unwrap();
                let [w, r, m] = modes.map(|m| kernel::cost(units[slot(m)], files, m == old));
                assert_eq!(
                    kernel::winner(slot(old) as u64, w, r, m),
                    slot(expected) as u64
                );
            }
        }
    }
}

#[test]
fn forecast_matches_integer_reference_at_boundaries() {
    let limit = u128::from(u64::MAX);
    for ns in [
        0,
        1,
        999,
        1000,
        1001,
        limit,
        limit + 1,
        limit * 1000 + 999,
        u128::MAX,
    ] {
        let elapsed = Duration::from_nanos(ns.min(limit) as u64);
        let (n, us) = kernel::elapsed(ns);
        assert_eq!(n, elapsed.as_nanos() as u64);
        assert_eq!(us, (ns / 1000).min(limit) as u64);
        for files in [0, 1, 2, 3, 17, u64::MAX] {
            let unit = u128::from(us).div_ceil(u128::from(files.max(1)));
            for old in [None, Some(0), Some(1), Some(2), Some(9), Some(u64::MAX)] {
                let expected = old.map_or(unit, |x| (3 * u128::from(x) + unit).min(limit) / 4);
                assert_eq!(kernel::observe(old, true, us, files), Some(expected as u64));
                assert_eq!(kernel::observe(old, false, us, files), old);
                for i in 0..3 {
                    assert_eq!(
                        kernel::estimate(old, i),
                        old.unwrap_or([10, 15, 40][i as usize])
                    );
                }
            }
            assert_eq!(kernel::difference(files, us), files.saturating_sub(us));
        }
    }
}

#[test]
#[cfg(feature = "postcard")]
fn only_completed_measurement_updates_forecast() -> io::Result<()> {
    let d = tempfile::tempdir()?;
    let mut tree = DurableBPlusTree::<u64, u64, crate::Postcard>::open(d.path(), 1)?;
    let mut gc = Auto.adaptive_history_gc();
    gc.tick(&tree)?;
    assert_eq!(gc.costs, [None; 3]);
    let mut tx = tree.begin_transaction(
        crate::ConcurrencyControl::VersionHistory,
        crate::CachePolicy::Disabled,
    )?;
    tx.put(4, 6);
    tx.commit()?;
    let decision = gc.tick(&tree)?;
    let mut expected = [None; 3];
    expected[slot(decision.plan.unwrap().0)] = Some(decision.elapsed.as_micros() as u64);
    assert_eq!(gc.costs, expected);
    assert_eq!(gc.previous, 0);
    gc.tick(&tree)?;
    assert_eq!(gc.costs, expected);
    Ok(())
}

#[test]
fn busy_delay_is_bounded_and_never_shortens_an_idle_interval() {
    for ms in (0..=30_001).chain([u64::MAX]) {
        let d = kernel::busy_delay(ms);
        assert_eq!(
            d,
            ms.clamp(250, 30_000)
                .max((ms.saturating_mul(2)).clamp(500, 2000))
        );
        let settled = kernel::busy_delay(kernel::busy_delay(d));
        assert_eq!(settled, ms.clamp(2000, 30_000));
        assert_eq!(kernel::busy_delay(settled), settled);
    }
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn contention_preserves_feedback_and_pending_switch() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let tree = DurableBPlusTree::<u64, u64, crate::Postcard>::open(dir.path(), 1)?;
    let other = DurableBPlusTree::<u64, u64, crate::Postcard>::open(dir.path(), 1)?;
    let _lock = tree.locked_session(crate::CachePolicy::Disabled)?;
    let mut gc = Auto.adaptive_history_gc();
    let sample = HistorySample {
        files: 8,
        eligible: 8,
        ..Default::default()
    };
    gc.costs = [Some(90), Some(10), Some(80)];
    gc.previous = 6;
    gc.budget = 32;
    assert_eq!(gc.plan(sample)?.unwrap().0, Watermark);
    let costs = gc.costs;
    for ms in [500, 1000, 2000, 2000, 30000, 30000] {
        if ms == 30000 {
            gc.delay = Duration::from_secs(30);
        }
        let d = gc.tick(&other)?;
        assert!(d.busy && d.plan.is_none());
        assert_eq!(d.next_check, Duration::from_millis(ms));
        assert_eq!((gc.previous, gc.budget, gc.costs), (6, 32, costs));
        assert_eq!(gc.switches(), 0);
    }
    assert_eq!(gc.plan(sample)?.unwrap().0, ReferenceCounting);
    assert_eq!(gc.switches(), 1);
    Ok(())
}

#[test]
fn feedback_uses_old_baseline_and_only_resizes_measured_batches() {
    for previous in [0, 5, 6, 9, u64::MAX] {
        for removed in [0, 1, 4, 9, u64::MAX] {
            for ns in [0, 4_999_999, 5_000_000, 10_000_000, 10_000_001, u64::MAX] {
                for measured in [true, false] {
                    let (remaining, wait, budget) =
                        kernel::feedback((previous, 750, 4), (9, 1, 17), removed, ns, measured);
                    assert_eq!(remaining, 9u64.saturating_sub(removed));
                    let expected = if removed == 0 || ns > 10_000_000 {
                        1500
                    } else if previous <= 5 {
                        250
                    } else {
                        2000
                    };
                    assert_eq!(wait, expected);
                    assert_eq!(
                        budget,
                        if measured {
                            kernel::budget(4, removed, ns)
                        } else {
                            4
                        }
                    );
                }
            }
        }
    }
    assert_eq!(
        kernel::feedback((0, 30000, 128), (0, 0, 0), 0, u64::MAX, false),
        (0, 30000, 128)
    );
}

#[test]
fn extracted_cost_array_matches_per_slot_observations() {
    let modes = [Watermark, ReferenceCounting, MarkAndSweep];
    assert_eq!(modes.map(slot), [0, 1, 2]);
    for costs in [[None; 3], [Some(0), Some(25), Some(u64::MAX)]] {
        for measured in [None, Some(0), Some(1), Some(2), Some(3), Some(u64::MAX)] {
            for micros in [0, 1, 999, u64::MAX] {
                for files in [0, 1, 16, u64::MAX] {
                    let expected = std::array::from_fn(|i| {
                        kernel::observe(costs[i], measured == Some(i as u64), micros, files)
                    });
                    assert_eq!(
                        kernel::observe_all(costs, measured, micros, files),
                        expected
                    );
                }
            }
        }
    }
}

#[test]
fn typed_modes_cover_gates_and_incumbent_ties() {
    let modes = [Watermark, ReferenceCounting, MarkAndSweep];
    for old in modes {
        assert_eq!(strategy(mode(old)), old);
        for a in [0, 1, u64::MAX] {
            for b in [0, 1, u64::MAX] {
                for c in [0, 1, u64::MAX] {
                    let scores = [a, b, c];
                    let (forced, valid) = kernel::select_mode(mode(old), 1, scores);
                    assert_eq!(strategy(forced), MarkAndSweep);
                    assert_eq!(valid, old == MarkAndSweep);
                    let (best, valid) = kernel::select_mode(mode(old), 2, scores);
                    let expected = modes
                        .into_iter()
                        .min_by_key(|s| (scores[slot(*s)], *s != old))
                        .unwrap();
                    assert_eq!(strategy(best), expected);
                    assert!(valid);
                }
            }
        }
    }
}

#[test]
fn score_array_matches_saturating_prices_with_defaults() {
    for active in [Watermark, ReferenceCounting, MarkAndSweep] {
        for files in [0, 1, 16, u64::MAX / 10, u64::MAX] {
            for costs in [
                [None; 3],
                [Some(0), None, Some(1)],
                [Some(1), Some(u64::MAX), None],
                [Some(u64::MAX - 1), Some(7), Some(8)],
            ] {
                let expected = std::array::from_fn(|i| {
                    let unit = costs[i].unwrap_or([10u64, 15, 40][i]);
                    unit.saturating_mul(files)
                        .saturating_add(if i == slot(active) { 0 } else { 20 })
                });
                assert_eq!(kernel::scores(&costs, files, mode(active)), expected);
            }
        }
    }
}
