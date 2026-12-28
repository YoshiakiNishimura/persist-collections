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

pub(super) const TARGET: Duration = Duration::from_millis(10);
const FAST: Duration = Duration::from_millis(250);

#[derive(Clone, Copy, Debug, Default)]
pub struct HistorySample {
    pub files: u64,
    /// Logical lengths, not allocated disk space.
    pub bytes: u64,
    pub pins: u64,
    pub eligible: u64,
    pub gaps: u64,
}

#[derive(Clone, Copy, Debug)]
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

fn slot(s: HistoryGcStrategy) -> usize {
    match s {
        Watermark => 0,
        ReferenceCounting => 1,
        MarkAndSweep => 2,
    }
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
        let growth = s.files.saturating_sub(self.previous);
        self.last.sample = s;
        self.last.plan = None;
        // Gaps can indicate compaction. Only a link walk can distinguish
        // unreferenced files within a pinned span.
        let gate = kernel::gate(s.eligible, s.gaps, s.pins, s.files);
        if gate == 0 {
            return Ok(None);
        }
        let active = slot(self.control.active());
        let scores = [0usize, 1, 2].map(|i| {
            kernel::cost(
                self.costs[i].unwrap_or([10, 15, 40][i]),
                s.files,
                i == active,
            )
        });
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
            |[w, r, m], old| {
                let best = if gate == 1 {
                    MarkAndSweep
                } else {
                    [Watermark, ReferenceCounting, MarkAndSweep]
                        [kernel::winner(active as u64, w, r, m) as usize]
                };
                Choice {
                    best,
                    incumbent_valid: gate == 2 || old == MarkAndSweep,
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
        let start = Instant::now();
        let anchor = open_lock(&tree.directory)?;
        match anchor.try_lock() {
            Err(fs::TryLockError::WouldBlock) => {
                self.delay =
                    Duration::from_millis(kernel::backoff(self.delay.as_millis() as u64, 2000));
                self.last = HistoryDecision {
                    sample: Default::default(),
                    plan: None,
                    result: Default::default(),
                    elapsed: start.elapsed(),
                    next_check: self.delay,
                    busy: true,
                };
                return Ok(self.last);
            }
            Err(fs::TryLockError::Error(e)) => return Err(e),
            Ok(()) => {}
        }
        let mut next = self.clone();
        let result = tree.sweep_locked(anchor, None, Some(&mut next))?;
        let elapsed = start.elapsed();
        let ns = elapsed.as_nanos().min(u64::MAX as u128) as u64;
        let s = next.last.sample;
        if let Some((strategy, _)) = next.last.plan {
            let cost = &mut next.costs[slot(strategy)];
            let unit = (elapsed.as_micros().min(u64::MAX as u128) as u64).div_ceil(s.files.max(1));
            *cost = Some(cost.map_or(unit, |old| old.saturating_mul(3).saturating_add(unit) / 4));
            next.budget = kernel::budget(next.budget, result.files_removed, ns);
        }
        next.previous = s.files.saturating_sub(result.files_removed);
        next.delay = Duration::from_millis(kernel::delay(
            self.delay.as_millis() as u64,
            result.files_removed,
            ns,
            s.eligible,
            s.bytes,
            s.files.saturating_sub(self.previous),
        ));
        next.last.elapsed = elapsed;
        next.last.result = result;
        next.last.next_check = next.delay;
        next.last.busy = false;
        *self = next;
        Ok(self.last)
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
