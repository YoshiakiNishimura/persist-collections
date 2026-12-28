//! Timed maintenance shares the query optimizer's cost ranking and hysteresis.
use super::*;
use crate::{Auto, CostEstimate, Objective, adaptive::Controller};
use HistoryGcStrategy::{MarkAndSweep, ReferenceCounting, Watermark};
use std::{
    sync::mpsc::{Receiver, RecvTimeoutError},
    time::{Duration, Instant},
};

pub(super) const TARGET: Duration = Duration::from_millis(10);
const FAST: Duration = Duration::from_millis(250);
const IDLE: Duration = Duration::from_secs(30);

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
        let mut control = Controller::new(Watermark);
        control.set_objective(Objective::Latency);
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
        let trace = s.gaps > 0 && s.pins > 0 && s.files > 0;
        if s.eligible == 0 && !trace {
            return Ok(None);
        }
        let estimate = |strategy| {
            let i = slot(strategy);
            let unit = self.costs[i].unwrap_or([10, 15, 40][i]);
            let transition = if strategy == self.control.active() {
                0
            } else {
                20
            };
            let latency = unit.saturating_mul(s.files).saturating_add(transition);
            (strategy, CostEstimate::memory(s.files, s.files, latency))
        };
        // With no ordinary candidates only tracing can discover more work.
        let candidates = if trace && s.eligible == 0 {
            vec![estimate(MarkAndSweep)]
        } else {
            vec![
                estimate(Watermark),
                estimate(ReferenceCounting),
                estimate(MarkAndSweep),
            ]
        };
        let policy = if s.files > self.budget || s.bytes >= 64 * 1024 * 1024 {
            HistoryGcPolicy::Incremental {
                max_files: self.budget,
            }
        } else if growth >= 4 && s.eligible > 2 {
            HistoryGcPolicy::KeepRecent(2)
        } else {
            HistoryGcPolicy::Eager
        };
        self.control
            .step_costs(candidates[0], candidates[1..].iter().copied(), |_| {
                Ok::<_, io::Error>(())
            })?;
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
                self.delay = (self.delay * 2).min(Duration::from_secs(2));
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
        let s = next.last.sample;
        if let Some((strategy, _)) = next.last.plan {
            let cost = &mut next.costs[slot(strategy)];
            let unit = (elapsed.as_micros().min(u64::MAX as u128) as u64).div_ceil(s.files.max(1));
            *cost = Some(cost.map_or(unit, |old| old.saturating_mul(3).saturating_add(unit) / 4));
            if elapsed > TARGET {
                next.budget = (next.budget / 2).max(1)
            } else if result.files_removed >= next.budget && elapsed < TARGET / 2 {
                next.budget = (next.budget * 2).min(256)
            }
        }
        next.previous = s.files.saturating_sub(result.files_removed);
        next.delay = if result.files_removed == 0 || elapsed > TARGET {
            (self.delay * 2).min(IDLE)
        } else if s.eligible > result.files_removed
            || s.bytes >= 64 * 1024 * 1024
            || s.files.saturating_sub(self.previous) >= 4
        {
            FAST
        } else {
            Duration::from_secs(2)
        };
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
