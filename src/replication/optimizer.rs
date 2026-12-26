//! A byte-equivalent forecast. Disk space is a feasibility constraint,
//! separate from projected traffic and the cost of replaying one image.
use super::{
    ReplicationUnit as Unit,
    units::{MAX_EDITS, PAGE},
};
use crate::{
    Constraints, CostEstimate, CostVector, Objective, Weights,
    adaptive::{Controller, SelectionError},
};
use std::{
    io,
    path::Path,
    time::{Duration, Instant},
};

/// Session-local knobs. A zero reserve allows using all reported free space.
#[derive(Clone, Copy, Debug)]
pub struct ReplicationTuning {
    /// Project the observed update rate over this time, capped at 32 writes.
    pub horizon: Duration,
    /// Relative cost of one estimated recovery per horizon.
    pub recovery_weight: u64,
    /// Free bytes to leave untouched when planning a publication.
    pub reserve_bytes: u64,
    /// Optional additional limit on estimated space for staging.
    pub staging_limit: Option<u64>,
}
impl Default for ReplicationTuning {
    fn default() -> Self {
        Self {
            horizon: Duration::from_secs(1),
            recovery_weight: 1,
            reserve_bytes: 0,
            staging_limit: None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct ReplicationCost {
    pub unit: Unit,
    pub staging_bytes: u64,
    pub recovery_units: u64,
    pub score: u64,
}
#[derive(Clone, Debug)]
pub struct ReplicationPlan {
    pub selected: Unit,
    pub pending: Option<Unit>,
    pub switches: u64,
    pub mean_interval: Duration,
    pub forecast_writes: u64,
    pub changed_span: u64,
    pub changed_pages: u64,
    pub available_bytes: u64,
    pub candidates: [ReplicationCost; 4],
}

pub(super) struct Sample {
    pub size: usize,
    pub start: usize,
    pub span: usize,
    pub touched: usize,
    pub delta: Option<(usize, usize)>,
    pub history: usize,
    pub depth: usize,
}

pub(super) struct Optimizer {
    tuning: ReplicationTuning,
    control: Controller<Unit>,
    last: Instant,
    interval: Option<u64>,
    previous: Option<(usize, usize)>,
    pub plan: Option<ReplicationPlan>,
}

impl Optimizer {
    pub fn new(active: Unit, tuning: ReplicationTuning) -> Self {
        let mut control = Controller::new(active);
        control.set_objective(Objective::Weighted(Weights {
            disk_io: 1,
            latency: tuning.recovery_weight,
            sync: 4096,
            ..Default::default()
        }));
        Self {
            tuning,
            control,
            last: Instant::now(),
            interval: None,
            previous: None,
            plan: None,
        }
    }
    pub fn available(&self, root: &Path) -> io::Result<u64> {
        let stat = rustix::fs::statvfs(root)?;
        let free = stat.f_bavail.saturating_mul(stat.f_frsize);
        Ok(free
            .saturating_sub(self.tuning.reserve_bytes)
            .min(self.tuning.staging_limit.unwrap_or(u64::MAX)))
    }
    pub fn install(
        &mut self,
        s: Sample,
        copies: usize,
        space: u64,
        publish: impl FnOnce(Unit) -> io::Result<()>,
    ) -> io::Result<()> {
        let now = Instant::now();
        let elapsed = micros(now.duration_since(self.last)).max(1);
        let interval = self.interval.map_or(elapsed, |old| {
            old.saturating_mul(3).saturating_add(elapsed).div_ceil(4)
        });
        let count = micros(self.tuning.horizon)
            .div_ceil(interval)
            .clamp(1, MAX_EDITS as u64);
        let current = self.control.active();
        let costs = [Unit::Whole, Unit::Page, Unit::Log, Unit::Differential].map(|unit| {
            let cost = s.estimate(current, unit, copies, count, self.previous);
            let report = ReplicationCost {
                unit,
                staging_bytes: cost.resources.allocated_bytes,
                recovery_units: cost.latency_units,
                score: self.control.objective().score(cost),
            };
            (report, cost)
        });
        // Filter before the controller: changing free space is not a change to
        // the objective, and must not clear a pending winner every sample.
        let paths: Vec<_> = costs
            .iter()
            .filter(|(r, _)| r.staging_bytes <= space)
            .map(|(r, c)| (r.unit, *c))
            .collect();
        self.control
            .step_constrained(Constraints::default(), &paths, publish)
            .map_err(|e| match e {
                SelectionError::Infeasible => io::Error::new(
                    io::ErrorKind::StorageFull,
                    "no replication layout fits the staging budget",
                ),
                SelectionError::Migration(e) => e,
                SelectionError::DuplicatePath => io::Error::other("duplicate replication unit"),
            })?;
        self.interval = Some(interval);
        self.last = now;
        self.previous = Some((s.start, s.start + s.span));
        self.plan = Some(ReplicationPlan {
            selected: self.control.active(),
            pending: self.control.pending(),
            switches: self.control.switches(),
            mean_interval: Duration::from_micros(interval),
            forecast_writes: count,
            changed_span: s.span as u64,
            changed_pages: s.touched as u64,
            available_bytes: space,
            candidates: costs.map(|(report, _)| report),
        });
        Ok(())
    }
}
fn micros(d: Duration) -> u64 {
    d.as_micros().min(u64::MAX as u128) as u64
}
fn clamp(x: u128) -> u64 {
    x.min(u64::MAX as u128) as u64
}

impl Sample {
    fn estimate(
        &self,
        active: Unit,
        unit: Unit,
        width: usize,
        count: u64,
        prev: Option<(usize, usize)>,
    ) -> CostEstimate {
        use Unit::*;
        // The first write includes the rebase when changing layouts. Later
        // writes forecast the same page locality and edit span.
        let n = self.size as u128;
        let w = width as u128;
        let updates = count as u128;
        let page = PAGE as u128;
        let pages = n.div_ceil(page);
        let touched = self.touched as u128;
        let span = self.span as u128;
        let switch = active != unit;
        let drift = prev
            .map_or(span, |(start, end)| {
                (end.max(self.start + self.span) - start.min(self.start)) as u128
            })
            .min(n);
        let mut traffic = 0u128;
        let mut syncs = 0u128;
        let mut staging = 0u128;
        let mut recovery = 0u128;
        let mut depth = if switch { 0 } else { self.depth };
        let mut retained = self.history as u128;
        for i in 0..updates {
            let fresh = switch && i == 0;
            // Payload, new part count and total part count. One checked
            // manifest per slot is added below for every non-whole layout.
            let (payload, created, parts) = match unit {
                Whole => {
                    retained = n;
                    (n, 0, 0)
                }
                Page => {
                    retained = n;
                    if fresh {
                        (n, pages, pages)
                    } else {
                        (touched * page, touched, pages)
                    }
                }
                Log => {
                    if depth == 0 || depth > MAX_EDITS {
                        depth = 1;
                        retained = n;
                        (n, 1, 1)
                    } else {
                        depth += 1;
                        retained += span;
                        (span, 1, depth as u128)
                    }
                }
                Differential => {
                    if fresh || (i == 0 && self.delta.is_none()) {
                        retained = n;
                        (n, 1, 1)
                    } else {
                        let (base, delta) = self
                            .delta
                            .map_or((n, span), |(b, d)| (b as u128, d as u128));
                        let patch = if i == 0 { delta } else { delta.max(drift) };
                        retained = base + patch;
                        (patch, 1, 2)
                    }
                }
            };
            let envelope = if unit == Whole { 32 } else { 128 + 128 * parts };
            let written = payload + created * 16 + envelope;
            traffic += written + 256 * parts;
            syncs += created + 1;
            if i == 0 {
                // Estimate extra blocks while the incumbent is still pinned.
                staging = page + w * (written.div_ceil(page) * page + created * page + parts * 256);
            }
            let replay = match unit {
                Log | Differential => n * parts.saturating_sub(1),
                _ => 0,
            };
            recovery = w * (retained + envelope + parts * 1024) + replay;
        }
        CostEstimate {
            resources: CostVector {
                written_bytes: clamp(traffic * w),
                sync_operations: clamp(syncs * w),
                allocated_bytes: clamp(staging),
                ..Default::default()
            },
            latency_units: clamp(recovery),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn local() -> Sample {
        Sample {
            size: 262144,
            start: 1,
            span: 1,
            touched: 1,
            delta: None,
            history: 0,
            depth: 0,
        }
    }

    #[test]
    fn interval_and_failed_installation() -> io::Result<()> {
        let tuning = ReplicationTuning {
            horizon: Duration::from_secs(60),
            recovery_weight: 0,
            ..Default::default()
        };
        let mut slow = Optimizer::new(Unit::Whole, tuning);
        slow.last -= Duration::from_secs(90);
        slow.install(local(), 3, u64::MAX, |_| Ok(()))?;
        assert_eq!(slow.plan.unwrap().forecast_writes, 1);
        let mut fast = Optimizer::new(Unit::Whole, tuning);
        fast.install(local(), 3, u64::MAX, |_| Ok(()))?;
        assert_eq!(fast.plan.as_ref().unwrap().forecast_writes, 32);
        assert_eq!(fast.control.pending(), Some(Unit::Differential));
        let last = fast.last;
        let err = fast
            .install(local(), 3, u64::MAX, |unit| {
                assert_eq!(unit, Unit::Differential);
                Err(io::ErrorKind::StorageFull.into())
            })
            .unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::StorageFull);
        assert_eq!(fast.last, last);
        assert_eq!(fast.control.active(), Unit::Whole);
        assert_eq!(fast.control.pending(), Some(Unit::Differential));
        assert_eq!(fast.control.switches(), 0);
        Ok(())
    }
}
