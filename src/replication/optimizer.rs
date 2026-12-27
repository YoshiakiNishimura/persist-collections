//! A byte-equivalent forecast. Disk space is a feasibility constraint,
//! separate from projected traffic and the cost of replaying one image.
use super::{
    ReplicationUnit as Unit,
    units::{MAX_EDITS, PAGE},
};
use crate::adaptive::{Choice, Controller};
use crate::folding::Input;
use persist_collections_proof_kernel::replica;
const _: () = assert!(PAGE == 4096 && MAX_EDITS == 32);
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
        let control = Controller::new(active);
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
        Ok(replica::budget(
            stat.f_bavail,
            stat.f_frsize,
            self.tuning.reserve_bytes,
            self.tuning.staging_limit.unwrap_or(u64::MAX),
        ))
    }
    pub fn install(
        &mut self,
        s: Sample,
        copies: usize,
        space: u64,
        publish: impl FnOnce(Unit) -> io::Result<()>,
    ) -> io::Result<()> {
        let now = Instant::now();
        let interval = replica::smooth(self.interval, micros(now.duration_since(self.last)));
        let count = replica::predict(micros(self.tuning.horizon), interval);
        let current = self.control.active();
        let weight = self.tuning.recovery_weight;
        let bills = [Unit::Whole, Unit::Page, Unit::Log, Unit::Differential].map(|unit| {
            (
                unit,
                unit == current,
                s.estimate(current, unit, copies, count, self.previous),
            )
        });
        let (winner, incumbent_valid) =
            replica::select(Input(bills.into_iter()), replica::Select { space, weight });
        let (best, _) = winner.ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::StorageFull,
                "no replication layout fits the staging budget",
            )
        })?;
        let costs =
            bills.map(
                |(unit, _, (io, sync, staging_bytes, recovery_units))| ReplicationCost {
                    unit,
                    staging_bytes,
                    recovery_units,
                    score: replica::score(io, sync, recovery_units, weight),
                },
            );
        let mut trial = self.control.clone();
        let result = trial.step(
            || Some(()),
            std::convert::identity,
            |_, _| Choice {
                best,
                incumbent_valid,
                payload: (),
            },
            |p, ()| publish(p),
        );
        self.control = replica::finish(self.control.clone(), trial, result.is_ok());
        result?;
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
            candidates: costs,
        });
        Ok(())
    }
}
fn micros(d: Duration) -> u64 {
    d.as_micros().min(u64::MAX as u128) as u64
}
impl Sample {
    fn estimate(
        &self,
        active: Unit,
        unit: Unit,
        width: usize,
        count: u64,
        prev: Option<(usize, usize)>,
    ) -> replica::Bill {
        use Unit::*;
        let n = self.size as u64;
        let span = self.span as u64;
        let switch = active != unit;
        let drift = prev
            .map_or(self.span, |(start, end)| {
                end.max(self.start + self.span) - start.min(self.start)
            })
            .min(self.size) as u64;
        let (base, delta) = self.delta.unwrap_or((self.size, self.span));
        let layout = match unit {
            Whole => replica::Layout::Whole,
            Page => replica::Layout::Page,
            Log => replica::Layout::Log,
            Differential => replica::Layout::Differential,
        };
        let p = replica::Projection {
            layout,
            switch,
            n,
            w: width as u64,
            touched: self.touched as u64,
            span,
            base: base as u64,
            delta: delta as u64,
            missing: self.delta.is_none(),
            later: (delta as u64).max(drift),
        };
        replica::estimate(
            Input((0..count).map(|_| ())),
            p,
            self.depth as u64,
            self.history as u64,
        )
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
        let interval = fast.interval;
        let previous = fast.previous;
        let space = fast.plan.as_ref().unwrap().available_bytes;
        let error = fast
            .install(local(), 3, 0, |_| panic!("must not publish"))
            .unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::StorageFull);
        assert_eq!(fast.last, last);
        assert_eq!(fast.interval, interval);
        assert_eq!(fast.control.pending(), Some(Unit::Differential));
        assert_eq!(fast.plan.as_ref().unwrap().available_bytes, space);
        let err = fast
            .install(
                Sample {
                    start: 2,
                    ..local()
                },
                3,
                u64::MAX - 1,
                |unit| {
                    assert_eq!(unit, Unit::Differential);
                    Err(io::ErrorKind::StorageFull.into())
                },
            )
            .unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::StorageFull);
        assert_eq!(fast.last, last);
        assert_eq!(fast.control.active(), Unit::Whole);
        assert_eq!(fast.control.pending(), Some(Unit::Differential));
        assert_eq!(fast.control.switches(), 0);
        assert_eq!(fast.interval, interval);
        assert_eq!(fast.previous, previous);
        assert_eq!(fast.plan.as_ref().unwrap().available_bytes, space);
        Ok(())
    }
}
