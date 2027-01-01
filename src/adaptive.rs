//! Shared adaptive control. Each phase is a separately replaceable Rust
//! function. Plans and observations stay typed; no dynamic dispatch.
use crate::{
    AccessPath, AggregateWorkload, Auto, CostEstimate, IdRecord, IdRecords, JoinCosts,
    JoinStrategy, Maintained, Maintenance, Objective, QueryStats, RecordPredicate,
};
use std::{io, num::NonZeroU64};

/// A byte-count hint, independent of the consumer's capacity and I/O policy.
/// Observations should be infallible and must not perform storage operations.
pub trait BytePredictor {
    fn predict(&self) -> u64;
    fn observe(&mut self, bytes: u64);
}

impl BytePredictor for ByteForecast {
    fn predict(&self) -> u64 {
        ByteForecast::predict(self)
    }
    fn observe(&mut self, bytes: u64) {
        ByteForecast::observe(self, bytes)
    }
}

/// Largest of the last W observations plus optional byte headroom.
/// The cold hint applies only before the first observation. Storage is
/// inline, updates are O(1), and a prediction scans at most W entries.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WindowPeak<const W: usize> {
    samples: [u64; W],
    next: usize,
    len: usize,
    cap: u64,
    cold: u64,
    headroom: u64,
}
impl<const W: usize> WindowPeak<W> {
    pub fn new(cap: u64, cold: u64, headroom: u64) -> Self {
        const {
            assert!(W > 0, "empty forecast window");
        }
        Self {
            samples: [0; W],
            next: 0,
            len: 0,
            cap,
            cold: cold.min(cap),
            headroom,
        }
    }
}
impl<const W: usize> BytePredictor for WindowPeak<W> {
    fn predict(&self) -> u64 {
        self.samples[..self.len]
            .iter()
            .max()
            .map_or(self.cold, |v| v.saturating_add(self.headroom).min(self.cap))
    }
    fn observe(&mut self, bytes: u64) {
        self.samples[self.next] = bytes;
        self.next = (self.next + 1) % W;
        self.len = (self.len + 1).min(W);
    }
}

#[test]
fn peak_matches_trailing_history() {
    fn check<const W: usize>() {
        let mut p = WindowPeak::<W>::new(100, 120, 5);
        assert_eq!(p.predict(), 100);
        let mut history = Vec::new();
        for v in [u64::MAX, 0, 9, 22, 3, 1, 2, 3, 0, 0, 0, 0, 0, 94, 95, 96] {
            history.push(v);
            p.observe(v);
            let peak = *history.iter().rev().take(W).max().unwrap();
            assert_eq!(p.predict(), peak.min(100).saturating_add(5).min(100));
        }
    }
    check::<1>();
    check::<3>();
    check::<4>();
}

/// Bounded forecast for the byte size of the next interval. A divisor of
/// one follows the latest observation. Larger divisors give the newest
/// sample weight 1/divisor. The first observation replaces the cold hint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ByteForecast {
    cap: u64,
    cold: u64,
    divisor: NonZeroU64,
    estimate: Option<u64>,
}

impl ByteForecast {
    pub fn new(cap: u64, cold: u64, divisor: NonZeroU64) -> Self {
        Self {
            cap,
            cold: cold.min(cap),
            divisor,
            estimate: None,
        }
    }

    pub fn predict(&self) -> u64 {
        self.estimate.unwrap_or(self.cold)
    }

    /// Clip before smoothing. The numerator fits u128 since the weights
    /// sum to a u64 and both observations are bounded by a u64.
    pub fn observe(&mut self, bytes: u64) {
        let sample = bytes.min(self.cap);
        self.estimate = Some(match self.estimate {
            None => sample,
            Some(old) => {
                let d = u128::from(self.divisor.get());
                ((u128::from(old) * (d - 1) + u128::from(sample)) / d) as u64
            }
        });
    }
}

#[test]
fn forecast_bounds_and_weight() {
    let mut last = ByteForecast::new(80, 100, NonZeroU64::MIN);
    assert_eq!(last.predict(), 80);
    last.observe(10);
    assert_eq!(last.predict(), 10);
    last.observe(u64::MAX);
    assert_eq!(last.predict(), 80);
    let mut avg = ByteForecast::new(80, 0, NonZeroU64::new(4).unwrap());
    avg.observe(20);
    avg.observe(100);
    assert_eq!(avg.predict(), 35);
    let mut wide = ByteForecast::new(u64::MAX, 0, NonZeroU64::MAX);
    wide.observe(u64::MAX);
    wide.observe(u64::MAX);
    assert_eq!(wide.predict(), u64::MAX);
    wide.observe(0);
    assert_eq!(wide.predict(), u64::MAX - 1);
}

/// The selector must offer an eligible best path and prefer the incumbent
/// on ties. Payload carries any domain-specific plan to the installer.
pub struct Choice<P, D> {
    pub best: P,
    pub incumbent_valid: bool,
    pub payload: D,
}

#[derive(Debug, PartialEq, Eq)]
pub enum SelectionError<E> {
    Infeasible,
    DuplicatePath,
    Migration(E),
}

#[derive(Clone, Debug)]
pub struct Controller<P> {
    active: P,
    pending: Option<P>,
    switches: u64,
    objective: Objective,
    last_limits: Option<crate::Constraints>,
    pub(crate) mode: crate::PlanningMode,
}
impl<P: Copy + Eq> Controller<P> {
    pub fn new(active: P) -> Self {
        Self {
            active,
            pending: None,
            switches: 0,
            objective: Objective::Cpu,
            last_limits: None,
            mode: Default::default(),
        }
    }
    pub fn objective(&self) -> Objective {
        self.objective
    }
    pub fn set_objective(&mut self, objective: Objective) {
        if self.objective != objective {
            self.pending = None;
            self.objective = objective;
        }
    }
    /// Supply eligible resource estimates including any migration costs.
    /// The fallback must always be eligible. The installer also runs on retention.
    pub fn step_costs<E>(
        &mut self,
        fallback: (P, CostEstimate),
        alternatives: impl IntoIterator<Item = (P, CostEstimate)>,
        migrate: impl FnOnce(P) -> Result<(), E>,
    ) -> Result<(), E> {
        let objective = self.objective;
        let mut next = self.clone();
        if next.last_limits.take().is_some() {
            next.pending = None;
        }
        next.step(
            || Some(alternatives),
            std::convert::identity,
            |others, old| {
                let (best, valid) = crate::optimization::rank(
                    std::iter::once(fallback).chain(others),
                    Some(old),
                    |c| objective.score(*c),
                )
                .expect("eligible fallback");
                Choice {
                    best,
                    incumbent_valid: valid,
                    payload: (),
                }
            },
            |p, ()| migrate(p),
        )?;
        *self = next;
        Ok(())
    }
    /// Restrict to the feasible frontier before ranking. No migration or
    /// publication on infeasibility. Pass only physically eligible paths.
    pub fn step_constrained<E>(
        &mut self,
        limits: crate::Constraints,
        paths: &[(P, CostEstimate)],
        migrate: impl FnOnce(P) -> Result<(), E>,
    ) -> Result<(), SelectionError<E>> {
        if paths
            .iter()
            .enumerate()
            .any(|(i, (p, _))| paths[..i].iter().any(|(q, _)| p == q))
        {
            return Err(SelectionError::DuplicatePath);
        }
        let (best, incumbent_valid) =
            crate::optimization::rank(limits.candidates(paths), Some(self.active), |c| {
                self.objective.score(*c)
            })
            .ok_or(SelectionError::Infeasible)?;
        let mut next = self.clone();
        if next.last_limits != Some(limits) {
            next.pending = None;
        }
        next.step(
            || Some(()),
            std::convert::identity,
            |(), _| Choice {
                best,
                incumbent_valid,
                payload: (),
            },
            |p, ()| migrate(p),
        )
        .map_err(SelectionError::Migration)?;
        next.last_limits = Some(limits);
        *self = next;
        Ok(())
    }
    pub(crate) fn set_mode(&mut self, mode: crate::PlanningMode) {
        if self.mode != mode {
            self.pending = None;
            self.mode = mode;
        }
    }
    pub fn active(&self) -> P {
        self.active
    }
    pub fn pending(&self) -> Option<P> {
        self.pending
    }
    pub fn switches(&self) -> u64 {
        self.switches
    }
    /// None means the observation window is incomplete. An invalid incumbent
    /// must be replaced immediately. Publish only after installation succeeds.
    /// Fallible installers must leave their target unchanged on error.
    pub fn step<W, F, D, E>(
        &mut self,
        observe: impl FnOnce() -> Option<W>,
        predict: impl FnOnce(W) -> F,
        select: impl FnOnce(F, P) -> Choice<P, D>,
        migrate: impl FnOnce(P, D) -> Result<(), E>,
    ) -> Result<(), E> {
        let Some(w) = observe() else { return Ok(()) };
        let Choice {
            best,
            incumbent_valid,
            payload,
        } = select(predict(w), self.active);
        use persist_collections_proof_kernel::controller::{finish, prepare};
        let previous = (self.active, self.pending, self.switches);
        let proposal = prepare(
            self.active,
            best,
            incumbent_valid,
            best != self.active,
            self.pending == Some(best),
        );
        let outcome = migrate(proposal.0, payload);
        (self.active, self.pending, self.switches) = finish(previous, proposal, outcome.is_ok());
        outcome
    }
}

/// Non-overlapping windows shared by aggregate and index maintenance.
pub(crate) struct Window {
    size: NonZeroU64,
    pub(crate) counts: AggregateWorkload,
}
impl Window {
    pub(crate) fn new(size: NonZeroU64) -> Self {
        Self {
            size,
            counts: AggregateWorkload::default(),
        }
    }
    pub(crate) fn observe(&mut self, shift: Option<bool>) -> Option<AggregateWorkload> {
        match shift {
            None => self.counts.reads += 1,
            Some(moved) => {
                self.counts.updates += 1;
                self.counts.shifts += u64::from(moved);
            }
        }
        (self.counts.reads + self.counts.updates == self.size.get())
            .then(|| std::mem::take(&mut self.counts))
    }
}

fn cheapest<P: Copy + Eq, const N: usize>(scores: [(P, Option<u64>); N], old: P) -> Choice<P, ()> {
    let (best, incumbent_valid) = crate::optimization::rank(
        scores.into_iter().filter_map(|(p, c)| Some((p, c?))),
        Some(old),
        |c| *c,
    )
    .expect("unconditional fallback");
    Choice {
        best,
        incumbent_valid,
        payload: (),
    }
}

/// One stream per recurring query shape. Smooth work estimates, never
/// capabilities. Query-local access structures are built by the executor.
struct Paths<P, const N: usize> {
    control: Controller<P>,
    previous: [Option<u64>; N],
}
impl<P: Copy + Eq, const N: usize> Paths<P, N> {
    fn new(p: P) -> Self {
        Self {
            control: Controller::new(p),
            previous: [None; N],
        }
    }
    fn set_objective(&mut self, objective: Objective) {
        if objective != self.control.objective() {
            self.previous = [None; N];
        }
        self.control.set_objective(objective);
    }
    fn decide(&mut self, estimates: [(P, Option<CostEstimate>); N]) -> P {
        let estimates = self.control.mode.filter(estimates);
        let now = estimates.map(|(p, c)| (p, c.map(|v| self.control.objective().score(v))));
        let previous = &mut self.previous;
        self.control
            .step(
                || Some(now),
                |mut scores| {
                    for ((_, score), last) in scores.iter_mut().zip(previous) {
                        let fresh = *score;
                        if let (Some(a), Some(b)) = (fresh, *last) {
                            *score = Some(a.midpoint(b));
                        }
                        *last = fresh;
                    }
                    scores
                },
                cheapest,
                |_, ()| Ok::<_, std::convert::Infallible>(()),
            )
            .unwrap();
        self.control.active()
    }
}

pub struct AdaptiveSearch(Paths<AccessPath, 3>);
pub struct AdaptiveJoin(Paths<JoinStrategy, 4>);
impl Auto {
    pub fn adaptive_search(self) -> AdaptiveSearch {
        AdaptiveSearch(Paths::new(AccessPath::FullScan))
    }
    pub fn adaptive_join(self) -> AdaptiveJoin {
        AdaptiveJoin(Paths::new(JoinStrategy::NestedLoop))
    }
    pub fn adaptive_index(self, rows: IdRecords, size: NonZeroU64) -> AdaptiveIndex {
        AdaptiveIndex {
            data: Maintained::new(rows, Maintenance::Immediate),
            window: Window::new(size),
            control: Controller::new(Maintenance::Immediate),
            search: self.adaptive_search(),
        }
    }
}
impl AdaptiveSearch {
    pub fn set_mode(&mut self, mode: crate::PlanningMode) {
        if self.0.control.mode != mode {
            self.0.previous.fill(None);
        }
        self.0.control.set_mode(mode);
    }
    pub fn set_objective(&mut self, o: Objective) {
        self.0.set_objective(o);
    }
    pub fn controller(&self) -> &Controller<AccessPath> {
        &self.0.control
    }
    pub fn plan<C: QueryStats, T: AsRef<str>>(
        &mut self,
        c: &C,
        p: &RecordPredicate<T>,
    ) -> AccessPath {
        use AccessPath::*;
        let q = Auto.explain(c, p);
        let seek = persist_collections_proof_kernel::planner::seek_cost(q.entries);
        let buffer = if C::BUFFERS_RANGE {
            q.estimated_candidates.saturating_mul(2)
        } else {
            0
        };
        self.0.decide([
            (
                FullScan,
                Some(CostEstimate::memory(q.scan_work, 0, q.scan_work)),
            ),
            (
                OrderedRange,
                q.range_work
                    .map(|w| CostEstimate::memory(w, buffer, w.saturating_add(seek))),
            ),
            (
                HashLookup,
                q.hash_work
                    .map(|w| CostEstimate::memory(w, 0, w.saturating_add(1))),
            ),
        ])
    }
}
impl<'s, C: QueryStats, T: AsRef<str>> crate::SearchStrategy<C, T> for &'s mut AdaptiveSearch {
    fn candidates<'a>(
        self,
        c: &'a C,
        p: &RecordPredicate<T>,
    ) -> impl Iterator<Item = (u64, &'a C::Item)> + use<'s, 'a, C, T> {
        self.plan(c, p).candidates(c, p)
    }
}
impl AdaptiveJoin {
    pub fn set_mode(&mut self, mode: crate::PlanningMode) {
        if self.0.control.mode != mode {
            self.0.previous.fill(None);
        }
        self.0.control.set_mode(mode);
    }
    pub fn set_objective(&mut self, o: Objective) {
        self.0.set_objective(o);
    }
    pub fn controller(&self) -> &Controller<JoinStrategy> {
        &self.0.control
    }
    pub(crate) fn decide(&mut self, q: &JoinCosts) -> JoinStrategy {
        use JoinStrategy::*;
        // Startup plus the first left-row probe, including eager buffers.
        let pair = q.left.saturating_mul(2);
        let estimate = |resources: crate::CostVector, slots: u64, delay: u64| {
            let mut c = CostEstimate::memory(resources.work_units, slots, delay);
            c.resources = c.resources.saturating_add(crate::CostVector {
                work_units: 0,
                ..resources
            });
            c
        };
        self.0.decide([
            (
                NestedLoop,
                Some(estimate(q.nested, 0, q.right.min(q.nested.work_units))),
            ),
            (
                Merge,
                q.merge
                    .map(|x| estimate(x, pair, q.left.saturating_add(q.right))),
            ),
            (
                Index,
                q.index.map(|x| {
                    estimate(
                        x,
                        pair,
                        q.left.saturating_mul(
                            1 + persist_collections_proof_kernel::planner::seek_cost(q.right),
                        ),
                    )
                }),
            ),
            (
                Hash,
                q.hash.map(|x| {
                    estimate(
                        x,
                        pair.saturating_add(q.right.saturating_mul(3)),
                        q.left.saturating_add(q.right),
                    )
                }),
            ),
        ])
    }
}

/// Owns the source so no edit can bypass observation or index maintenance.
pub struct AdaptiveIndex {
    data: Maintained<IdRecords>,
    window: Window,
    control: Controller<Maintenance>,
    search: AdaptiveSearch,
}
impl AdaptiveIndex {
    pub fn set_mode(&mut self, mode: crate::PlanningMode) {
        self.control.set_mode(mode);
        self.search.set_mode(mode);
    }
    /// Apply the objective to both maintenance and the embedded search stream.
    pub fn set_objective(&mut self, o: Objective) {
        self.control.set_objective(o);
        self.search.set_objective(o);
    }
    pub fn controller(&self) -> &Controller<Maintenance> {
        &self.control
    }
    pub fn search(&self) -> &Controller<AccessPath> {
        self.search.controller()
    }
    pub fn data(&self) -> &Maintained<IdRecords> {
        &self.data
    }
    pub fn insert(&mut self, text: String) -> io::Result<u64> {
        let id = self.data.insert(text)?;
        self.review(true);
        Ok(id)
    }
    pub fn delete(&mut self, id: u64) -> io::Result<()> {
        self.data.delete(id)?;
        self.review(true);
        Ok(())
    }
    pub fn restrict<T: AsRef<str>>(&mut self, p: RecordPredicate<T>) -> Vec<(u64, &IdRecord)> {
        self.review(false);
        crate::restrict(&self.data, p.using(&mut self.search)).collect()
    }
    fn review(&mut self, write: bool) {
        use Maintenance::*;
        let data = &mut self.data;
        let n = data.entry_count() as u64;
        let dirty = data.pending_count() as u64;
        let mode = self.control.mode;
        let objective = self.control.objective();
        self.control
            .step(
                || self.window.observe(write.then_some(false)),
                std::convert::identity,
                |w, old| {
                    let u = w.updates;
                    let seek = 1 + persist_collections_proof_kernel::planner::seek_cost(n);
                    let flush = dirty.saturating_mul(seek);
                    let cost = |p, work: u64| {
                        let migration = if old == p { 0 } else { flush };
                        let (slots, delay) = match p {
                            Immediate => (0, seek.saturating_add(1)),
                            Deferred => (
                                dirty.saturating_add(u).saturating_mul(2),
                                if w.reads > 0 && (dirty > 0 || u > 0) {
                                    n
                                } else {
                                    1
                                },
                            ),
                            Rebuild => (n.saturating_mul(2), n.max(1)),
                        };
                        Some(CostEstimate::memory(
                            work.saturating_add(migration),
                            slots,
                            delay.min(work).saturating_add(migration),
                        ))
                    };
                    let deferred = u.saturating_add(if dirty > 0 || u > 0 {
                        w.reads.saturating_mul(n)
                    } else {
                        0
                    });
                    cheapest(
                        mode.filter([
                            (
                                Immediate,
                                cost(Immediate, u.saturating_mul(seek.saturating_add(1))),
                            ),
                            (Deferred, cost(Deferred, deferred)),
                            (Rebuild, cost(Rebuild, u.saturating_mul(n.max(1)))),
                        ])
                        .map(|(p, c)| (p, c.map(|x| objective.score(x)))),
                        old,
                    )
                },
                |next, ()| {
                    data.set_policy(next);
                    Ok::<_, std::convert::Infallible>(())
                },
            )
            .unwrap();
    }
}

#[cfg(test)]
mod controller_transition_tests {
    use super::*;
    #[test]
    fn transition_matrix() {
        for active in 0..3 {
            for pending in [None, Some(0), Some(1), Some(2)] {
                for best in 0..3 {
                    for valid in [false, true] {
                        for count in [0, u64::MAX - 1, u64::MAX] {
                            for success in [true, false] {
                                let mut c = Controller::new(active);
                                c.pending = pending;
                                c.switches = count;
                                let hold = valid && best != active && pending != Some(best);
                                let target = if hold { active } else { best };
                                let mut calls = 0;
                                let outcome = c.step(
                                    || Some(()),
                                    |()| (),
                                    |(), _| Choice {
                                        best,
                                        incumbent_valid: valid,
                                        payload: 17,
                                    },
                                    |chosen, payload| {
                                        assert_eq!((chosen, payload), (target, 17));
                                        calls += 1;
                                        if success { Ok(()) } else { Err(42) }
                                    },
                                );
                                assert_eq!(calls, 1);
                                let expected = if success {
                                    (
                                        target,
                                        hold.then_some(best),
                                        count.saturating_add(u64::from(target != active)),
                                    )
                                } else {
                                    (active, pending, count)
                                };
                                assert_eq!((c.active(), c.pending(), c.switches()), expected);
                                assert_eq!(outcome, if success { Ok(()) } else { Err(42) });
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn confirmed_retry_survives_failure_and_empty_window() {
        let mut c = Controller::new(0);
        let choose = |(), _| Choice {
            best: 1,
            incumbent_valid: true,
            payload: (),
        };
        let mut apply = |sample, success| {
            let mut attempted = None;
            let outcome = c.step(
                || sample,
                |x| x,
                choose,
                |target, ()| {
                    attempted = Some(target);
                    if success { Ok(()) } else { Err(()) }
                },
            );
            (attempted, outcome, c.active(), c.pending(), c.switches())
        };
        assert_eq!(apply(Some(()), true), (Some(0), Ok(()), 0, Some(1), 0));
        assert_eq!(apply(Some(()), false), (Some(1), Err(()), 0, Some(1), 0));
        assert_eq!(apply(None, false), (None, Ok(()), 0, Some(1), 0));
        assert_eq!(apply(Some(()), true), (Some(1), Ok(()), 1, None, 1));
    }
}

/// Sample adjacent unhinted/hinted batches, alternating their order each
/// period. Use one controller per comparable stream of pinned reads.
/// Probe batches execute real requests. No cache residency oracle is needed.
#[derive(Debug, Clone)]
pub struct PairedLatency {
    controller: Controller<bool>,
    period: u64,
    position: u64,
    reverse: bool,
    first: Option<u64>,
    switch_ns_per_key: u64,
}
/// Compatibility name for callers comparing reads with and without prefetch.
pub type AdaptivePrefetch = PairedLatency;

impl PairedLatency {
    /// Each period needs two probes and at least one exploitation batch.
    pub fn new(initial: bool, period: u64, switch_ns_per_key: u64) -> Option<Self> {
        if period < 3 {
            return None;
        }
        let mut controller = Controller::new(initial);
        controller.set_objective(Objective::Latency);
        Some(Self {
            controller,
            period,
            position: 0,
            reverse: false,
            first: None,
            switch_ns_per_key,
        })
    }
    pub fn active(&self) -> bool {
        self.controller.active()
    }
    /// Reset after a workload change, discarding partial pairs.
    pub fn restart(&mut self) {
        *self = Self::new(false, self.period, self.switch_ns_per_key).expect("valid period");
    }
    /// Whether to call ReadSession::prefetch_keys before the next batch.
    pub fn should_hint(&self) -> bool {
        self.use_alternative()
    }
    /// Select the next probe or the incumbent between probes.
    pub fn use_alternative(&self) -> bool {
        match self.position {
            0 => self.reverse,
            1 => !self.reverse,
            _ => self.active(),
        }
    }
    /// Include hint cost. Report each completed, nonempty batch once.
    pub fn observe(&mut self, keys: std::num::NonZeroUsize, elapsed: std::time::Duration) {
        let cost = u64::try_from(elapsed.as_nanos() / keys.get() as u128).unwrap_or(u64::MAX);
        if self.position == 0 {
            self.first = Some(cost);
        }
        if self.position == 1 {
            let first = self.first.take().expect("first probe");
            let (plain, hinted) = if self.reverse {
                (cost, first)
            } else {
                (first, cost)
            };
            let current = self.active();
            let estimate = |plan, ns: u64| CostEstimate {
                latency_units: ns.saturating_add(if plan == current {
                    0
                } else {
                    self.switch_ns_per_key
                }),
                ..Default::default()
            };
            self.controller
                .step_costs(
                    (false, estimate(false, plain)),
                    [(true, estimate(true, hinted))],
                    |_| Ok::<_, std::convert::Infallible>(()),
                )
                .unwrap();
        }
        self.position += 1;
        if self.position == self.period {
            self.position = 0;
            self.reverse = !self.reverse;
        }
    }
}

#[test]
fn paired_prefetch_tracks_inversions() {
    assert!(AdaptivePrefetch::new(true, 2, 0).is_none());
    let mut c = AdaptivePrefetch::new(false, 4, 5).unwrap();
    for (best, delta, expected) in [(true, 4, false), (true, 10, true), (false, 10, false)] {
        for _ in 0..8 {
            let nanos = if c.should_hint() == best {
                100
            } else {
                100 + delta
            };
            c.observe(
                std::num::NonZeroUsize::MIN,
                std::time::Duration::from_nanos(nanos),
            );
        }
        assert_eq!(c.active(), expected);
    }
}

/// Per-thread evidence for paired reads. Silence is a heuristic, never a
/// guarantee of residency. Use one instance per stream of comparable batches.
#[cfg(target_os = "linux")]
pub struct ReadHeat {
    required: std::num::NonZeroUsize,
    quiet: usize,
    pub(crate) controller: PairedLatency,
}

#[cfg(target_os = "linux")]
impl ReadHeat {
    /// Require this many consecutive completed batches without attributed I/O.
    pub fn new(
        required: std::num::NonZeroUsize,
        period: u64,
        switch_ns_per_key: u64,
    ) -> Option<Self> {
        Some(Self {
            required,
            quiet: 0,
            controller: PairedLatency::new(false, period, switch_ns_per_key)?,
        })
    }
    pub fn warm(&self) -> bool {
        self.quiet >= self.required.get()
    }
    /// Discard observations after a stream or working-set change.
    pub fn reset(&mut self) {
        self.quiet = 0;
        self.controller.restart();
    }
    /// Linux thread-local storage input bytes and major faults. Missing procfs
    /// or an unparseable thread name makes the observation unavailable.
    pub fn sample() -> Option<(u64, u64)> {
        let io = std::fs::read_to_string("/proc/thread-self/io").ok()?;
        let bytes = io
            .lines()
            .find_map(|s| s.strip_prefix("read_bytes:"))?
            .trim()
            .parse()
            .ok()?;
        let stat = std::fs::read_to_string("/proc/thread-self/stat").ok()?;
        // comm may itself contain spaces and ')'. Field 3 follows the last ')'.
        let faults = stat
            .rsplit_once(')')?
            .1
            .split_ascii_whitespace()
            .nth(9)?
            .parse()
            .ok()?;
        Some((bytes, faults))
    }
    #[cfg(any(test, all(feature = "postcard", feature = "mmap")))]
    pub(crate) fn complete(&mut self, before: Option<(u64, u64)>, after: Option<(u64, u64)>) {
        if before.is_some() && before == after {
            self.quiet = self.quiet.saturating_add(1);
        } else {
            self.reset();
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn heat_requires_consecutive_complete_observations() {
    let mut heat = ReadHeat::new(2.try_into().unwrap(), 4, 0).unwrap();
    let x = Some((100, 9));
    for y in [None, Some((100, 10)), Some((101, 9)), Some((0, 0))] {
        assert!(!heat.warm());
        heat.complete(x, x);
        assert!(!heat.warm());
        heat.complete(x, x);
        assert!(heat.warm());
        heat.complete(x, y);
        assert!(!heat.warm());
    }
    heat.complete(None, None);
    heat.complete(x, x);
    assert!(!heat.warm());
    heat.reset();
    heat.complete(x, x);
    assert!(!heat.warm());
}
