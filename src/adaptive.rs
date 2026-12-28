//! Shared adaptive control. Each phase is a separately replaceable Rust
//! function. Plans and observations stay typed; no dynamic dispatch.
use crate::{
    AccessPath, AggregateWorkload, Auto, CostEstimate, IdRecord, IdRecords, JoinCosts,
    JoinStrategy, Maintained, Maintenance, Objective, QueryStats, RecordPredicate,
};
use std::{io, num::NonZeroU64};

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
            |_, _| Choice {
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
                                    |_| (),
                                    |_, _| Choice {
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
        let choose = |_, _| Choice {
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
                |target, _| {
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
