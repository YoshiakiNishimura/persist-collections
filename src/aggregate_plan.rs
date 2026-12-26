//! Costed aggregate maintenance for positional collections.
use crate::{
    Aggregation, AggregationTree, Auto, Collection, CollectionShape, CostVector, DeltaSource,
    Length, Maximum, Minimum, VecChange, ViaMonoid,
    logical::typed::laws::{Concat, Mapping, Monoid, OrderPolicy, WrappingSum},
};
use persist_collections_proof_kernel::planner::seek_cost;
use std::{io, sync::Arc};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AggregateStrategy {
    Full,
    Delta,
    Tree,
}

/// Counts over the same forecast window. Shifts are a subset of updates.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AggregateWorkload {
    pub reads: u64,
    pub updates: u64,
    pub shifts: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AggregatePlan {
    pub entries: usize,
    pub workload: AggregateWorkload,
    pub full: CostVector,
    pub delta: Option<CostVector>,
    pub tree: CostVector,
    pub strategy: AggregateStrategy,
}

mod sealed {
    pub trait Input {}
    impl<T> Input for Vec<T> {}
    impl<T, const N: usize> Input for [T; N] {}
    pub trait Spec<T> {}
}

/// Both supported input families have a stable traversal order.
pub trait AggregateInput: sealed::Input + CollectionShape + IntoIterator {
    fn entries_len(&self) -> usize;
}
impl<T> AggregateInput for Vec<T> {
    fn entries_len(&self) -> usize {
        self.len()
    }
}
impl<T, const N: usize> AggregateInput for [T; N] {
    fn entries_len(&self) -> usize {
        N
    }
}

/// Sealed capability for inverse updates. The tree only requires the
/// ordered monoid contract of Aggregation.
pub trait AggregateSpec<T>: sealed::Spec<T> + Aggregation<T> + Clone {
    fn full(&self, rows: &[T]) -> Self::Summary;
    #[doc(hidden)]
    fn delta_allowed(&self) -> bool {
        false
    }
    #[doc(hidden)]
    fn next_total(&self, _: &Vec<T>, _: &Self::Summary, _: &VecChange<T>) -> Option<Self::Summary> {
        None
    }
}

impl<T: Ord + Clone> sealed::Spec<T> for Minimum {}
impl<T: Ord + Clone> AggregateSpec<T> for Minimum {
    fn full(&self, rows: &[T]) -> Option<T> {
        rows.iter().min().cloned()
    }
}
impl<T: Ord + Clone> sealed::Spec<T> for Maximum {}
impl<T: Ord + Clone> AggregateSpec<T> for Maximum {
    fn full(&self, rows: &[T]) -> Option<T> {
        rows.iter().rev().max().cloned()
    }
}
impl sealed::Spec<String> for Concat {}
impl AggregateSpec<String> for Concat {
    fn full(&self, rows: &[String]) -> crate::Rope {
        self.lift(&Arc::new(rows.concat()))
    }
}
impl<T: Clone, O: Monoid<T> + Clone> sealed::Spec<T> for ViaMonoid<O> {}
impl<T: Clone, O: Monoid<T> + Clone> AggregateSpec<T> for ViaMonoid<O> {
    fn delta_allowed(&self) -> bool {
        O::Order::COMMUTATIVE && O::inverse().is_some()
    }
    fn next_total(&self, rows: &Vec<T>, total: &T, c: &VecChange<T>) -> Option<T> {
        let undo = O::inverse()?;
        let (old, new) = rows.delta(c);
        let mut next = total.clone();
        if let Some(x) = old {
            next = O::combine(next, undo(x.clone()));
        }
        if let Some(x) = new {
            next = O::combine(next, x.clone());
        }
        Some(next)
    }
    fn full(&self, rows: &[T]) -> T {
        rows.iter().cloned().fold(O::identity(), O::combine)
    }
}

/// Sum of per-occurrence contributions. Only a certified map into
/// WrappingSum can enable subtraction of an old contribution.
#[derive(Clone)]
pub struct MappedSum<F>(pub F);
impl<T: Clone, F: Mapping<T, Output = u64>> Aggregation<T> for MappedSum<F> {
    type Summary = u64;
    fn empty(&self) -> u64 {
        0
    }
    fn lift(&self, x: &Arc<T>) -> u64 {
        self.0.apply_ref(x)
    }
    fn combine(&self, l: &u64, r: &u64) -> u64 {
        l.wrapping_add(*r)
    }
}
impl<T: Clone, F: Mapping<T, Output = u64> + Clone> sealed::Spec<T> for MappedSum<F> {}
impl<T: Clone, F: Mapping<T, Output = u64> + Clone> AggregateSpec<T> for MappedSum<F> {
    fn full(&self, rows: &[T]) -> u64 {
        rows.iter()
            .fold(0u64, |a, x| a.wrapping_add(self.0.apply_ref(x)))
    }
    fn delta_allowed(&self) -> bool {
        F::homomorphism().is_some_and(|h| h.target_is::<WrappingSum>())
    }
    fn next_total(&self, rows: &Vec<T>, total: &u64, c: &VecChange<T>) -> Option<u64> {
        Some(crate::incremental::staged_total(rows, &self.0, *total, c))
    }
}

fn estimate(
    n: usize,
    fixed: bool,
    delta: bool,
    w: AggregateWorkload,
    current: Option<AggregateStrategy>,
    objective: crate::Objective,
    mode: crate::PlanningMode,
) -> (AggregatePlan, bool) {
    use AggregateStrategy::*;
    let work = |work_units| CostVector {
        work_units,
        ..Default::default()
    };
    let count = n as u64;
    let shifts = if fixed { 0 } else { w.shifts.min(w.updates) };
    let edits = w.updates.saturating_add(shifts.saturating_mul(count / 2));
    // Keeping a live representation pays no startup. Changing one copies
    // the ordered rows once, then builds the destination summary.
    let setup = |target, build: u64| match current {
        Some(old) if old == target => 0,
        Some(_) => count.saturating_add(build),
        None => build,
    };
    let mut full = work(
        setup(Full, 0)
            .saturating_add(edits)
            .saturating_add(w.reads.saturating_mul(count.max(1))),
    );
    let mut delta = delta.then(|| {
        work(
            setup(Delta, count)
                .saturating_add(edits)
                .saturating_add(w.updates.saturating_mul(2))
                .saturating_add(w.reads),
        )
    });
    let mut tree = work(
        setup(Tree, count.saturating_mul(2))
            .saturating_add(w.updates.saturating_mul(1 + seek_cost(count)))
            .saturating_add(w.reads),
    );
    let events = w.reads.saturating_add(w.updates).max(1);
    let score = |path, c: &mut CostVector, slots: u64, read: u64, update: u64, build: u64| {
        c.peak_memory_bytes = slots.saturating_mul(8);
        let critical =
            if w.reads > 0 { read } else { 0 }.max(if w.updates > 0 { update } else { 0 });
        let latency_units = critical.saturating_add(setup(path, build).div_ceil(events));
        (
            path,
            Some(crate::CostEstimate {
                resources: *c,
                latency_units,
            }),
        )
    };
    let shift = if shifts > 0 { count / 2 } else { 0 }.saturating_add(1);
    let paths = mode.filter([
        score(Full, &mut full, 0, count.max(1), shift, 0),
        delta
            .as_mut()
            .map(|c| score(Delta, c, 1, 1, shift.saturating_add(2), count))
            .unwrap_or((Delta, None)),
        score(
            Tree,
            &mut tree,
            count.saturating_mul(4),
            1,
            1 + seek_cost(count),
            count.saturating_mul(2),
        ),
    ]);
    let valid = paths
        .iter()
        .any(|(p, c)| Some(*p) == current && c.is_some());
    let strategy = paths
        .into_iter()
        .filter_map(|(p, c)| Some((p, objective.score(c?))))
        .min_by_key(|p| (p.1, current != Some(p.0)))
        .unwrap()
        .0;
    (
        AggregatePlan {
            entries: n,
            workload: w,
            full,
            delta,
            tree,
            strategy,
        },
        valid,
    )
}

enum Storage<T, O: Aggregation<T>> {
    Full(Vec<T>),
    Delta(Vec<T>, O::Summary),
    Tree(AggregationTree<T, O>),
}

/// Owns the selected representation. A fixed-length source allows only replacement.
pub struct AggregateView<T, O: AggregateSpec<T>> {
    storage: Storage<T, O>,
    op: O,
    fixed: bool,
    plan: AggregatePlan,
}

impl Auto {
    pub fn explain_aggregate<C: AggregateInput, O: AggregateSpec<C::Item>>(
        self,
        source: &C,
        op: &O,
        w: AggregateWorkload,
    ) -> AggregatePlan {
        estimate(
            source.entries_len(),
            matches!(C::SHAPE.length, Length::Fixed(_)),
            op.delta_allowed(),
            w,
            None,
            crate::Objective::Cpu,
            crate::PlanningMode::Scalar,
        )
        .0
    }
    pub fn aggregate<C: AggregateInput<Item: Clone>, O: AggregateSpec<C::Item>>(
        self,
        source: C,
        op: O,
        w: AggregateWorkload,
    ) -> AggregateView<C::Item, O> {
        let plan = self.explain_aggregate(&source, &op, w);
        AggregateView::build(
            source.into_iter().collect(),
            op,
            matches!(C::SHAPE.length, Length::Fixed(_)),
            plan,
        )
    }
    pub fn aggregate_with<C: AggregateInput<Item: Clone>, O: AggregateSpec<C::Item>>(
        self,
        source: C,
        op: O,
        strategy: AggregateStrategy,
    ) -> io::Result<AggregateView<C::Item, O>> {
        let mut plan = self.explain_aggregate(&source, &op, AggregateWorkload::default());
        if strategy == AggregateStrategy::Delta && plan.delta.is_none() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "delta requires a certified commutative inverse update",
            ));
        }
        plan.strategy = strategy;
        Ok(AggregateView::build(
            source.into_iter().collect(),
            op,
            matches!(C::SHAPE.length, Length::Fixed(_)),
            plan,
        ))
    }
}
impl<T: Clone, O: AggregateSpec<T>> AggregateView<T, O> {
    fn build(rows: Vec<T>, op: O, fixed: bool, plan: AggregatePlan) -> Self {
        let storage = match plan.strategy {
            AggregateStrategy::Full => Storage::Full(rows),
            AggregateStrategy::Delta => {
                let total = op.full(&rows);
                Storage::Delta(rows, total)
            }
            AggregateStrategy::Tree => Storage::Tree(AggregationTree::new(rows, op.clone())),
        };
        Self {
            storage,
            op,
            fixed,
            plan,
        }
    }
    /// Estimates and cardinality at the last planning point.
    pub fn plan(&self) -> &AggregatePlan {
        &self.plan
    }
    pub fn len(&self) -> usize {
        match &self.storage {
            Storage::Full(v) | Storage::Delta(v, _) => v.len(),
            Storage::Tree(t) => t.len(),
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn total(&self) -> O::Summary {
        match &self.storage {
            Storage::Full(v) => self.op.full(v),
            Storage::Delta(_, total) => total.clone(),
            Storage::Tree(t) => t.total(),
        }
    }
    pub fn insert(&mut self, at: usize, value: T) -> io::Result<()> {
        self.apply(VecChange::Insert { at, value })
    }
    pub fn delete(&mut self, at: usize) -> io::Result<()> {
        self.apply(VecChange::Remove { at })
    }
    pub fn replace(&mut self, at: usize, value: T) -> io::Result<()> {
        self.apply(VecChange::Replace { at, value })
    }
    pub fn apply(&mut self, c: VecChange<T>) -> io::Result<()> {
        if self.fixed && !matches!(c, VecChange::Replace { .. }) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "fixed-length collection",
            ));
        }
        match &mut self.storage {
            Storage::Full(v) => v.apply(c),
            Storage::Delta(v, total) => {
                let next = self.op.next_total(v, total, &c).expect("certified inverse");
                v.apply(c)?;
                *total = next;
                Ok(())
            }
            Storage::Tree(t) => t.apply(c),
        }
    }
    /// Reconsider a changed workload at the current cardinality. Rebuild
    /// only on a strategy change, before replacing the old representation.
    pub fn replan(&mut self, w: AggregateWorkload) {
        let next = estimate(
            self.len(),
            self.fixed,
            self.op.delta_allowed(),
            w,
            None,
            crate::Objective::Cpu,
            crate::PlanningMode::Scalar,
        )
        .0;
        self.install(next);
    }
    fn install(&mut self, next: AggregatePlan) {
        if next.strategy == self.plan.strategy {
            self.plan = next;
            return;
        }
        let rows = match &self.storage {
            Storage::Full(v) | Storage::Delta(v, _) => v.clone(),
            Storage::Tree(t) => t.entries().map(|(_, x)| x.clone()).collect(),
        };
        *self = Self::build(rows, self.op.clone(), self.fixed, next);
    }
}

/// Counts successful operations in disjoint windows. A read may migrate
/// the view after computing its answer, so it requires exclusive access.
pub struct AdaptiveAggregate<T, O: AggregateSpec<T>> {
    view: AggregateView<T, O>,
    window: crate::adaptive::Window,
    control: crate::adaptive::Controller<AggregateStrategy>,
}

impl Auto {
    /// Start with Full and use the last window to forecast the next.
    pub fn adaptive_aggregate<C: AggregateInput<Item: Clone>, O: AggregateSpec<C::Item>>(
        self,
        source: C,
        op: O,
        window: std::num::NonZeroU64,
    ) -> AdaptiveAggregate<C::Item, O> {
        AdaptiveAggregate {
            view: self.aggregate(source, op, AggregateWorkload::default()),
            window: crate::adaptive::Window::new(window),
            control: crate::adaptive::Controller::new(AggregateStrategy::Full),
        }
    }
}

impl<T: Clone, O: AggregateSpec<T>> AdaptiveAggregate<T, O> {
    pub fn set_mode(&mut self, mode: crate::PlanningMode) {
        self.control.set_mode(mode);
    }
    pub fn set_objective(&mut self, o: crate::Objective) {
        self.control.set_objective(o);
    }
    pub fn objective(&self) -> crate::Objective {
        self.control.objective()
    }
    /// Last completed window's scores (including migration) and active strategy.
    /// Before the first window this is the initial plan.
    pub fn plan(&self) -> &AggregatePlan {
        self.view.plan()
    }
    pub fn observed(&self) -> AggregateWorkload {
        self.window.counts
    }
    pub fn pending(&self) -> Option<AggregateStrategy> {
        self.control.pending()
    }
    pub fn switches(&self) -> u64 {
        self.control.switches()
    }
    pub fn len(&self) -> usize {
        self.view.len()
    }
    pub fn is_empty(&self) -> bool {
        self.view.is_empty()
    }
    pub fn total(&mut self) -> O::Summary {
        let result = self.view.total();
        self.review(None);
        result
    }
    pub fn insert(&mut self, at: usize, value: T) -> io::Result<()> {
        self.apply(VecChange::Insert { at, value })
    }
    pub fn delete(&mut self, at: usize) -> io::Result<()> {
        self.apply(VecChange::Remove { at })
    }
    pub fn replace(&mut self, at: usize, value: T) -> io::Result<()> {
        self.apply(VecChange::Replace { at, value })
    }
    pub fn apply(&mut self, c: VecChange<T>) -> io::Result<()> {
        let shift = match &c {
            VecChange::Insert { at, .. } => *at < self.len(),
            VecChange::Remove { at } => *at < self.len().saturating_sub(1),
            _ => false,
        };
        self.view.apply(c)?;
        self.review(Some(shift));
        Ok(())
    }
    fn review(&mut self, edit: Option<bool>) {
        let objective = self.control.objective();
        let mode = self.control.mode;
        let view = &mut self.view;
        let args = (view.len(), view.fixed, view.op.delta_allowed());
        self.control
            .step(
                || self.window.observe(edit),
                std::convert::identity,
                |w, old| {
                    let (plan, incumbent_valid) =
                        estimate(args.0, args.1, args.2, w, Some(old), objective, mode);
                    crate::adaptive::Choice {
                        best: plan.strategy,
                        incumbent_valid,
                        payload: plan,
                    }
                },
                |active, mut plan| {
                    plan.strategy = active;
                    view.install(plan);
                    Ok::<_, std::convert::Infallible>(())
                },
            )
            .unwrap();
    }
}
