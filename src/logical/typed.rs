//! Generic ordered algebra. Plans own their operators and may borrow input
//! collections. Use deterministic, total callbacks with no observable effects:
//! optimized pipelines interleave operators instead of buffering each stage.
//! Keys must obey the ordinary equality, ordering and hashing laws.
pub mod attributes;
mod keys;
use keys::sealed::Ordered as _;
pub use keys::{AscendingKeys, UniqueKeys, ascending_pairs};
mod fallible;
pub use fallible::{
    OrderedRows, ScanEstimate, TryExpression, TryPlan, try_scan, try_scan_with_window,
};
pub mod modal;
pub mod recursion;
pub use recursion::{mu, nu};
mod dependency;
pub mod graph;
pub use dependency::{Combine, JoinOps};
pub mod laws;
use super::Optimizable;
use crate::rewrite::{Order, PredicateCost};
use crate::{Collection, JoinCosts, JoinStrategy, JoinTable, OrderedAddresses};
use graph::{Action, Builder, Kind};
use std::{hash::Hash, ops::RangeBounds};

/// Execution evidence in postorder. Equality-only joins have no cost alternatives.
#[derive(Default, Debug)]
pub struct Report {
    pub joins: Vec<(JoinStrategy, Option<JoinCosts>)>,
    pub fused_stages: usize,
    pub rewrites: Vec<laws::Rewrite>,
    pub map_folds: Vec<laws::MapFoldDecision>,
}

#[doc(hidden)]
pub struct Execution {
    optimized: bool,
    script: Option<std::vec::IntoIter<Action>>,
    report: Report,
}

impl Execution {
    fn action(&mut self) -> Option<Action> {
        self.script.as_mut().map(|s| s.next().expect("typed node"))
    }
}

/// Each node has a concrete output type. Operators are statically dispatched.
pub trait Expression {
    type Item;
    #[doc(hidden)]
    fn describe(&self, b: &mut Builder) -> usize {
        b.add(Kind::Source, self.properties(), vec![])
    }
    /// A cursor is optional. Nodes with materialization or execution effects
    /// keep their existing interpreter path.
    #[doc(hidden)]
    fn pull(&self) -> Option<impl Iterator<Item = Self::Item>> {
        None::<std::iter::Empty<Self::Item>>
    }
    /// Key evidence is narrower than order or uniqueness of whole rows.
    #[doc(hidden)]
    fn strict_keys(&self) -> bool {
        false
    }
    fn properties(&self) -> laws::Properties {
        keys::row_facts(self.strict_keys())
    }
    #[doc(hidden)]
    fn visit_where(
        &self,
        run: &mut Execution,
        p: impl Fn(&Self::Item) -> bool,
        _cost: Option<PredicateCost>,
        mut emit: impl FnMut(Self::Item),
    ) where
        Self: Sized,
    {
        stage(self, run, |x| {
            if p(&x) {
                emit(x)
            }
        })
    }
    #[doc(hidden)]
    fn fold_into<A>(&self, run: &mut Execution, init: A, step: impl Fn(A, Self::Item) -> A) -> A
    where
        Self: Sized,
    {
        fold_stage(self, run, init, step)
    }
    #[doc(hidden)]
    fn try_reduce<O: laws::Monoid<Self::Item>>(&self, _: &mut Execution) -> Option<Self::Item> {
        None
    }
    #[doc(hidden)]
    fn try_map<F: laws::Mapping<Self::Item>>(&self, _: &F, _: &mut Execution) -> Option<F::Output> {
        None
    }
    #[doc(hidden)]
    fn visit(&self, run: &mut Execution, emit: impl FnMut(Self::Item));
}

pub struct Plan<E>(E);
pub struct Prepared<'a, E>(&'a Plan<E>);

fn collect<E: Expression>(e: &E, run: &mut Execution) -> Vec<E::Item> {
    let mut rows = Vec::new();
    e.visit(run, |x| rows.push(x));
    rows
}

// A reference stage sees all its input before processing. The optimized
// interpreter threads one consumer through the entire unary pipeline.
fn stage<E: Expression>(e: &E, run: &mut Execution, emit: impl FnMut(E::Item)) {
    if run.optimized {
        run.report.fused_stages += 1;
        e.visit(run, emit)
    } else {
        collect(e, run).into_iter().for_each(emit)
    }
}

impl<E: Expression> Optimizable for Plan<E> {
    type Prepared<'a>
        = Prepared<'a, E>
    where
        E: 'a;
    fn prepare(&self) -> Prepared<'_, E> {
        Prepared(self)
    }
}
impl<E: Expression> Prepared<'_, E> {
    pub fn execute(&self) -> Vec<E::Item> {
        self.execute_with_trace().0
    }
    pub fn execute_with_trace(&self) -> (Vec<E::Item>, Report) {
        let mut run = Execution {
            optimized: true,
            script: None,
            report: Report::default(),
        };
        (collect(&self.0.0, &mut run), run.report)
    }
}

struct Source<F>(F);
impl<I: IntoIterator, F: Fn() -> I> Expression for Source<F> {
    type Item = I::Item;
    fn visit(&self, _: &mut Execution, emit: impl FnMut(Self::Item)) {
        (self.0)().into_iter().for_each(emit)
    }
}

/// Traverse the addresses and borrowed values guaranteed by Collection.
pub fn scan<C: Collection>(
    c: &C,
) -> Plan<impl Expression<Item = (C::Address, &C::Item)> + UniqueKeys> {
    keys::addresses(c, move || c.entries())
}

/// Available only for collections with ordered addresses.
pub fn range<C: OrderedAddresses, R: RangeBounds<C::Address> + Clone>(
    c: &C,
    bounds: R,
) -> Plan<impl Expression<Item = (C::Address, &C::Item)> + UniqueKeys> {
    keys::addresses(c, move || c.entries_in(bounds.clone()))
}

/// Borrow arbitrary rows, including heterogeneous tuples and non-Clone payloads.
pub fn rows<T>(xs: &[T]) -> Plan<impl Expression<Item = &T>> {
    Plan(Source(move || xs.iter()))
}

/// Only the per-group fold constructs a key-preserving projection.
pub struct Projection<E, F, const KEEP: bool = false>(E, F);
impl<E: Expression, T, F: Fn(E::Item) -> T, const KEEP: bool> Expression
    for Projection<E, F, KEEP>
{
    type Item = T;
    fn pull(&self) -> Option<impl Iterator<Item = T>> {
        Some(self.0.pull()?.map(&self.1))
    }
    fn strict_keys(&self) -> bool {
        KEEP && self.0.strict_keys()
    }
    fn describe(&self, b: &mut Builder) -> usize {
        let c = self.0.describe(b);
        b.add(Kind::Map, self.properties(), vec![c])
    }
    fn visit(&self, run: &mut Execution, mut emit: impl FnMut(T)) {
        run.action();
        stage(&self.0, run, |x| emit((self.1)(x)))
    }
    fn fold_into<A>(&self, run: &mut Execution, init: A, step: impl Fn(A, T) -> A) -> A {
        run.report.rewrites.push(laws::Rewrite::FuseMapFold);
        run.report.fused_stages += 1;
        let mapped = crate::rewrite::mapped_step(&self.1, step);
        if run.script.is_some() {
            fold_stage(&self.0, run, init, mapped)
        } else {
            self.0.fold_into(run, init, mapped)
        }
    }
}

pub struct Filter<E, F>(E, F, Option<PredicateCost>);
impl<E: Expression, F: Fn(&E::Item) -> bool> Expression for Filter<E, F> {
    type Item = E::Item;
    fn pull(&self) -> Option<impl Iterator<Item = Self::Item>> {
        Some(self.0.pull()?.filter(&self.1))
    }
    fn strict_keys(&self) -> bool {
        self.0.strict_keys()
    }
    fn properties(&self) -> laws::Properties {
        laws::Properties {
            complete: false,
            ..self.0.properties()
        }
    }
    fn describe(&self, b: &mut Builder) -> usize {
        let c = self.0.describe(b);
        b.add(Kind::Filter(self.2), self.properties(), vec![c])
    }
    fn visit(&self, run: &mut Execution, mut emit: impl FnMut(Self::Item)) {
        match run.action() {
            Some(Action::FuseRestrict) => return self.0.visit_where(run, &self.1, None, emit),
            Some(Action::Exchange) => return self.0.visit_where(run, &self.1, self.2, emit),
            _ => {}
        }
        if run.optimized {
            self.0.visit_where(run, &self.1, self.2, emit)
        } else {
            stage(&self.0, run, |x| {
                if (self.1)(&x) {
                    emit(x)
                }
            })
        }
    }
    fn visit_where(
        &self,
        run: &mut Execution,
        p: impl Fn(&Self::Item) -> bool,
        cost: Option<PredicateCost>,
        emit: impl FnMut(Self::Item),
    ) {
        if run.script.is_some() {
            run.report.rewrites.push(laws::Rewrite::FuseRestrict);
            let mut emit = emit;
            if cost.is_some() {
                run.report.rewrites.push(laws::Rewrite::ReorderRestrict);
                stage(&self.0, run, |x| {
                    if p(&x) && (self.1)(&x) {
                        emit(x)
                    }
                });
            } else {
                stage(&self.0, run, |x| {
                    if (self.1)(&x) && p(&x) {
                        emit(x)
                    }
                });
            }
            return;
        }
        let order = match (self.2, cost) {
            (Some(a), Some(b)) => Order::Independent(a, b),
            _ => Order::Written,
        };
        run.report.fused_stages += 1;
        run.report.rewrites.push(laws::Rewrite::FuseRestrict);
        if order.swaps() {
            run.report.rewrites.push(laws::Rewrite::ReorderRestrict);
        }
        // A fused group is a barrier to further swaps, but still fuses.
        self.0.visit_where(
            run,
            crate::rewrite::conjunction(&self.1, p, order),
            None,
            emit,
        )
    }
}

fn fold_stage<E: Expression, A>(
    e: &E,
    run: &mut Execution,
    init: A,
    step: impl Fn(A, E::Item) -> A,
) -> A {
    let mut acc = Some(init);
    stage(e, run, |x| acc = Some(step(acc.take().unwrap(), x)));
    acc.unwrap()
}
struct Reduction<E, A, F>(E, A, F);
impl<E: Expression, A: Clone, F: Fn(A, E::Item) -> A> Expression for Reduction<E, A, F> {
    type Item = A;
    fn properties(&self) -> crate::logical::typed::laws::Properties {
        crate::logical::typed::laws::Properties {
            ascending: true,
            unique: true,
            complete: false,
        }
    }
    fn describe(&self, b: &mut Builder) -> usize {
        let c = self.0.describe(b);
        b.add(Kind::Fold, self.properties(), vec![c])
    }
    fn visit(&self, run: &mut Execution, mut emit: impl FnMut(A)) {
        let fuse = run.action() == Some(Action::FuseMapFold);
        emit(if run.optimized || fuse {
            self.0.fold_into(run, self.1.clone(), &self.2)
        } else {
            fold_stage(&self.0, run, self.1.clone(), &self.2)
        });
    }
}
pub struct Groups<E, F>(E, F);
impl<E: Expression, K: Ord, F: Fn(&E::Item) -> K> Expression for Groups<E, F> {
    type Item = (K, Vec<E::Item>);
    fn strict_keys(&self) -> bool {
        Self::STRICT
    }
    fn describe(&self, b: &mut Builder) -> usize {
        let c = self.0.describe(b);
        b.add(Kind::Group, self.properties(), vec![c])
    }
    fn visit(&self, run: &mut Execution, emit: impl FnMut(Self::Item)) {
        if run.action() == Some(Action::GroupBuckets) {
            let mut buckets = std::collections::BTreeMap::new();
            self.0.visit(run, |x| {
                buckets.entry((self.1)(&x)).or_insert_with(Vec::new).push(x)
            });
            buckets.into_iter().for_each(emit);
            return;
        }
        crate::group_by(collect(&self.0, run), &self.1)
            .into_groups()
            .for_each(emit)
    }
}

fn commuted<X: Clone, Y: Clone, K: Eq>(
    xs: &[X],
    ys: &[Y],
    l: impl Fn(&X) -> K,
    r: impl Fn(&Y) -> K,
) -> Vec<(X, Y)> {
    // Restore original left-major order by occurrence, not payload equality.
    let mut buckets: Vec<Vec<_>> = (0..xs.len()).map(|_| Vec::new()).collect();
    for y in ys {
        let key = r(y);
        for (i, x) in xs.iter().enumerate() {
            if l(x) == key {
                buckets[i].push((x.clone(), y.clone()));
            }
        }
    }
    buckets.into_iter().flatten().collect()
}
pub type Group<K, V> = (K, Vec<V>);
pub type GroupFold<E, F> = Plan<Projection<E, F, true>>;
impl<E: Expression> Plan<E> {
    pub fn execute(&self) -> Vec<E::Item> {
        collect(
            &self.0,
            &mut Execution {
                optimized: false,
                script: None,
                report: Report::default(),
            },
        )
    }
    pub fn map<T>(self, f: impl Fn(E::Item) -> T) -> Plan<impl Expression<Item = T>> {
        Plan(Projection::<_, _, false>(self.0, f))
    }
    pub fn restrict<P: Fn(&E::Item) -> bool>(self, p: P) -> Plan<Filter<E, P>> {
        Plan(Filter(self.0, p, None))
    }
    /// Explicit permission to exchange adjacent independent predicates.
    /// Each test must be total on every input, including rejected rows.
    pub fn restrict_independent<P: Fn(&E::Item) -> bool>(
        self,
        cost: PredicateCost,
        p: P,
    ) -> Plan<Filter<E, P>> {
        Plan(Filter(self.0, p, Some(cost)))
    }
    /// Ordered left fold, with exactly one output even on an empty input.
    pub fn fold<A: Clone>(
        self,
        init: A,
        step: impl Fn(A, E::Item) -> A,
    ) -> Plan<impl Expression<Item = A>> {
        Plan(Reduction(self.0, init, step))
    }
    pub fn count(self) -> Plan<impl Expression<Item = usize>> {
        self.fold(0usize, |n, _| n + 1)
    }
    /// Only a keyed sequence of groups can be folded per key.
    pub fn fold_groups<K, V, A: Clone>(
        self,
        init: A,
        step: impl Fn(A, V) -> A,
    ) -> GroupFold<E, impl Fn(Group<K, V>) -> (K, A)>
    where
        E: Expression<Item = (K, Vec<V>)>,
    {
        Plan(Projection(self.0, move |(k, values): (K, Vec<V>)| {
            (k, crate::fold(values, init.clone(), &step))
        }))
    }
    /// Stable classes in ascending key order.
    ///
    /// ```compile_fail
    /// use persist_collections::logical::typed::rows;
    /// let _ = rows(&[1.0f64]).group_by(|x| **x);
    /// ```
    pub fn group_by<K: Ord>(
        self,
        key: impl Fn(&E::Item) -> K,
    ) -> Plan<Groups<E, impl Fn(&E::Item) -> K>> {
        Plan(Groups(self.0, key))
    }

    /// Equality alone permits nested loops, including keys without Ord.
    pub fn join_eq<R: Expression, K: Eq>(
        self,
        right: Plan<R>,
        l: impl Fn(&E::Item) -> K,
        r: impl Fn(&R::Item) -> K,
    ) -> Plan<Combine<E, R, impl JoinOps<E::Item, R::Item>>>
    where
        E::Item: Clone,
        R::Item: Clone,
    {
        self.equality(right, l, r)
    }
    fn equality<R: Expression, K: Eq, L: Fn(&E::Item) -> K, H: Fn(&R::Item) -> K>(
        self,
        right: Plan<R>,
        l: L,
        r: H,
    ) -> Plan<Combine<E, R, impl JoinOps<E::Item, R::Item>>>
    where
        E::Item: Clone,
        R::Item: Clone,
    {
        Plan(Combine(
            self.0,
            right.0,
            (
                l,
                r,
                move |l: &L,
                      r: &H,
                      x: Vec<E::Item>,
                      y: Vec<R::Item>,
                      run: &mut Execution,
                      action: Option<Action>| {
                    if action == Some(Action::CommuteJoin) {
                        run.report.joins.push((JoinStrategy::NestedLoop, None));
                        return commuted(&x, &y, l, r);
                    }
                    run.report.joins.push((JoinStrategy::NestedLoop, None));
                    crate::join(x, y, |a, b| l(a) == r(b)).collect::<Vec<_>>()
                },
            ),
            false,
        ))
    }

    /// Ordered keys enable merge when both projected inputs are sorted.
    pub fn join_ordered<R: Expression, K: Ord>(
        self,
        right: Plan<R>,
        l: impl Fn(&E::Item) -> K,
        r: impl Fn(&R::Item) -> K,
    ) -> Plan<Combine<E, R, impl JoinOps<E::Item, R::Item>>>
    where
        E::Item: Clone,
        R::Item: Clone,
    {
        self.keyed(right, l, r, |table, x, l| {
            table.plan_ordered(x, l, JoinStrategy::Auto).unwrap()
        })
    }

    /// Ord + Hash enables automatic selection including hash lookup.
    ///
    /// ```compile_fail
    /// use persist_collections::logical::typed::rows;
    /// let _ = rows(&[1u32]).join(rows(&["one"]), |x| **x, |y| **y);
    /// ```
    pub fn join<R: Expression, K: Ord + Hash>(
        self,
        right: Plan<R>,
        l: impl Fn(&E::Item) -> K,
        r: impl Fn(&R::Item) -> K,
    ) -> Plan<Combine<E, R, impl JoinOps<E::Item, R::Item>>>
    where
        E::Item: Clone,
        R::Item: Clone,
    {
        self.keyed(right, l, r, |table, x, l| {
            table.plan(x, l, JoinStrategy::Auto).unwrap()
        })
    }

    fn keyed<R: Expression, K: Ord, L: Fn(&E::Item) -> K, H: Fn(&R::Item) -> K>(
        self,
        right: Plan<R>,
        l: L,
        r: H,
        plan: impl for<'a> Fn(
            &'a JoinTable<K, R::Item>,
            Vec<E::Item>,
            &L,
        ) -> crate::JoinPlan<'a, K, E::Item, R::Item>,
    ) -> Plan<Combine<E, R, impl JoinOps<E::Item, R::Item>>>
    where
        E::Item: Clone,
        R::Item: Clone,
    {
        Plan(Combine(
            self.0,
            right.0,
            (
                l,
                r,
                move |l: &L,
                      r: &H,
                      x: Vec<E::Item>,
                      y: Vec<R::Item>,
                      run: &mut Execution,
                      action: Option<Action>| {
                    if action == Some(Action::CommuteJoin) {
                        run.report.joins.push((JoinStrategy::NestedLoop, None));
                        return commuted(&x, &y, l, r);
                    }
                    if !run.optimized && action != Some(Action::PhysicalJoin) {
                        run.report.joins.push((JoinStrategy::NestedLoop, None));
                        return crate::join(x, y, |a, b| l(a) == r(b)).collect::<Vec<_>>();
                    }
                    let table = JoinTable::new(y, r);
                    let p = plan(&table, x, l);
                    run.report.joins.push((p.strategy(), p.costs().copied()));
                    p.iter().map(|(a, b)| (a.clone(), b.clone())).collect()
                },
            ),
            true,
        ))
    }
}
