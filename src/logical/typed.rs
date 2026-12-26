//! Generic ordered algebra. Plans own their operators and may borrow input
//! collections. Use deterministic, total callbacks with no observable effects:
//! optimized pipelines interleave operators instead of buffering each stage.
//! Keys must obey the ordinary equality, ordering and hashing laws.
pub mod laws;
use super::Optimizable;
use crate::{Collection, JoinCosts, JoinStrategy, JoinTable, OrderedAddresses};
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
    report: Report,
}

/// Each node has a concrete output type. Operators are statically dispatched.
pub trait Expression {
    type Item;
    fn properties(&self) -> laws::Properties {
        laws::Properties::default()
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
pub fn scan<C: Collection>(c: &C) -> Plan<impl Expression<Item = (C::Address, &C::Item)>> {
    Plan(Source(move || c.entries()))
}

/// Available only for collections with ordered addresses.
pub fn range<C: OrderedAddresses, R: RangeBounds<C::Address> + Clone>(
    c: &C,
    bounds: R,
) -> Plan<impl Expression<Item = (C::Address, &C::Item)>> {
    Plan(Source(move || c.entries_in(bounds.clone())))
}

/// Borrow arbitrary rows, including heterogeneous tuples and non-Clone payloads.
pub fn rows<T>(xs: &[T]) -> Plan<impl Expression<Item = &T>> {
    Plan(Source(move || xs.iter()))
}

struct Transform<E, F>(E, F, laws::Properties);
impl<E: Expression, T, F: Fn(E::Item) -> Option<T>> Expression for Transform<E, F> {
    type Item = T;
    fn properties(&self) -> laws::Properties {
        self.2
    }
    fn visit(&self, run: &mut Execution, mut emit: impl FnMut(T)) {
        stage(&self.0, run, |x| {
            if let Some(v) = (self.1)(x) {
                emit(v)
            }
        })
    }
}
struct Reduction<E, A, F>(E, A, F);
impl<E: Expression, A: Clone, F: Fn(A, E::Item) -> A> Expression for Reduction<E, A, F> {
    type Item = A;
    fn visit(&self, run: &mut Execution, mut emit: impl FnMut(A)) {
        let mut acc = Some(self.1.clone());
        stage(&self.0, run, |x| {
            acc = Some((self.2)(acc.take().unwrap(), x))
        });
        emit(acc.unwrap());
    }
}
struct Groups<E, F>(E, F);
impl<E: Expression, K: Ord, F: Fn(&E::Item) -> K> Expression for Groups<E, F> {
    type Item = (K, Vec<E::Item>);
    fn visit(&self, run: &mut Execution, emit: impl FnMut(Self::Item)) {
        crate::group_by(collect(&self.0, run), &self.1)
            .into_groups()
            .for_each(emit)
    }
}

struct Combine<L, R, F>(L, R, F);
impl<L: Expression, R: Expression, F> Expression for Combine<L, R, F>
where
    F: Fn(Vec<L::Item>, Vec<R::Item>, &mut Execution) -> Vec<(L::Item, R::Item)>,
{
    type Item = (L::Item, R::Item);
    fn visit(&self, run: &mut Execution, emit: impl FnMut(Self::Item)) {
        let x = collect(&self.0, run);
        let y = collect(&self.1, run);
        (self.2)(x, y, run).into_iter().for_each(emit)
    }
}

impl<E: Expression> Plan<E> {
    pub fn execute(&self) -> Vec<E::Item> {
        collect(
            &self.0,
            &mut Execution {
                optimized: false,
                report: Report::default(),
            },
        )
    }
    pub fn map<T>(self, f: impl Fn(E::Item) -> T) -> Plan<impl Expression<Item = T>> {
        Plan(Transform(self.0, move |x| Some(f(x)), Default::default()))
    }
    pub fn restrict(self, p: impl Fn(&E::Item) -> bool) -> Plan<impl Expression<Item = E::Item>> {
        let mut props = self.0.properties();
        props.complete = false;
        Plan(Transform(self.0, move |x| p(&x).then_some(x), props))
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
    ) -> Plan<impl Expression<Item = (K, A)>>
    where
        E: Expression<Item = (K, Vec<V>)>,
    {
        self.map(move |(k, values)| (k, crate::fold(values, init.clone(), &step)))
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
    ) -> Plan<impl Expression<Item = (K, Vec<E::Item>)>> {
        Plan(Groups(self.0, key))
    }

    /// Equality alone permits nested loops, including keys without Ord.
    pub fn join_eq<R: Expression, K: Eq>(
        self,
        right: Plan<R>,
        l: impl Fn(&E::Item) -> K,
        r: impl Fn(&R::Item) -> K,
    ) -> Plan<impl Expression<Item = (E::Item, R::Item)>>
    where
        E::Item: Clone,
        R::Item: Clone,
    {
        Plan(Combine(
            self.0,
            right.0,
            move |x: Vec<E::Item>, y: Vec<R::Item>, run: &mut Execution| {
                run.report.joins.push((JoinStrategy::NestedLoop, None));
                crate::join(x, y, |a, b| l(a) == r(b)).collect::<Vec<_>>()
            },
        ))
    }

    /// Ordered keys enable merge when both projected inputs are sorted.
    pub fn join_ordered<R: Expression, K: Ord>(
        self,
        right: Plan<R>,
        l: impl Fn(&E::Item) -> K,
        r: impl Fn(&R::Item) -> K,
    ) -> Plan<impl Expression<Item = (E::Item, R::Item)>>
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
    ) -> Plan<impl Expression<Item = (E::Item, R::Item)>>
    where
        E::Item: Clone,
        R::Item: Clone,
    {
        self.keyed(right, l, r, |table, x, l| {
            table.plan(x, l, JoinStrategy::Auto).unwrap()
        })
    }

    fn keyed<R: Expression, K: Ord, L: Fn(&E::Item) -> K>(
        self,
        right: Plan<R>,
        l: L,
        r: impl Fn(&R::Item) -> K,
        plan: impl for<'a> Fn(
            &'a JoinTable<K, R::Item>,
            Vec<E::Item>,
            &L,
        ) -> crate::JoinPlan<'a, K, E::Item, R::Item>,
    ) -> Plan<impl Expression<Item = (E::Item, R::Item)>>
    where
        E::Item: Clone,
        R::Item: Clone,
    {
        Plan(Combine(
            self.0,
            right.0,
            move |x: Vec<E::Item>, y: Vec<R::Item>, run: &mut Execution| {
                if !run.optimized {
                    return crate::join(x, y, |a, b| l(a) == r(b)).collect::<Vec<_>>();
                }
                let table = JoinTable::new(y, &r);
                let p = plan(&table, x, &l);
                run.report.joins.push((p.strategy(), p.costs().copied()));
                p.iter().map(|(a, b)| (a.clone(), b.clone())).collect()
            },
        ))
    }
}
