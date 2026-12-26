//! Evidence for rewrites. Only sealed laws, never caller-supplied flags,
//! authorize skipping an operation.
use super::graph::{Action, Builder, Kind};
use super::{Execution, Expression, Plan, collect};
use std::collections::{BTreeMap, BTreeSet};

mod hom;
pub use hom::{Homomorphism, MapFoldDecision, MapFoldOrder, Scale, Utf8Bytes};

/// A function factors through one tuple projection. Its callback never
/// receives the other attribute.
pub struct Dependency<const LEFT: bool, F>(pub(crate) F);
pub fn left<F>(f: F) -> Dependency<true, F> {
    Dependency(f)
}
pub fn right<F>(f: F) -> Dependency<false, F> {
    Dependency(f)
}

mod sealed {
    pub trait Domain {}
    pub trait Map<A> {}
    pub trait Op<T> {}
    pub trait Order {}
}

/// Canonical finite enumerations, strictly increasing without duplicates.
pub trait Finite: sealed::Domain + Copy + Ord {
    fn all() -> Vec<Self>;
}
impl sealed::Domain for bool {}
impl Finite for bool {
    fn all() -> Vec<Self> {
        vec![false, true]
    }
}
impl sealed::Domain for u8 {}
impl Finite for u8 {
    fn all() -> Vec<Self> {
        (0..=255).collect()
    }
}

#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Properties {
    pub unique: bool,
    pub ascending: bool,
    pub complete: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rewrite {
    FuseRestrict,
    FuseMapFold,
    ReorderRestrict,
    SkipDistinct,
    SkipSort,
    KnownCoverage,
    OrderedBlocks,
    Interleaved,
}

pub trait Mapping<A>: sealed::Map<A> {
    type Output;
    const INJECTIVE: bool;
    const SURJECTIVE: bool;
    /// Nondecreasing in the natural Ord of the input and output.
    const MONOTONE: bool;
    /// Only certified maps can provide this witness.
    fn homomorphism() -> Option<Homomorphism<A, Self::Output>> {
        None
    }
    fn apply(&self, x: A) -> Self::Output;
    fn apply_ref(&self, x: &A) -> Self::Output
    where
        A: Clone,
    {
        self.apply(x.clone())
    }
}

pub struct Identity;
impl<A> sealed::Map<A> for Identity {}
impl<A> Mapping<A> for Identity {
    type Output = A;
    const INJECTIVE: bool = true;
    const SURJECTIVE: bool = true;
    const MONOTONE: bool = true;
    fn apply(&self, x: A) -> A {
        x
    }
}
#[derive(Clone, Copy)]
pub struct Widen;
impl sealed::Map<u32> for Widen {}
impl Mapping<u32> for Widen {
    type Output = u64;
    const INJECTIVE: bool = true;
    const SURJECTIVE: bool = false;
    const MONOTONE: bool = true;
    fn apply(&self, x: u32) -> u64 {
        x.into()
    }
}

#[derive(Clone, Copy)]
pub struct Then<F, G>(pub F, pub G);
impl<A, F: Mapping<A>, G: Mapping<F::Output>> sealed::Map<A> for Then<F, G> {}
impl<A, F: Mapping<A>, G: Mapping<F::Output>> Mapping<A> for Then<F, G> {
    type Output = G::Output;
    const INJECTIVE: bool = F::INJECTIVE && G::INJECTIVE;
    const SURJECTIVE: bool = F::SURJECTIVE && G::SURJECTIVE;
    const MONOTONE: bool = F::MONOTONE && G::MONOTONE;
    fn homomorphism() -> Option<Homomorphism<A, Self::Output>> {
        F::homomorphism()?.then(G::homomorphism()?)
    }
    fn apply_ref(&self, x: &A) -> Self::Output
    where
        A: Clone,
    {
        self.1.apply(self.0.apply_ref(x))
    }
    fn apply(&self, x: A) -> Self::Output {
        self.1.apply(self.0.apply(x))
    }
}

/// The three type parameters request injectivity, surjectivity and
/// nondecreasing order, respectively. False means no promise.
pub struct Checked<A, B, const I: bool, const S: bool, const M: bool>(BTreeMap<A, B>);
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Violation {
    Injectivity,
    Surjectivity,
    Monotonicity,
}

impl<A: Finite, B: Finite, const I: bool, const S: bool, const M: bool> Checked<A, B, I, S, M> {
    /// Capture each output once. The closure is never called by execution.
    pub fn verify(mut f: impl FnMut(A) -> B) -> Result<Self, Violation> {
        let table: BTreeMap<_, _> = A::all().into_iter().map(|a| (a, f(a))).collect();
        let image: BTreeSet<_> = table.values().copied().collect();
        if I && image.len() != table.len() {
            return Err(Violation::Injectivity);
        }
        if S && image.len() != B::all().len() {
            return Err(Violation::Surjectivity);
        }
        if M && !table.values().is_sorted() {
            return Err(Violation::Monotonicity);
        }
        Ok(Self(table))
    }
}
impl<A, B, const I: bool, const S: bool, const M: bool> sealed::Map<A> for Checked<A, B, I, S, M> {}
impl<A: Finite, B: Finite, const I: bool, const S: bool, const M: bool> Mapping<A>
    for Checked<A, B, I, S, M>
{
    type Output = B;
    const INJECTIVE: bool = I;
    const SURJECTIVE: bool = S;
    const MONOTONE: bool = M;
    fn apply(&self, x: A) -> B {
        self.0[&x]
    }
}

struct Known<T>(Vec<T>, Properties);
impl<T: Copy> Expression for Known<T> {
    type Item = T;
    fn properties(&self) -> Properties {
        self.1
    }
    fn visit(&self, _: &mut Execution, emit: impl FnMut(T)) {
        self.0.iter().copied().for_each(emit)
    }
}
pub fn domain<T: Finite>() -> Plan<impl Expression<Item = T>> {
    Plan(Known(
        T::all(),
        Properties {
            ascending: true,
            unique: true,
            complete: true,
        },
    ))
}
/// Freeze an ordered set in its canonical iteration order.
pub fn ordered_set<T: Ord + Copy>(xs: &BTreeSet<T>) -> Plan<impl Expression<Item = T> + use<T>> {
    Plan(Known(
        xs.iter().copied().collect(),
        Properties {
            ascending: true,
            unique: true,
            complete: false,
        },
    ))
}

struct Addresses<'a, C>(&'a C);
impl<C: crate::OrderedAddresses> Expression for Addresses<'_, C> {
    type Item = C::Address;
    fn properties(&self) -> Properties {
        Properties {
            ascending: true,
            unique: true,
            complete: false,
        }
    }
    fn visit(&self, _: &mut Execution, emit: impl FnMut(Self::Item)) {
        self.0.entries_in(..).map(|(k, _)| k).for_each(emit)
    }
}
/// Only the addresses inherit ordering and uniqueness, never the payload.
pub fn addresses<C: crate::OrderedAddresses>(c: &C) -> Plan<impl Expression<Item = C::Address>> {
    Plan(Addresses(c))
}

struct Sort<E>(E);
impl<E: Expression<Item: Ord>> Expression for Sort<E> {
    type Item = E::Item;
    fn properties(&self) -> Properties {
        Properties {
            ascending: true,
            ..self.0.properties()
        }
    }
    fn describe(&self, b: &mut Builder) -> usize {
        let c = self.0.describe(b);
        b.add(Kind::Sort, self.properties(), vec![c])
    }
    fn visit(&self, run: &mut Execution, emit: impl FnMut(Self::Item)) {
        let skip = run.action() == Some(Action::SkipSort);
        if (skip || run.optimized) && self.0.properties().ascending {
            run.report.rewrites.push(Rewrite::SkipSort);
            self.0.visit(run, emit)
        } else {
            crate::sort(collect(&self.0, run))
                .into_iter()
                .for_each(emit)
        }
    }
}
struct Distinct<E>(E);
impl<E: Expression<Item: Ord + Clone>> Expression for Distinct<E> {
    type Item = E::Item;
    fn properties(&self) -> Properties {
        Properties {
            unique: true,
            ..self.0.properties()
        }
    }
    fn describe(&self, b: &mut Builder) -> usize {
        let c = self.0.describe(b);
        b.add(Kind::Distinct, self.properties(), vec![c])
    }
    fn visit(&self, run: &mut Execution, mut emit: impl FnMut(Self::Item)) {
        let skip = run.action() == Some(Action::SkipDistinct);
        if (skip || run.optimized) && self.0.properties().unique {
            run.report.rewrites.push(Rewrite::SkipDistinct);
            self.0.visit(run, emit)
        } else {
            let mut seen = BTreeSet::new();
            self.0.visit(run, |x| {
                if seen.insert(x.clone()) {
                    emit(x)
                }
            })
        }
    }
}
struct Covers<E>(E);
impl<E: Expression<Item: Finite>> Expression for Covers<E> {
    type Item = bool;
    fn properties(&self) -> crate::logical::typed::laws::Properties {
        crate::logical::typed::laws::Properties {
            ascending: true,
            unique: true,
            complete: false,
        }
    }
    fn describe(&self, b: &mut Builder) -> usize {
        let c = self.0.describe(b);
        b.add(Kind::Coverage, self.properties(), vec![c])
    }
    fn visit(&self, run: &mut Execution, mut emit: impl FnMut(bool)) {
        let skip = run.action() == Some(Action::KnownCoverage);
        if (skip || run.optimized) && self.0.properties().complete {
            run.report.rewrites.push(Rewrite::KnownCoverage);
            emit(true)
        } else {
            let mut seen = BTreeSet::new();
            self.0.visit(run, |x| {
                seen.insert(x);
            });
            emit(seen.len() == E::Item::all().len())
        }
    }
}

pub trait OrderPolicy: sealed::Order {
    const COMMUTATIVE: bool;
}
pub struct PreserveOrder;
pub struct Commutative;
impl sealed::Order for PreserveOrder {}
impl sealed::Order for Commutative {}
impl OrderPolicy for PreserveOrder {
    const COMMUTATIVE: bool = false;
}
impl OrderPolicy for Commutative {
    const COMMUTATIVE: bool = true;
}

/// Associativity plus two-sided identity. Only a commutative monoid may
/// accumulate even and odd positions independently.
pub trait Monoid<T>: sealed::Op<T> + 'static {
    /// Relative work per combine, excluding common input preparation.
    const WORK: u64;
    type Order: OrderPolicy;
    /// Optional two-sided inverse. Positional delta updates also require commutativity.
    fn inverse() -> Option<fn(T) -> T> {
        None
    }
    fn identity() -> T;
    fn combine(a: T, b: T) -> T;
}
#[derive(Clone, Copy)]
pub struct Concat;
impl sealed::Op<String> for Concat {}
impl Monoid<String> for Concat {
    const WORK: u64 = 4;
    type Order = PreserveOrder;
    fn identity() -> String {
        String::new()
    }
    fn combine(mut a: String, b: String) -> String {
        a.push_str(&b);
        a
    }
}
#[derive(Clone, Copy)]
pub struct WrappingSum;
impl sealed::Op<u64> for WrappingSum {}
impl Monoid<u64> for WrappingSum {
    fn inverse() -> Option<fn(u64) -> u64> {
        Some(u64::wrapping_neg)
    }
    const WORK: u64 = 1;
    type Order = Commutative;
    fn identity() -> u64 {
        0
    }
    fn combine(a: u64, b: u64) -> u64 {
        a.wrapping_add(b)
    }
}
struct Reduce<E, O>(E, O);
impl<E: Expression, O: Monoid<E::Item>> Expression for Reduce<E, O> {
    type Item = E::Item;
    fn properties(&self) -> crate::logical::typed::laws::Properties {
        crate::logical::typed::laws::Properties {
            ascending: true,
            unique: true,
            complete: false,
        }
    }
    fn describe(&self, b: &mut Builder) -> usize {
        let c = self.0.describe(b);
        b.add(
            Kind::Reduce(std::any::TypeId::of::<O>(), O::Order::COMMUTATIVE, O::WORK),
            self.properties(),
            vec![c],
        )
    }
    fn visit(&self, run: &mut Execution, mut emit: impl FnMut(Self::Item)) {
        let action = run.action();
        if (run.optimized || action == Some(Action::FoldBeforeMap))
            && let Some(result) = self.0.try_reduce::<O>(run)
        {
            return emit(result);
        }
        let rows = collect(&self.0, run);
        if matches!(action, Some(Action::OrderedBlocks | Action::Interleaved)) {
            run.optimized = true;
            let value = reduce_rows::<_, O>(rows, run);
            run.optimized = false;
            emit(value)
        } else {
            emit(reduce_rows::<_, O>(rows, run))
        }
    }
    fn try_map<F: Mapping<Self::Item>>(&self, f: &F, run: &mut Execution) -> Option<F::Output> {
        let proof = F::homomorphism()?;
        if !proof.source_is::<O>() {
            return None;
        }
        Some(proof.execute(&self.0, f, MapFoldOrder::FoldThenMap, run))
    }
}

fn reduce_rows<T, O: Monoid<T>>(rows: Vec<T>, run: &mut Execution) -> T {
    let reduce = |xs: Vec<T>| xs.into_iter().fold(O::identity(), O::combine);
    if !run.optimized || rows.len() < 2 {
        return reduce(rows);
    }
    if O::Order::COMMUTATIVE {
        run.report.rewrites.push(Rewrite::Interleaved);
        let (mut a, mut b) = (O::identity(), O::identity());
        for x in rows {
            (a, b) = (b, O::combine(a, x));
        }
        O::combine(a, b)
    } else {
        run.report.rewrites.push(Rewrite::OrderedBlocks);
        let mid = rows.len() / 2;
        let mut it = rows.into_iter();
        let left = it.by_ref().take(mid).fold(O::identity(), O::combine);
        O::combine(left, it.fold(O::identity(), O::combine))
    }
}

struct Mapped<E, F>(E, F);
impl<E: Expression, F: Mapping<E::Item>> Expression for Mapped<E, F> {
    type Item = F::Output;
    fn properties(&self) -> Properties {
        let p = self.0.properties();
        Properties {
            ascending: p.ascending && F::MONOTONE,
            unique: p.unique && F::INJECTIVE,
            complete: p.complete && F::SURJECTIVE,
        }
    }
    fn describe(&self, b: &mut Builder) -> usize {
        let c = self.0.describe(b);
        b.add(
            Kind::Certified(F::homomorphism().map(|h| h.signature())),
            self.properties(),
            vec![c],
        )
    }
    fn visit(&self, run: &mut Execution, mut emit: impl FnMut(Self::Item)) {
        let action = run.action();
        if (run.optimized || action == Some(Action::MapBeforeFold))
            && let Some(result) = self.0.try_map(&self.1, run)
        {
            return emit(result);
        }
        super::stage(&self.0, run, |x| emit(self.1.apply(x)))
    }
    fn try_reduce<O: Monoid<Self::Item>>(&self, run: &mut Execution) -> Option<Self::Item> {
        let proof = F::homomorphism()?;
        if !proof.target_is::<O>() {
            return None;
        }
        Some(proof.execute(&self.0, &self.1, MapFoldOrder::MapThenFold, run))
    }
}

impl<E: Expression> Plan<E> {
    pub fn properties(&self) -> Properties {
        self.0.properties()
    }
    pub fn map_with<F: Mapping<E::Item>>(self, f: F) -> Plan<impl Expression<Item = F::Output>> {
        Plan(Mapped(self.0, f))
    }
    pub fn sort(self) -> Plan<impl Expression<Item = E::Item>>
    where
        E::Item: Ord,
    {
        Plan(Sort(self.0))
    }
    pub fn distinct(self) -> Plan<impl Expression<Item = E::Item>>
    where
        E::Item: Ord + Clone,
    {
        Plan(Distinct(self.0))
    }
    pub fn covers_domain(self) -> Plan<impl Expression<Item = bool>>
    where
        E::Item: Finite,
    {
        Plan(Covers(self.0))
    }
    pub fn reduce_with<O: Monoid<E::Item>>(self, op: O) -> Plan<impl Expression<Item = E::Item>> {
        Plan(Reduce(self.0, op))
    }
}

/// Multiplication modulo 2^64, with identity 1. This is a different
/// operation from WrappingSum even though both have the same carrier.
#[derive(Clone, Copy)]
pub struct WrappingProduct;
impl sealed::Op<u64> for WrappingProduct {}
impl Monoid<u64> for WrappingProduct {
    const WORK: u64 = 1;
    type Order = Commutative;
    fn identity() -> u64 {
        1
    }
    fn combine(a: u64, b: u64) -> u64 {
        a.wrapping_mul(b)
    }
}

#[cfg(test)]
mod delta_tests {
    use super::*;
    use std::cell::Cell;

    struct CountCalls<'a>(&'a Cell<usize>);
    impl sealed::Map<u64> for CountCalls<'_> {}
    impl Mapping<u64> for CountCalls<'_> {
        type Output = u64;
        const INJECTIVE: bool = true;
        const SURJECTIVE: bool = true;
        const MONOTONE: bool = true;
        fn apply(&self, x: u64) -> u64 {
            self.0.set(self.0.get() + 1);
            x
        }
        fn homomorphism() -> Option<Homomorphism<u64, u64>> {
            Scale::homomorphism()
        }
    }
    #[test]
    fn aggregate_visits_only_changed_values() -> std::io::Result<()> {
        let calls = Cell::new(0);
        let mut data = crate::Incremental::new(vec![1; 4096], CountCalls(&calls))?;
        assert_eq!(calls.replace(0), 4096);
        data.insert(0, 7)?;
        assert_eq!(calls.replace(0), 1);
        data.apply(crate::VecChange::Replace { at: 0, value: 9 })?;
        assert_eq!(calls.replace(0), 2);
        data.delete(0)?;
        assert_eq!(calls.replace(0), 1);
        assert_eq!(data.total(), 4096);
        assert_eq!(calls.get(), 0);
        Ok(())
    }
}
