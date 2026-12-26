use super::{
    Concat, Execution, Expression, Mapping, Monoid, WrappingSum, collect, reduce_rows, sealed,
};
use crate::Auto;
use std::any::TypeId;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MapFoldOrder {
    MapThenFold,
    FoldThenMap,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MapFoldDecision {
    pub rows: u64,
    pub requested: MapFoldOrder,
    pub chosen: MapFoldOrder,
    pub map_then_fold_work: u64,
    pub fold_then_map_work: u64,
}

struct Side<T> {
    id: TypeId,
    work: u64,
    reduce: fn(Vec<T>, &mut Execution) -> T,
}
impl<T> Side<T> {
    fn of<O: Monoid<T>>() -> Self {
        Self {
            id: TypeId::of::<O>(),
            work: O::WORK,
            reduce: reduce_rows::<T, O>,
        }
    }
}

/// Evidence for h(e_A) = e_B and h(a ⊕ b) = h(a) ⊗ h(b).
/// Private construction binds both exact monoids, not merely the row types.
pub struct Homomorphism<A, B> {
    source: Side<A>,
    target: Side<B>,
    map_work: u64,
}
impl<A, B> Homomorphism<A, B> {
    fn new<S: Monoid<A>, T: Monoid<B>>() -> Self {
        Self {
            source: Side::of::<S>(),
            target: Side::of::<T>(),
            map_work: 1,
        }
    }
    pub(super) fn signature(&self) -> (TypeId, TypeId, u64, u64, u64) {
        (
            self.source.id,
            self.target.id,
            self.source.work,
            self.target.work,
            self.map_work,
        )
    }
    pub(super) fn then<C>(self, next: Homomorphism<B, C>) -> Option<Homomorphism<A, C>> {
        (self.target.id == next.source.id).then(|| Homomorphism {
            source: self.source,
            target: next.target,
            map_work: self.map_work.saturating_add(next.map_work),
        })
    }
    pub(super) fn source_is<O: Monoid<A>>(&self) -> bool {
        self.source.id == TypeId::of::<O>()
    }
    pub(crate) fn target_is<O: Monoid<B>>(&self) -> bool {
        self.target.id == TypeId::of::<O>()
    }

    pub(super) fn execute<E: Expression<Item = A>, F: Mapping<A, Output = B>>(
        &self,
        input: &E,
        f: &F,
        requested: MapFoldOrder,
        run: &mut Execution,
    ) -> B {
        let rows = collect(input, run);
        let mut decision = Auto.explain_map_fold(self, rows.len() as u64, requested);
        if run.script.is_some() {
            decision.chosen = match requested {
                MapFoldOrder::FoldThenMap => MapFoldOrder::MapThenFold,
                MapFoldOrder::MapThenFold => MapFoldOrder::FoldThenMap,
            };
        }
        run.report.map_folds.push(decision);
        match decision.chosen {
            MapFoldOrder::MapThenFold => {
                (self.target.reduce)(rows.into_iter().map(|x| f.apply(x)).collect(), run)
            }
            MapFoldOrder::FoldThenMap => f.apply((self.source.reduce)(rows, run)),
        }
    }
}

impl Auto {
    /// Compare both legal schedules. Preserve the written order on ties.
    pub fn explain_map_fold<A, B>(
        self,
        h: &Homomorphism<A, B>,
        rows: u64,
        requested: MapFoldOrder,
    ) -> MapFoldDecision {
        let map_then_fold_work = rows.saturating_mul(h.map_work.saturating_add(h.target.work));
        let fold_then_map_work = rows
            .saturating_mul(h.source.work)
            .saturating_add(h.map_work);
        let chosen = match map_then_fold_work.cmp(&fold_then_map_work) {
            std::cmp::Ordering::Less => MapFoldOrder::MapThenFold,
            std::cmp::Ordering::Greater => MapFoldOrder::FoldThenMap,
            std::cmp::Ordering::Equal => requested,
        };
        MapFoldDecision {
            rows,
            requested,
            chosen,
            map_then_fold_work,
            fold_then_map_work,
        }
    }
}

/// Multiplication by a constant in the ring of integers modulo 2^64.
#[derive(Clone, Copy)]
pub struct Scale(pub u64);
impl sealed::Map<u64> for Scale {}
impl Mapping<u64> for Scale {
    type Output = u64;
    const INJECTIVE: bool = false;
    const SURJECTIVE: bool = false;
    const MONOTONE: bool = false;
    fn apply(&self, x: u64) -> u64 {
        x.wrapping_mul(self.0)
    }
    fn homomorphism() -> Option<Homomorphism<u64, u64>> {
        Some(Homomorphism::new::<WrappingSum, WrappingSum>())
    }
}

/// UTF-8 byte count preserves concatenation, including the empty string.
#[derive(Clone, Copy)]
pub struct Utf8Bytes;
impl sealed::Map<String> for Utf8Bytes {}
impl Mapping<String> for Utf8Bytes {
    type Output = u64;
    const INJECTIVE: bool = false;
    const SURJECTIVE: bool = false;
    const MONOTONE: bool = false;
    fn apply_ref(&self, x: &String) -> u64 {
        x.len() as u64
    }
    fn apply(&self, x: String) -> u64 {
        x.len() as u64
    }
    fn homomorphism() -> Option<Homomorphism<String, u64>> {
        Some(Homomorphism::new::<Concat, WrappingSum>())
    }
}
