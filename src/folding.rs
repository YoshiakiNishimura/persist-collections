//! Ordered reductions of finite inputs.
use crate::Grouped;
use persist_collections_proof_kernel::folding as kernel;

pub(crate) struct Input<I>(pub(crate) I);
impl<I: Iterator> kernel::Source for Input<I> {
    type Item = I::Item;
    fn next_item(&mut self) -> Option<Self::Item> {
        self.0.next()
    }
}

struct Reduce<F>(F);
impl<T, A, F: Fn(A, T) -> A> kernel::Step<T, A> for Reduce<F> {
    fn apply(&self, acc: A, item: T) -> A {
        (self.0)(acc, item)
    }
}

struct Natural;
impl<T: Ord> kernel::Compare<T> for Natural {
    fn less(&self, a: &T, b: &T) -> bool {
        a.cmp(b).is_lt()
    }
}

/// Left fold in iteration order. Empty input returns the initial accumulator.
pub fn fold<T, A>(values: impl IntoIterator<Item = T>, initial: A, step: impl Fn(A, T) -> A) -> A {
    kernel::fold(Input(values.into_iter()), initial, Reduce(step))
}

/// The mathematical count or sum exceeds u64::MAX.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FoldOverflow;

impl std::fmt::Display for FoldOverflow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("aggregate exceeds u64::MAX")
    }
}
impl std::error::Error for FoldOverflow {}

/// Count every occurrence, including duplicates. Empty input gives Ok(0).
pub fn count(values: impl IntoIterator) -> Result<u64, FoldOverflow> {
    kernel::count(Input(values.into_iter())).ok_or(FoldOverflow)
}

/// Checked u64 sum. Empty input gives Ok(0).
pub fn sum(values: impl IntoIterator<Item = u64>) -> Result<u64, FoldOverflow> {
    kernel::sum(Input(values.into_iter())).ok_or(FoldOverflow)
}

/// First least element, or None for empty input.
pub fn min<T: Ord>(values: impl IntoIterator<Item = T>) -> Option<T> {
    kernel::min(Input(values.into_iter()), Natural)
}

/// First greatest element, or None for empty input.
pub fn max<T: Ord>(values: impl IntoIterator<Item = T>) -> Option<T> {
    kernel::max(Input(values.into_iter()), Natural)
}

impl<K, V> Grouped<K, V> {
    /// Start a fresh accumulator per class. Members retain their input order.
    pub fn fold_groups<'a, A>(
        &'a self,
        initial: impl Fn(&'a K) -> A,
        step: impl Fn(A, &'a V) -> A,
    ) -> impl ExactSizeIterator<Item = (&'a K, A)> {
        self.iter()
            .map(move |(key, values)| (key, fold(values, initial(key), &step)))
    }
}
