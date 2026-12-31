//! Evidence concerns the first component. Nondecreasing keys alone say
//! nothing about the relative order of payloads within an equal-key run.
use super::*;
pub(super) mod sealed {
    pub trait Level {
        const STRICT: bool;
    }
    pub struct Strict;
    pub struct Weak;
    impl Level for Strict {
        const STRICT: bool = true;
    }
    impl Level for Weak {
        const STRICT: bool = false;
    }
    pub trait Ordered {
        type Proof: Level;
        const STRICT: bool = Self::Proof::STRICT;
    }
}
/// Nondecreasing first component, allowing repeated keys.
pub trait AscendingKeys: sealed::Ordered {}
impl<E: sealed::Ordered> AscendingKeys for E {}
/// Strictly increasing first component. This implies lexicographic row order.
pub trait UniqueKeys: AscendingKeys + sealed::Ordered<Proof: AllStrict> {}
impl<E: AscendingKeys + sealed::Ordered<Proof: AllStrict>> UniqueKeys for E {}
impl<E, F> sealed::Ordered for Groups<E, F> {
    type Proof = sealed::Strict;
}
impl<E: AscendingKeys, F> sealed::Ordered for Filter<E, F> {
    type Proof = E::Proof;
}
impl<E: AscendingKeys, F> sealed::Ordered for Projection<E, F, true> {
    type Proof = E::Proof;
}
pub(super) fn row_facts(strict: bool) -> laws::Properties {
    laws::Properties {
        unique: strict,
        ascending: strict,
        complete: false,
    }
}

struct AddressSource<F>(F);
impl<F> sealed::Ordered for AddressSource<F> {
    type Proof = sealed::Strict;
}
impl<I: IntoIterator, F: Fn() -> I> Expression for AddressSource<F> {
    type Item = I::Item;
    fn strict_keys(&self) -> bool {
        <Self as sealed::Ordered>::STRICT
    }
    fn visit(&self, _: &mut Execution, emit: impl FnMut(Self::Item)) {
        (self.0)().into_iter().for_each(emit)
    }
}
pub(super) fn addresses<C: Collection, I: IntoIterator, F: Fn() -> I>(
    _: &C,
    f: F,
) -> Plan<impl Expression<Item = I::Item> + UniqueKeys> {
    use crate::{Addressing as A, IterationOrder as O};
    const {
        assert!(matches!(
            (C::SHAPE.addressing, C::SHAPE.order),
            (A::Position, O::Position)
                | (A::UniqueId { .. }, O::AscendingId)
                | (A::UniqueKey, O::AscendingKey)
        ))
    };
    Plan(AddressSource(f))
}

struct Pairs<'a, K, V>(&'a [(K, V)]);
impl<K, V> sealed::Ordered for Pairs<'_, K, V> {
    type Proof = sealed::Weak;
}
impl<'a, K, V> Expression for Pairs<'a, K, V> {
    type Item = (&'a K, &'a V);
    fn visit(&self, _: &mut Execution, mut emit: impl FnMut(Self::Item)) {
        for (k, v) in self.0 {
            emit((k, v))
        }
    }
}
/// Check an existing order once. Equal keys need not have sorted payloads.
/// ```compile_fail
/// use persist_collections::logical::typed::ascending_pairs;
/// let _ = ascending_pairs(&[(1, 3), (1, 2)]).unwrap().execute_ordered();
/// ```
pub fn ascending_pairs<K: Ord, V>(
    xs: &[(K, V)],
) -> Option<Plan<impl Expression<Item = (&K, &V)> + AscendingKeys>> {
    xs.windows(2)
        .all(|w| w[0].0 <= w[1].0)
        .then_some(Plan(Pairs(xs)))
}

/// Equijoin on the first component. Only two strict inputs give strict output.
pub struct Merge<L, R>(pub(super) L, pub(super) R);
pub struct Both<A, B>(std::marker::PhantomData<(A, B)>);
impl<A: sealed::Level, B: sealed::Level> sealed::Level for Both<A, B> {
    const STRICT: bool = A::STRICT && B::STRICT;
}
pub trait AllStrict: sealed::Level {}
impl AllStrict for sealed::Strict {}
impl<A: AllStrict, B: AllStrict> AllStrict for Both<A, B> {}
impl<L: AscendingKeys, R: AscendingKeys> sealed::Ordered for Merge<L, R> {
    type Proof = Both<L::Proof, R::Proof>;
}

// The right cursor only advances. Revisiting equal keys costs exactly the
// number of output pairs, including duplicate occurrences on either side.
pub(super) fn merge<K: Ord + Clone, A: Clone, B: Clone>(
    left: Vec<(K, A)>,
    right: Vec<(K, B)>,
    mut emit: impl FnMut((K, (A, B))),
) {
    let mut start = 0;
    for (key, a) in left {
        while start < right.len() && right[start].0 < key {
            start += 1;
        }
        for (k, b) in &right[start..] {
            if *k != key {
                break;
            }
            emit((key.clone(), (a.clone(), b.clone())));
        }
    }
}
impl<L, R, K: Ord + Clone, A: Clone, B: Clone> Expression for Merge<L, R>
where
    L: Expression<Item = (K, A)> + AscendingKeys,
    R: Expression<Item = (K, B)> + AscendingKeys,
{
    type Item = (K, (A, B));
    fn strict_keys(&self) -> bool {
        Self::STRICT
    }
    fn describe(&self, b: &mut Builder) -> usize {
        let l = self.0.describe(b);
        let r = self.1.describe(b);
        b.add(Kind::Merge, self.properties(), vec![l, r])
    }
    fn visit(&self, run: &mut Execution, emit: impl FnMut(Self::Item)) {
        run.action();
        merge(collect(&self.0, run), collect(&self.1, run), emit)
    }
}
impl<L: Expression + AscendingKeys> Plan<L> {
    /// Merge already ordered inputs without sorting. Preserve left-major multiplicity.
    pub fn merge_join<R, K: Ord + Clone, A: Clone, B: Clone>(
        self,
        right: Plan<R>,
    ) -> Plan<Merge<L, R>>
    where
        L: Expression<Item = (K, A)>,
        R: Expression<Item = (K, B)> + AscendingKeys,
    {
        Plan(Merge(self.0, right.0))
    }
}
