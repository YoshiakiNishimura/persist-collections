//! Evidence concerns the first component. Nondecreasing keys alone say
//! nothing about the relative order of payloads within an equal-key run.
use super::*;
pub(super) mod sealed {
    pub trait Level {
        const STRICT: bool;
    }
    pub struct Strict;
    pub(crate) struct Weak;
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
    fn pull(&self) -> Option<impl Iterator<Item = Self::Item>> {
        Some((self.0)().into_iter())
    }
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
    fn pull(&self) -> Option<impl Iterator<Item = Self::Item>> {
        Some(self.0.iter().map(|(k, v)| (k, v)))
    }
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
pub struct Merge<L, R>(pub(super) L, pub(super) R, pub(super) bool);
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

// Retain only the right-hand equal run. Even after the last match,
// consume both inputs so a corrupt unmatched suffix cannot look successful.
pub(super) fn merge<K: Ord + Clone, A: Clone, B: Clone, E>(
    left: impl Iterator<Item = Result<(K, A), E>>,
    mut right: impl Iterator<Item = Result<(K, B), E>>,
    mut emit: impl FnMut((K, (A, B))),
) -> Result<(), E> {
    let mut head = right.next().transpose()?;
    let mut group = Vec::new();
    let mut prior = None;
    for item in left {
        let (key, a) = item?;
        if prior.as_ref() != Some(&key) {
            group.clear();
            while head.as_ref().is_some_and(|(k, _)| *k <= key) {
                let (k, b) = head.take().unwrap();
                if k == key {
                    group.push(b);
                }
                head = right.next().transpose()?;
            }
            prior = Some(key.clone());
        }
        for b in &group {
            emit((key.clone(), (a.clone(), b.clone())));
        }
    }
    for item in right {
        item?;
    }
    Ok(())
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
        if self.2 && !run.optimized && run.script.is_none() {
            run.report.joins.push((JoinStrategy::NestedLoop, None));
            let left = collect(&self.0, run);
            let right = collect(&self.1, run);
            let mut emit = emit;
            for (k, a) in left {
                for (other, b) in &right {
                    if &k == other {
                        emit((k.clone(), (a.clone(), b.clone())));
                    }
                }
            }
            return;
        }
        run.report.joins.push((JoinStrategy::Merge, None));
        if run.script.is_none()
            && let (Some(l), Some(r)) = (self.0.pull(), self.1.pull())
        {
            run.report.fused_stages += 2;
            return merge(l.map(Ok::<_, std::convert::Infallible>), r.map(Ok), emit).unwrap();
        }
        let l = collect(&self.0, run);
        let r = collect(&self.1, run);
        merge(
            l.into_iter().map(Ok::<_, std::convert::Infallible>),
            r.into_iter().map(Ok),
            emit,
        )
        .unwrap()
    }
}
impl<L: Expression + AscendingKeys> Plan<L> {
    /// Equate the proven first keys. Reference execution uses nested loops.
    /// Auto selects merge without projecting or rechecking either key order.
    pub fn join_keys<R, K: Ord + Clone, A: Clone, B: Clone>(
        self,
        right: Plan<R>,
    ) -> Plan<Merge<L, R>>
    where
        L: Expression<Item = (K, A)>,
        R: Expression<Item = (K, B)> + AscendingKeys,
    {
        Plan(Merge(self.0, right.0, true))
    }
    /// Merge already ordered inputs without sorting. Preserve left-major multiplicity.
    pub fn merge_join<R, K: Ord + Clone, A: Clone, B: Clone>(
        self,
        right: Plan<R>,
    ) -> Plan<Merge<L, R>>
    where
        L: Expression<Item = (K, A)>,
        R: Expression<Item = (K, B)> + AscendingKeys,
    {
        Plan(Merge(self.0, right.0, false))
    }
}

#[test]
fn pull_emits_before_end_and_checks_the_unmatched_tail() {
    use std::cell::Cell;
    let seen = Cell::new(0);
    let left = (0..100)
        .inspect(|_| seen.set(seen.get() + 1))
        .map(|k| Ok((k, k)));
    let right = [Ok((0, 1)), Ok((101, 2)), Err("tail")];
    let mut matches = 0;
    assert_eq!(
        merge(left, right.into_iter(), |_| {
            matches += 1;
            assert_eq!(seen.get(), 1)
        }),
        Err("tail")
    );
    assert_eq!(matches, 1);
}
