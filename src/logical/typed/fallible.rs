//! Streaming input with an explicit I/O boundary. A failed scan never
//! returns a partial answer. Callbacks must be pure, as for typed plans.
use super::{Execution, Expression, Filter, Groups, Plan, Prepared, Projection};
use crate::{ReadSession, SnapshotFormat};
use serde::de::DeserializeOwned;
use std::{collections::BTreeMap, io};

mod sealed {
    pub trait Ordered {}
}
/// Evidence that keys are unique and strictly increasing. A general map loses it.
pub trait UniqueKeys: sealed::Ordered {}
impl<E: sealed::Ordered> UniqueKeys for E {}
impl<E, F> sealed::Ordered for Groups<E, F> {}
impl<E: UniqueKeys, F> sealed::Ordered for Filter<E, F> {}
impl<E: UniqueKeys, F> sealed::Ordered for Projection<E, F, true> {}

/// Immutable result with a proven key order. Consume it to discard the witness.
#[derive(Debug, PartialEq, Eq)]
pub struct OrderedRows<K, V>(Vec<(K, V)>);
impl<K: Ord, V> OrderedRows<K, V> {
    pub fn get(&self, key: &K) -> Option<&V> {
        self.0
            .binary_search_by(|(k, _)| k.cmp(key))
            .ok()
            .map(|i| &self.0[i].1)
    }
    pub fn as_slice(&self) -> &[(K, V)] {
        &self.0
    }
    pub fn into_vec(self) -> Vec<(K, V)> {
        self.0
    }
    /// Borrow the verified output as a typed input without sorting again.
    pub fn plan(&self) -> Plan<impl Expression<Item = (&K, &V)> + UniqueKeys> {
        Plan(Borrowed(self))
    }
}
struct Borrowed<'a, K, V>(&'a OrderedRows<K, V>);
impl<K, V> sealed::Ordered for Borrowed<'_, K, V> {}
impl<'a, K, V> Expression for Borrowed<'a, K, V> {
    type Item = (&'a K, &'a V);
    fn visit(&self, _: &mut Execution, mut emit: impl FnMut(Self::Item)) {
        for (k, v) in &self.0.0 {
            emit((k, v));
        }
    }
}
impl<E: Expression + UniqueKeys> Plan<E> {
    /// Materialize without losing unique ordered keys.
    /// ```compile_fail
    /// use persist_collections::logical::typed::rows;
    /// let _ = rows(&[1,2]).group_by(|x| **x).map(|(_,v)| (0,v)).execute_ordered();
    /// ```
    pub fn execute_ordered<K: Ord, V>(&self) -> OrderedRows<K, V>
    where
        E: Expression<Item = (K, V)>,
    {
        OrderedRows(self.execute())
    }
}
impl<E: Expression + UniqueKeys> Prepared<'_, E> {
    pub fn execute_ordered<K: Ord, V>(&self) -> OrderedRows<K, V>
    where
        E: Expression<Item = (K, V)>,
    {
        OrderedRows(self.execute())
    }
}

/// Fallible counterpart of Expression. Only successful execution yields an answer.
pub trait TryExpression {
    type Item;
    fn try_visit(&mut self, emit: impl FnMut(Self::Item)) -> io::Result<()>;
}
pub struct TryPlan<E>(E);
struct Pinned<'a, K, V, F>(&'a mut ReadSession<K, V, F>, K, K);
impl<K, V, F> sealed::Ordered for Pinned<'_, K, V, F> {}
impl<K: Ord + Clone + DeserializeOwned, V: Clone + DeserializeOwned, F: SnapshotFormat>
    TryExpression for Pinned<'_, K, V, F>
{
    type Item = (K, V);
    fn try_visit(&mut self, mut emit: impl FnMut(Self::Item)) -> io::Result<()> {
        let mut prior = None;
        self.0.try_visit_range(&self.1, &self.2, |k, v| {
            if k < self.1 || k > self.2 || prior.as_ref().is_some_and(|p| p >= &k) {
                return Err(io::ErrorKind::InvalidData.into());
            }
            prior = Some(k.clone());
            emit((k, v));
            Ok(())
        })
    }
}
/// Inclusive bounds in one pinned generation. The session remains borrowed
/// through execution. Restriction and mapping stream directly from the reader.
pub fn try_scan<
    K: Ord + Clone + DeserializeOwned,
    V: Clone + DeserializeOwned,
    F: SnapshotFormat,
>(
    session: &mut ReadSession<K, V, F>,
    low: K,
    high: K,
) -> TryPlan<impl TryExpression<Item = (K, V)> + UniqueKeys + '_> {
    TryPlan(Pinned(session, low, high))
}
impl<E: TryExpression, P: Fn(&E::Item) -> bool> TryExpression for Filter<E, P> {
    type Item = E::Item;
    fn try_visit(&mut self, mut emit: impl FnMut(Self::Item)) -> io::Result<()> {
        self.0.try_visit(|x| {
            if (self.1)(&x) {
                emit(x)
            }
        })
    }
}
impl<E: TryExpression, F: Fn(E::Item) -> T, T, const KEEP: bool> TryExpression
    for Projection<E, F, KEEP>
{
    type Item = T;
    fn try_visit(&mut self, mut emit: impl FnMut(T)) -> io::Result<()> {
        self.0.try_visit(|x| emit((self.1)(x)))
    }
}
impl<E: TryExpression, K: Ord, F: Fn(&E::Item) -> K> TryExpression for Groups<E, F> {
    type Item = (K, Vec<E::Item>);
    fn try_visit(&mut self, mut emit: impl FnMut(Self::Item)) -> io::Result<()> {
        let mut buckets = BTreeMap::new();
        self.0
            .try_visit(|x| buckets.entry((self.1)(&x)).or_insert_with(Vec::new).push(x))?;
        buckets.into_iter().for_each(&mut emit);
        Ok(())
    }
}
impl<E: TryExpression> TryPlan<E> {
    pub fn restrict<P: Fn(&E::Item) -> bool>(self, p: P) -> TryPlan<Filter<E, P>> {
        TryPlan(Filter(self.0, p, None))
    }
    pub fn map<T>(self, f: impl Fn(E::Item) -> T) -> TryPlan<impl TryExpression<Item = T>> {
        TryPlan(Projection::<_, _, false>(self.0, f))
    }
    pub fn group_by<K: Ord>(
        self,
        key: impl Fn(&E::Item) -> K,
    ) -> TryPlan<Groups<E, impl Fn(&E::Item) -> K>> {
        TryPlan(Groups(self.0, key))
    }
    pub fn fold_groups<K, V, A: Clone>(
        self,
        init: A,
        step: impl Fn(A, V) -> A,
    ) -> TryPlan<Projection<E, impl Fn((K, Vec<V>)) -> (K, A), true>>
    where
        E: TryExpression<Item = (K, Vec<V>)>,
    {
        TryPlan(Projection(self.0, move |(k, values): (K, Vec<V>)| {
            (k, crate::fold(values, init.clone(), &step))
        }))
    }
    pub fn try_execute(mut self) -> io::Result<Vec<E::Item>> {
        let mut rows = Vec::new();
        self.0.try_visit(|x| rows.push(x))?;
        Ok(rows)
    }
    pub fn try_execute_ordered<K: Ord, V>(self) -> io::Result<OrderedRows<K, V>>
    where
        E: UniqueKeys + TryExpression<Item = (K, V)>,
    {
        self.try_execute().map(OrderedRows)
    }
}

#[test]
fn failed_input_never_returns_partial_totals() {
    struct Broken;
    impl TryExpression for Broken {
        type Item = (u32, u32);
        fn try_visit(&mut self, mut emit: impl FnMut(Self::Item)) -> io::Result<()> {
            emit((1, 3));
            Err(io::ErrorKind::UnexpectedEof.into())
        }
    }
    let err = TryPlan(Broken)
        .restrict(|_| true)
        .group_by(|x| x.0)
        .fold_groups(0, |a, x| a + x.1)
        .try_execute_ordered()
        .unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::UnexpectedEof);
}
