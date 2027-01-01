//! Streaming input with an explicit I/O boundary. A failed scan never
//! returns a partial answer. Callbacks must be pure, as for typed plans.
use super::{Execution, Expression, Filter, Groups, Plan, Prepared, Projection};
use crate::{ReadSession, SnapshotFormat};
use serde::de::DeserializeOwned;
use std::{collections::BTreeMap, io};

use super::{
    UniqueKeys,
    keys::{self, sealed},
};
use sealed::Ordered as _;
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
impl<K, V> sealed::Ordered for Borrowed<'_, K, V> {
    type Proof = sealed::Strict;
}
impl<'a, K, V> Expression for Borrowed<'a, K, V> {
    type Item = (&'a K, &'a V);
    fn pull(&self) -> Option<impl Iterator<Item = Self::Item>> {
        Some(self.0.0.iter().map(|(k, v)| (k, v)))
    }
    fn strict_keys(&self) -> bool {
        Self::STRICT
    }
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
    #[doc(hidden)]
    fn strict_keys(&self) -> bool {
        false
    }
    fn try_visit(&mut self, emit: impl FnMut(Self::Item)) -> io::Result<()>;
    /// Materializing fallback for blocking nodes. Errors never yield a partial input.
    fn try_pull(&mut self) -> impl Iterator<Item = io::Result<Self::Item>> + '_ {
        let mut rows = Vec::new();
        if let Err(e) = self.try_visit(|row| rows.push(Ok(row))) {
            rows.clear();
            rows.push(Err(e));
        }
        rows.into_iter()
    }
}
pub struct TryPlan<E>(E);
pub(super) type TryGroupFold<E, F> = TryPlan<Projection<E, F, true>>;
struct Pinned<'a, K, V, F>(
    &'a ReadSession<K, V, F>,
    K,
    K,
    usize,
    Option<&'a mut crate::LeafDensity>,
);
impl<K, V, F> sealed::Ordered for Pinned<'_, K, V, F> {
    type Proof = sealed::Strict;
}
impl<K: Ord + Clone + DeserializeOwned, V: Clone + DeserializeOwned, F: SnapshotFormat>
    TryExpression for Pinned<'_, K, V, F>
{
    type Item = (K, V);
    fn strict_keys(&self) -> bool {
        Self::STRICT
    }
    fn try_pull(&mut self) -> impl Iterator<Item = io::Result<Self::Item>> + '_ {
        self.0.cursor_observing(
            self.1.clone(),
            self.2.clone(),
            self.3,
            self.4.as_deref_mut(),
        )
    }
    fn try_visit(&mut self, emit: impl FnMut(Self::Item)) -> io::Result<()> {
        self.0
            .visit_pinned(&self.1, &self.2, self.3, self.4.as_deref_mut(), emit)
    }
}
/// Inclusive bounds in one pinned generation. The session remains borrowed
/// through execution. Restriction and mapping stream directly from the reader.
pub fn try_scan<
    K: Ord + Clone + DeserializeOwned,
    V: Clone + DeserializeOwned,
    F: SnapshotFormat,
>(
    session: &ReadSession<K, V, F>,
    low: K,
    high: K,
) -> TryPlan<impl TryExpression<Item = (K, V)> + UniqueKeys + '_> {
    try_scan_with_window(
        session,
        low,
        high,
        ReadSession::<K, V, F>::DEFAULT_CURSOR_WINDOW,
    )
}
/// Like `try_scan`, with a private read-ahead budget in bytes. Zero requests
/// page reads. See `ReadSession::cursor_with_window` for platform behavior.
pub fn try_scan_with_window<
    K: Ord + Clone + DeserializeOwned,
    V: Clone + DeserializeOwned,
    F: SnapshotFormat,
>(
    session: &ReadSession<K, V, F>,
    low: K,
    high: K,
    window_bytes: usize,
) -> TryPlan<impl TryExpression<Item = (K, V)> + UniqueKeys + '_> {
    TryPlan(Pinned(session, low, high, window_bytes, None))
}
/// Estimates only affect read-ahead. Supply the first profitable row count
/// from measurements on this workload and a per-input byte budget.
#[derive(Clone, Copy)]
pub struct ScanEstimate<'a> {
    pub rows: usize,
    pub break_even_rows: usize,
    pub budget: usize,
    pub density: &'a crate::LeafDensity,
}
impl<'a> ScanEstimate<'a> {
    /// Size by leaf density even for short nonempty ranges. Set
    /// break_even_rows only when a measured crossover warrants it.
    pub fn new(rows: usize, budget: usize, density: &'a crate::LeafDensity) -> Self {
        Self {
            rows,
            break_even_rows: 0,
            budget,
            density,
        }
    }
}
impl crate::Auto {
    pub fn scan_window(self, generation: u64, estimate: ScanEstimate<'_>) -> usize {
        if estimate.rows < estimate.break_even_rows {
            return 0;
        }
        estimate
            .density
            .window(generation, estimate.rows, estimate.budget)
    }
    /// Train the next plan on complete interior leaves after successful
    /// exhaustion of this input. Each join side needs its own estimator.
    /// A dropped or failed input supplies no sample.
    pub fn try_scan_learning<
        'a,
        K: Ord + Clone + DeserializeOwned,
        V: Clone + DeserializeOwned,
        F: SnapshotFormat,
    >(
        self,
        session: &'a ReadSession<K, V, F>,
        low: K,
        high: K,
        rows: usize,
        budget: usize,
        density: &'a mut crate::LeafDensity,
    ) -> TryPlan<impl TryExpression<Item = (K, V)> + UniqueKeys + 'a> {
        let window = self.scan_window(
            session.generation(),
            ScanEstimate::new(rows, budget, density),
        );
        TryPlan(Pinned(session, low, high, window, Some(density)))
    }
    /// Plan once against a pinned generation. Estimates never truncate the interval.
    pub fn try_scan<
        'a,
        K: Ord + Clone + DeserializeOwned,
        V: Clone + DeserializeOwned,
        F: SnapshotFormat,
    >(
        self,
        session: &'a ReadSession<K, V, F>,
        low: K,
        high: K,
        estimate: ScanEstimate<'_>,
    ) -> TryPlan<impl TryExpression<Item = (K, V)> + UniqueKeys + 'a> {
        try_scan_with_window(
            session,
            low,
            high,
            self.scan_window(session.generation(), estimate),
        )
    }
}
impl<E: TryExpression, P: Fn(&E::Item) -> bool> TryExpression for Filter<E, P> {
    type Item = E::Item;
    fn strict_keys(&self) -> bool {
        self.0.strict_keys()
    }
    fn try_pull(&mut self) -> impl Iterator<Item = io::Result<Self::Item>> + '_ {
        self.0.try_pull().filter(|item| match item {
            Ok(row) => (self.1)(row),
            Err(_) => true,
        })
    }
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
    fn strict_keys(&self) -> bool {
        KEEP && self.0.strict_keys()
    }
    fn try_pull(&mut self) -> impl Iterator<Item = io::Result<Self::Item>> + '_ {
        self.0.try_pull().map(|item| item.map(&self.1))
    }
    fn try_visit(&mut self, mut emit: impl FnMut(T)) -> io::Result<()> {
        self.0.try_visit(|x| emit((self.1)(x)))
    }
}
impl<E: TryExpression, K: Ord, F: Fn(&E::Item) -> K> TryExpression for Groups<E, F> {
    type Item = (K, Vec<E::Item>);
    fn strict_keys(&self) -> bool {
        Self::STRICT
    }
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
    ) -> TryGroupFold<E, impl Fn(super::Group<K, V>) -> (K, A)>
    where
        E: TryExpression<Item = (K, Vec<V>)>,
    {
        TryPlan(Projection(self.0, move |(k, values): (K, Vec<V>)| {
            (k, crate::fold(values, init.clone(), &step))
        }))
    }
    pub fn properties(&self) -> super::laws::Properties {
        keys::row_facts(self.0.strict_keys())
    }
    /// A failed traversal discards the accumulator.
    pub fn try_fold<A>(mut self, init: A, step: impl Fn(A, E::Item) -> A) -> io::Result<A> {
        let mut acc = Some(init);
        self.0
            .try_visit(|x| acc = Some(step(acc.take().unwrap(), x)))?;
        Ok(acc.unwrap())
    }
    pub fn try_count(self) -> io::Result<usize> {
        self.try_fold(0, |n, _| n + 1)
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
    assert_eq!(
        TryPlan(Broken).try_count().unwrap_err().kind(),
        io::ErrorKind::UnexpectedEof
    );
    let left = TryPlan(Broken).group_by(|x| x.0);
    let right = TryPlan(Broken).group_by(|x| x.0);
    assert_eq!(
        left.merge_join(right)
            .try_execute_ordered()
            .unwrap_err()
            .kind(),
        io::ErrorKind::UnexpectedEof
    );
    let err = TryPlan(Broken)
        .restrict(|_| true)
        .group_by(|x| x.0)
        .fold_groups(0, |a, x| a + x.1)
        .try_execute_ordered()
        .unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::UnexpectedEof);
}

impl<L, R, K: Ord + Clone, A: Clone, B: Clone> TryExpression for keys::Merge<L, R>
where
    L: TryExpression<Item = (K, A)> + super::AscendingKeys,
    R: TryExpression<Item = (K, B)> + super::AscendingKeys,
{
    type Item = (K, (A, B));
    fn strict_keys(&self) -> bool {
        Self::STRICT
    }
    fn try_visit(&mut self, emit: impl FnMut(Self::Item)) -> io::Result<()> {
        keys::merge(self.0.try_pull(), self.1.try_pull(), emit)
    }
}
impl<L: TryExpression + super::AscendingKeys> TryPlan<L> {
    pub fn merge_join<R, K: Ord + Clone, A: Clone, B: Clone>(
        self,
        right: TryPlan<R>,
    ) -> TryPlan<keys::Merge<L, R>>
    where
        L: TryExpression<Item = (K, A)>,
        R: TryExpression<Item = (K, B)> + super::AscendingKeys,
    {
        TryPlan(keys::Merge(self.0, right.0, false))
    }
}
