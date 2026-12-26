//! Group equal keys and select the highest scoring entries.
use persist_collections_proof_kernel::ranking;
use std::{iter::Peekable, vec::IntoIter};

pub(crate) struct Groups<T> {
    input: Peekable<IntoIter<T>>,
    current: Option<T>,
    output: Vec<(T, u64)>,
}

impl<T: Ord> ranking::Runs for Groups<T> {
    fn start(&mut self) -> bool {
        self.current = self.input.next();
        self.current.is_some()
    }

    fn consume_equal(&mut self) -> bool {
        self.input
            .next_if(|x| self.current.as_ref().is_some_and(|key| key.cmp(x).is_eq()))
            .is_some()
    }

    fn emit(&mut self, count: u64) {
        self.output
            .push((self.current.take().expect("started run"), count));
    }
}

impl<K: Ord, V, F: Fn(&(K, V), &(K, V)) -> std::cmp::Ordering> ranking::Keyed
    for crate::sorting::Run<'_, (K, V), F>
{
    type Keys = Groups<K>;
    type Values = Vec<V>;

    fn separate(self) -> (Self::Keys, Self::Values) {
        let (keys, values): (Vec<_>, Vec<_>) = self.values.into_iter().unzip();
        (
            Groups {
                input: keys.into_iter().peekable(),
                current: None,
                output: Vec::new(),
            },
            values,
        )
    }
}

/// Nonempty equivalence classes in ascending key order, with one flat payload.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Grouped<K, V> {
    counts: Vec<(K, u64)>,
    values: Vec<V>,
}

impl<K, V> Grouped<K, V> {
    /// Borrow each class without allocating a separate vector for it.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&K, &[V])> {
        let mut rest = self.values.as_slice();
        self.counts.iter().map(move |(key, n)| {
            let (class, tail) = rest.split_at(*n as usize);
            rest = tail;
            (key, class)
        })
    }

    /// One key and multiplicity per class.
    pub fn counts(&self) -> &[(K, u64)] {
        &self.counts
    }

    /// Consume stable classes without requiring keys or rows to implement Clone.
    pub fn into_groups(self) -> impl ExactSizeIterator<Item = (K, Vec<V>)> {
        let mut values = self.values.into_iter();
        self.counts
            .into_iter()
            .map(move |(key, n)| (key, values.by_ref().take(n as usize).collect()))
    }

    /// Consume the partition, retaining all elements in group order.
    pub fn into_values(self) -> Vec<V> {
        self.values
    }
}

fn partition<K: Ord, V>(pairs: Vec<(K, V)>) -> Grouped<K, V> {
    let len = pairs.len();
    let compare = |a: &(K, V), b: &(K, V)| a.0.cmp(&b.0);
    let (groups, values) = ranking::group_by(
        crate::sorting::Run {
            values: pairs,
            compare: &compare,
        },
        len,
    );
    Grouped {
        counts: groups.output,
        values,
    }
}

/// Group by equality of the projected key. The projection is evaluated once
/// per input. Equal keys preserve input order. No Clone bound is needed.
pub fn group_by<V, K: Ord>(
    values: impl IntoIterator<Item = V>,
    key: impl Fn(&V) -> K,
) -> Grouped<K, V> {
    partition(crate::map(values, |v| (key(&v), v)).collect())
}

/// Group by identity, retaining only keys and multiplicities. The unit payload
/// takes no storage, even for keys that cannot be cloned.
pub fn frequencies<T: Ord>(values: impl IntoIterator<Item = T>) -> Vec<(T, u64)> {
    partition(crate::map(values, |x| (x, ())).collect()).counts
}

struct Cursor<'a, T> {
    best: &'a mut Vec<(T, u64)>,
    item: Option<(T, u64)>,
    pos: usize,
}

impl<T: Ord> ranking::Ranking for Cursor<'_, T> {
    fn current(&self) -> Option<(u64, bool)> {
        let (key, score) = self.best.get(self.pos)?;
        Some((*score, self.item.as_ref()?.0 <= *key))
    }
    fn advance(&mut self) {
        self.pos += 1;
    }
    fn insert(&mut self) {
        self.best
            .insert(self.pos, self.item.take().expect("one insertion per offer"));
    }
    fn remove_last(&mut self) {
        self.best.pop();
    }
}

/// Select up to k entries by descending score, then ascending key.
/// Repeated keys remain separate. Use frequencies first to group them.
/// Uses O(k) storage and O(n * (k + 1)) time, intended for small k.
pub fn top_k<T: Ord>(values: impl IntoIterator<Item = (T, u64)>, k: usize) -> Vec<(T, u64)> {
    let mut best = Vec::new();
    for (key, score) in values {
        let len = best.len();
        let mut cursor = Cursor {
            best: &mut best,
            item: Some((key, score)),
            pos: 0,
        };
        ranking::offer(&mut cursor, score, len, k);
    }
    best
}
