//! Group equal keys and select the highest scoring entries.
use persist_collections_proof_kernel::ranking;
use std::{iter::Peekable, vec::IntoIter};

struct Groups<T> {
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
            .next_if(|x| Some(x) == self.current.as_ref())
            .is_some()
    }

    fn emit(&mut self, count: u64) {
        self.output
            .push((self.current.take().expect("started run"), count));
    }
}

/// Count occurrences of each key, returning distinct keys in ascending order.
/// Consumes the input and sorts it in O(n log n) time.
pub fn frequencies<T: Ord>(values: impl IntoIterator<Item = T>) -> Vec<(T, u64)> {
    let mut values: Vec<_> = values.into_iter().collect();
    values.sort_unstable();
    let mut groups = Groups {
        input: values.into_iter().peekable(),
        current: None,
        output: Vec::new(),
    };
    ranking::frequencies(&mut groups);
    groups.output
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
