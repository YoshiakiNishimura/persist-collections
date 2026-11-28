use crate::{PersistentBPlusTree, PersistentRedBlackTree};
use std::{cmp::Ordering, ops::RangeBounds, sync::Arc};

const DEFAULT_BUFFER_LIMIT: usize = 64;

enum Change<V> {
    Put(Arc<V>),
    Delete,
}

impl<V> Clone for Change<V> {
    fn clone(&self) -> Self {
        match self {
            Self::Put(value) => Self::Put(value.clone()),
            Self::Delete => Self::Delete,
        }
    }
}

/// A persistent buffered ordered map.
///
/// Updates first enter an immutable red-black tree and are applied in a batch
/// to an immutable B+ tree when the configured limit is reached. This is a
/// practical two-level member of the buffered-search-tree family and a useful
/// experiment for choosing B-epsilon parameters. It deliberately does not
/// claim the multi-level I/O bound of the full B-epsilon construction.
#[must_use = "updates return a new tree version; the original remains unchanged"]
pub struct PersistentBufferedTree<K, V> {
    base: PersistentBPlusTree<K, Arc<V>>,
    changes: PersistentRedBlackTree<K, Change<V>>,
    len: usize,
    buffer_limit: usize,
}

pub struct BufferedTreeIter<'a, K, V> {
    entries: std::vec::IntoIter<(&'a K, &'a V)>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BufferedTreeStats {
    pub entries: usize,
    pub buffered_changes: usize,
    pub base_leaf_pages: usize,
    pub base_branch_pages: usize,
    pub base_height: usize,
}

impl<K, V> Clone for PersistentBufferedTree<K, V> {
    fn clone(&self) -> Self {
        Self {
            base: self.base.clone(),
            changes: self.changes.clone(),
            len: self.len,
            buffer_limit: self.buffer_limit,
        }
    }
}

impl<K, V> Default for PersistentBufferedTree<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> PersistentBufferedTree<K, V> {
    pub const fn new() -> Self {
        Self::with_buffer_limit(DEFAULT_BUFFER_LIMIT)
    }

    pub const fn with_buffer_limit(buffer_limit: usize) -> Self {
        Self {
            base: PersistentBPlusTree::new(),
            changes: PersistentRedBlackTree::new(),
            len: 0,
            buffer_limit,
        }
    }

    pub const fn len(&self) -> usize {
        self.len
    }

    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub const fn buffer_limit(&self) -> usize {
        self.buffer_limit
    }

    pub fn stats(&self) -> BufferedTreeStats {
        let base = self.base.stats();
        BufferedTreeStats {
            entries: self.len,
            buffered_changes: self.changes.len(),
            base_leaf_pages: base.leaf_pages,
            base_branch_pages: base.branch_pages,
            base_height: base.height,
        }
    }
}

impl<K: Ord, V> PersistentBufferedTree<K, V> {
    pub(crate) fn get(&self, key: &K) -> Option<&V> {
        match self.changes.get(key) {
            Some(Change::Put(value)) => Some(value.as_ref()),
            Some(Change::Delete) => None,
            None => self.base.get(key).map(Arc::as_ref),
        }
    }

    pub(crate) fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    pub(crate) fn iter(&self) -> BufferedTreeIter<'_, K, V> {
        let mut base = self.base.iter().peekable();
        let mut changes = self.changes.iter().peekable();
        let mut entries = Vec::with_capacity(self.len);
        loop {
            match (base.peek(), changes.peek()) {
                (Some((base_key, _)), Some((change_key, _))) => match base_key.cmp(change_key) {
                    Ordering::Less => {
                        let (key, value) = base.next().expect("peeked base entry");
                        entries.push((key, value.as_ref()));
                    }
                    Ordering::Greater => {
                        let (key, change) = changes.next().expect("peeked change");
                        if let Change::Put(value) = change {
                            entries.push((key, value.as_ref()));
                        }
                    }
                    Ordering::Equal => {
                        base.next();
                        let (key, change) = changes.next().expect("peeked change");
                        if let Change::Put(value) = change {
                            entries.push((key, value.as_ref()));
                        }
                    }
                },
                (Some(_), None) => {
                    entries.extend(base.map(|(key, value)| (key, value.as_ref())));
                    break;
                }
                (None, Some(_)) => {
                    entries.extend(changes.filter_map(|(key, change)| match change {
                        Change::Put(value) => Some((key, value.as_ref())),
                        Change::Delete => None,
                    }));
                    break;
                }
                (None, None) => break,
            }
        }
        BufferedTreeIter {
            entries: entries.into_iter(),
        }
    }

    pub(crate) fn visit_range<'a, R, F>(&'a self, bounds: R, mut visitor: F)
    where
        R: RangeBounds<K>,
        F: FnMut(&'a K, &'a V),
    {
        for (key, value) in self.iter() {
            if bounds.contains(key) {
                visitor(key, value);
            }
        }
    }
}

impl<K: Clone + Ord, V> PersistentBufferedTree<K, V> {
    pub(crate) fn with_inserted(&self, key: K, value: V) -> Self {
        let added = !self.contains_key(&key);
        let mut next = Self {
            base: self.base.clone(),
            changes: self
                .changes
                .with_inserted(key, Change::Put(Arc::new(value))),
            len: self.len + usize::from(added),
            buffer_limit: self.buffer_limit,
        };
        if next.buffer_limit == 0 || next.changes.len() >= next.buffer_limit {
            next = next.flushed();
        }
        next
    }

    pub(crate) fn without(&self, key: &K) -> Self {
        if !self.contains_key(key) {
            return self.clone();
        }
        let mut next = Self {
            base: self.base.clone(),
            changes: self.changes.with_inserted(key.clone(), Change::Delete),
            len: self.len - 1,
            buffer_limit: self.buffer_limit,
        };
        if next.buffer_limit == 0 || next.changes.len() >= next.buffer_limit {
            next = next.flushed();
        }
        next
    }

    /// Apply every buffered update to the B+ base and return a clean version.
    pub fn flushed(&self) -> Self {
        let mut base = self.base.clone();
        for (key, change) in self.changes.iter() {
            base = match change {
                Change::Put(value) => base.with_inserted(key.clone(), value.clone()),
                Change::Delete => base.without(key),
            };
        }
        Self {
            base,
            changes: PersistentRedBlackTree::new(),
            len: self.len,
            buffer_limit: self.buffer_limit,
        }
    }
}

impl<'a, K, V> Iterator for BufferedTreeIter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        self.entries.next()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    #[test]
    fn buffered_and_flushed_versions_have_identical_meaning() {
        let mut tree = PersistentBufferedTree::with_buffer_limit(37);
        let empty = tree.clone();
        let mut expected = BTreeMap::new();
        for index in 0..2_000_i32 {
            let key = (index * 211) % 1237;
            tree = tree.with_inserted(key, index);
            expected.insert(key, index);
        }
        for key in (0..1237).step_by(5) {
            tree = tree.without(&key);
            expected.remove(&key);
        }
        let flushed = tree.flushed();
        let expected = expected.into_iter().collect::<Vec<_>>();
        assert!(empty.is_empty());
        assert_eq!(
            tree.iter()
                .map(|(key, value)| (*key, *value))
                .collect::<Vec<_>>(),
            expected
        );
        assert_eq!(
            flushed
                .iter()
                .map(|(key, value)| (*key, *value))
                .collect::<Vec<_>>(),
            expected
        );
        assert_eq!(flushed.stats().buffered_changes, 0);
    }

    #[test]
    fn zero_limit_flushes_every_change() {
        let tree = PersistentBufferedTree::with_buffer_limit(0).with_inserted(1, "one");
        assert_eq!(tree.get(&1), Some(&"one"));
        assert_eq!(tree.stats().buffered_changes, 0);
    }
}
