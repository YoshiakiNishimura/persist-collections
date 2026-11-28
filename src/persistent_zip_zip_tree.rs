use std::{
    hash::{Hash, Hasher},
    ops::RangeBounds,
    sync::Arc,
};

type Link<K, V> = Option<Arc<Node<K, V>>>;

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Rank(u32, u64);

struct Node<K, V> {
    key: K,
    value: Arc<V>,
    rank: Rank,
    left: Link<K, V>,
    right: Link<K, V>,
    len: usize,
}

/// An immutable zip-zip tree whose rank is derived from each key.
///
/// A stable rank makes the shape depend on the key set rather than insertion
/// order. Operations have expected logarithmic cost when key hashes are well
/// distributed. Unlike a red-black tree this is a randomized, expected bound.
#[must_use = "updates return a new tree version; the original remains unchanged"]
pub struct PersistentZipZipTree<K, V> {
    root: Link<K, V>,
}

pub struct ZipZipTreeIter<'a, K, V> {
    stack: Vec<&'a Node<K, V>>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ZipZipTreeStats {
    pub entries: usize,
    pub height: usize,
}

impl<K, V> Clone for PersistentZipZipTree<K, V> {
    fn clone(&self) -> Self {
        Self {
            root: self.root.clone(),
        }
    }
}

impl<K, V> Default for PersistentZipZipTree<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> PersistentZipZipTree<K, V> {
    pub const fn new() -> Self {
        Self { root: None }
    }

    pub fn len(&self) -> usize {
        size(&self.root)
    }

    pub fn is_empty(&self) -> bool {
        self.root.is_none()
    }

    pub fn iter(&self) -> ZipZipTreeIter<'_, K, V> {
        ZipZipTreeIter::new(self.root.as_deref())
    }

    pub fn stats(&self) -> ZipZipTreeStats {
        ZipZipTreeStats {
            entries: self.len(),
            height: height(self.root.as_deref()),
        }
    }
}

impl<K: Ord, V> PersistentZipZipTree<K, V> {
    pub fn get(&self, key: &K) -> Option<&V> {
        let mut current = self.root.as_deref();
        while let Some(node) = current {
            current = match key.cmp(&node.key) {
                std::cmp::Ordering::Less => node.left.as_deref(),
                std::cmp::Ordering::Greater => node.right.as_deref(),
                std::cmp::Ordering::Equal => return Some(node.value.as_ref()),
            };
        }
        None
    }

    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    pub fn visit_range<R, F>(&self, bounds: R, mut visitor: F)
    where
        R: RangeBounds<K>,
        F: FnMut(&K, &V),
    {
        visit_range(self.root.as_deref(), &bounds, &mut visitor);
    }
}

impl<K: Clone + Hash + Ord, V> PersistentZipZipTree<K, V> {
    pub fn with_inserted(&self, key: K, value: V) -> Self {
        Self {
            root: Some(insert(self.root.as_ref(), key, Arc::new(value))),
        }
    }

    pub fn without(&self, key: &K) -> Self {
        let (root, removed) = remove(self.root.as_ref(), key);
        if removed { Self { root } } else { self.clone() }
    }
}

impl<'a, K, V> ZipZipTreeIter<'a, K, V> {
    fn new(root: Option<&'a Node<K, V>>) -> Self {
        let mut iterator = Self { stack: Vec::new() };
        iterator.push_left(root);
        iterator
    }

    fn push_left(&mut self, mut current: Option<&'a Node<K, V>>) {
        while let Some(node) = current {
            self.stack.push(node);
            current = node.left.as_deref();
        }
    }
}

impl<'a, K, V> Iterator for ZipZipTreeIter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        let node = self.stack.pop()?;
        self.push_left(node.right.as_deref());
        Some((&node.key, node.value.as_ref()))
    }
}

fn size<K, V>(link: &Link<K, V>) -> usize {
    link.as_ref().map_or(0, |node| node.len)
}

fn node<K, V>(
    key: K,
    value: Arc<V>,
    rank: Rank,
    left: Link<K, V>,
    right: Link<K, V>,
) -> Arc<Node<K, V>> {
    Arc::new(Node {
        len: 1 + size(&left) + size(&right),
        key,
        value,
        rank,
        left,
        right,
    })
}

fn copy_node<K: Clone, V>(
    source: &Node<K, V>,
    left: Link<K, V>,
    right: Link<K, V>,
) -> Arc<Node<K, V>> {
    node(
        source.key.clone(),
        source.value.clone(),
        source.rank,
        left,
        right,
    )
}

fn priority_above<K: Ord>(rank: Rank, key: &K, node: &Node<K, impl Sized>) -> bool {
    rank > node.rank || rank == node.rank && key > &node.key
}

fn insert<K: Clone + Hash + Ord, V>(
    root: Option<&Arc<Node<K, V>>>,
    key: K,
    value: Arc<V>,
) -> Arc<Node<K, V>> {
    let Some(root) = root else {
        return node(key.clone(), value, rank_for(&key), None, None);
    };
    match key.cmp(&root.key) {
        std::cmp::Ordering::Equal => {
            node(key, value, root.rank, root.left.clone(), root.right.clone())
        }
        ordering => {
            let rank = rank_for(&key);
            if priority_above(rank, &key, root) {
                let (left, right) = split(Some(root.clone()), &key);
                node(key, value, rank, left, right)
            } else if ordering == std::cmp::Ordering::Less {
                copy_node(
                    root,
                    Some(insert(root.left.as_ref(), key, value)),
                    root.right.clone(),
                )
            } else {
                copy_node(
                    root,
                    root.left.clone(),
                    Some(insert(root.right.as_ref(), key, value)),
                )
            }
        }
    }
}

fn split<K: Clone + Ord, V>(root: Link<K, V>, key: &K) -> (Link<K, V>, Link<K, V>) {
    let Some(root) = root else {
        return (None, None);
    };
    if &root.key < key {
        let (middle, right) = split(root.right.clone(), key);
        (Some(copy_node(&root, root.left.clone(), middle)), right)
    } else {
        let (left, middle) = split(root.left.clone(), key);
        (left, Some(copy_node(&root, middle, root.right.clone())))
    }
}

fn remove<K: Clone + Ord, V>(root: Option<&Arc<Node<K, V>>>, key: &K) -> (Link<K, V>, bool) {
    let Some(root) = root else {
        return (None, false);
    };
    match key.cmp(&root.key) {
        std::cmp::Ordering::Less => {
            let (left, removed) = remove(root.left.as_ref(), key);
            if removed {
                (Some(copy_node(root, left, root.right.clone())), true)
            } else {
                (Some(root.clone()), false)
            }
        }
        std::cmp::Ordering::Greater => {
            let (right, removed) = remove(root.right.as_ref(), key);
            if removed {
                (Some(copy_node(root, root.left.clone(), right)), true)
            } else {
                (Some(root.clone()), false)
            }
        }
        std::cmp::Ordering::Equal => (merge(root.left.clone(), root.right.clone()), true),
    }
}

fn merge<K: Clone + Ord, V>(left: Link<K, V>, right: Link<K, V>) -> Link<K, V> {
    match (left, right) {
        (None, right) => right,
        (left, None) => left,
        (Some(left), Some(right)) => {
            if priority_above(left.rank, &left.key, &right) {
                let merged = merge(left.right.clone(), Some(right));
                Some(copy_node(&left, left.left.clone(), merged))
            } else {
                let merged = merge(Some(left), right.left.clone());
                Some(copy_node(&right, merged, right.right.clone()))
            }
        }
    }
}

fn height<K, V>(node: Option<&Node<K, V>>) -> usize {
    node.map_or(0, |node| {
        1 + height(node.left.as_deref()).max(height(node.right.as_deref()))
    })
}

fn visit_range<K: Ord, V, R: RangeBounds<K>, F: FnMut(&K, &V)>(
    node: Option<&Node<K, V>>,
    bounds: &R,
    visitor: &mut F,
) {
    let Some(node) = node else { return };
    let below_start = match bounds.start_bound() {
        std::ops::Bound::Included(start) => &node.key < start,
        std::ops::Bound::Excluded(start) => &node.key <= start,
        std::ops::Bound::Unbounded => false,
    };
    let above_end = match bounds.end_bound() {
        std::ops::Bound::Included(end) => &node.key > end,
        std::ops::Bound::Excluded(end) => &node.key >= end,
        std::ops::Bound::Unbounded => false,
    };
    if !below_start {
        visit_range(node.left.as_deref(), bounds, visitor);
    }
    if !below_start && !above_end {
        visitor(&node.key, node.value.as_ref());
    }
    if !above_end {
        visit_range(node.right.as_deref(), bounds, visitor);
    }
}

struct StableHasher(u64);

impl StableHasher {
    fn with_salt(salt: u64) -> Self {
        let mut hasher = Self(0xcbf2_9ce4_8422_2325);
        hasher.write_u64(salt);
        hasher
    }
}

impl Hasher for StableHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.0 ^= u64::from(*byte);
            self.0 = self.0.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
}

fn rank_for<K: Hash>(key: &K) -> Rank {
    let mut first = StableHasher::with_salt(0x7a69_702d_7a69_702d);
    key.hash(&mut first);
    let first = first.finish();
    let mut second = StableHasher::with_salt(0x7472_6565_2d72_616e);
    key.hash(&mut second);
    Rank(first.trailing_zeros(), second.finish())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    #[test]
    fn randomized_shape_preserves_ordered_map_semantics() {
        let mut tree = PersistentZipZipTree::new();
        let old = tree.clone();
        let mut expected = BTreeMap::new();
        for index in 0..2_500_i32 {
            let key = (index * 191) % 1597;
            tree = tree.with_inserted(key, index);
            expected.insert(key, index);
        }
        for key in (0..1597).step_by(4) {
            tree = tree.without(&key);
            expected.remove(&key);
        }
        assert!(old.is_empty());
        assert_eq!(
            tree.iter()
                .map(|(key, value)| (*key, *value))
                .collect::<Vec<_>>(),
            expected.into_iter().collect::<Vec<_>>()
        );
        assert!(tree.stats().height < 100);
    }

    #[test]
    fn insertion_order_does_not_change_shape_height() {
        let ascending = (0..1_000).fold(PersistentZipZipTree::new(), |tree, key| {
            tree.with_inserted(key, key)
        });
        let descending = (0..1_000)
            .rev()
            .fold(PersistentZipZipTree::new(), |tree, key| {
                tree.with_inserted(key, key)
            });
        assert_eq!(ascending.stats(), descending.stats());
        assert_eq!(
            ascending.iter().collect::<Vec<_>>(),
            descending.iter().collect::<Vec<_>>()
        );
    }
}
