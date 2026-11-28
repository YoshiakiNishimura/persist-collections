use serde::{Deserialize, Deserializer, Serialize, Serializer, de::Error as _};
use std::{
    ops::{Bound, RangeBounds},
    sync::Arc,
};

const FANOUT: usize = 16;
type SharedNode<K, V> = Arc<Node<K, V>>;
type Split<K, V> = (SharedNode<K, V>, Option<SharedNode<K, V>>);

/// An immutable B+ tree over a totally ordered key set.
///
/// Updating the tree returns a new root and leaves the original tree readable.
/// Unchanged pages are shared between versions. This is persistence in the
/// data-structure sense; it does not imply that either version is stored on
/// durable media.
#[must_use = "updates return a new tree version; the original remains unchanged"]
pub struct PersistentBPlusTree<K, V> {
    root: Option<SharedNode<K, V>>,
    len: usize,
}

enum Node<K, V> {
    Leaf(Vec<Entry<K, V>>),
    Branch(Vec<Child<K, V>>),
}

struct Entry<K, V> {
    key: K,
    value: Arc<V>,
}

struct Child<K, V> {
    first: K,
    node: SharedNode<K, V>,
}

struct Insertion<K, V> {
    left: SharedNode<K, V>,
    right: Option<SharedNode<K, V>>,
    added: bool,
}

/// Structural statistics for one B+ tree version.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BPlusTreeStats {
    pub entries: usize,
    pub leaf_pages: usize,
    pub branch_pages: usize,
    pub height: usize,
}

/// An ascending traversal of one immutable B+ tree version.
pub struct BPlusTreeIter<'a, K, V> {
    stack: Vec<Frame<'a, K, V>>,
}

enum Frame<'a, K, V> {
    Leaf {
        entries: &'a [Entry<K, V>],
        next: usize,
    },
    Branch {
        children: &'a [Child<K, V>],
        next: usize,
    },
}

impl<K, V> Clone for PersistentBPlusTree<K, V> {
    fn clone(&self) -> Self {
        Self {
            root: self.root.clone(),
            len: self.len,
        }
    }
}

impl<K, V> Default for PersistentBPlusTree<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Serialize, V: Serialize> Serialize for PersistentBPlusTree<K, V> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.iter().collect::<Vec<_>>().serialize(serializer)
    }
}

impl<'de, K, V> Deserialize<'de> for PersistentBPlusTree<K, V>
where
    K: Clone + Ord + Deserialize<'de>,
    V: Deserialize<'de>,
{
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let entries = Vec::<(K, V)>::deserialize(deserializer)?;
        if entries.windows(2).any(|pair| pair[0].0 >= pair[1].0) {
            return Err(D::Error::custom(
                "persistent B+ tree entries are not strictly ordered",
            ));
        }
        let mut tree = Self::new();
        for (key, value) in entries {
            tree = tree.with_inserted(key, value);
        }
        Ok(tree)
    }
}

impl<K, V> PersistentBPlusTree<K, V> {
    /// Construct the empty finite partial function.
    pub const fn new() -> Self {
        Self { root: None, len: 0 }
    }

    pub const fn len(&self) -> usize {
        self.len
    }

    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Traverse this version in ascending key order.
    pub(crate) fn iter(&self) -> BPlusTreeIter<'_, K, V> {
        BPlusTreeIter::new(self.root.as_deref())
    }

    /// Count pages reachable from this version and report its height.
    pub fn stats(&self) -> BPlusTreeStats {
        let Some(root) = self.root.as_deref() else {
            return BPlusTreeStats {
                entries: 0,
                leaf_pages: 0,
                branch_pages: 0,
                height: 0,
            };
        };
        let mut stats = BPlusTreeStats {
            entries: self.len,
            leaf_pages: 0,
            branch_pages: 0,
            height: 0,
        };
        collect_stats(root, 1, &mut stats);
        stats
    }
}

impl<K: Ord, V> PersistentBPlusTree<K, V> {
    pub(crate) fn get(&self, key: &K) -> Option<&V> {
        let mut node = self.root.as_deref()?;
        loop {
            match node {
                Node::Leaf(entries) => {
                    let position = entries.binary_search_by(|entry| entry.key.cmp(key)).ok()?;
                    return Some(entries[position].value.as_ref());
                }
                Node::Branch(children) => {
                    node = children[child_index(children, key)].node.as_ref();
                }
            }
        }
    }

    /// Visit one key interval without traversing entries before that interval.
    pub(crate) fn visit_range<'a, R, F>(&'a self, bounds: R, mut visitor: F)
    where
        R: RangeBounds<K>,
        F: FnMut(&'a K, &'a V),
    {
        if let Some(root) = self.root.as_deref() {
            visit_range(root, &bounds, &mut visitor);
        }
    }
}

impl<K: Clone + Ord, V> PersistentBPlusTree<K, V> {
    /// Return a new version in which `key` maps to `value`.
    ///
    /// An existing mapping is replaced. The original version is unchanged.
    pub(crate) fn with_inserted(&self, key: K, value: V) -> Self {
        let value = Arc::new(value);
        let (root, added) = match self.root.as_ref() {
            None => (Arc::new(Node::Leaf(vec![Entry { key, value }])), true),
            Some(root) => {
                let insertion = insert(root, key, value);
                let root = match insertion.right {
                    None => insertion.left,
                    Some(right) => {
                        Arc::new(Node::Branch(vec![child(insertion.left), child(right)]))
                    }
                };
                (root, insertion.added)
            }
        };
        Self {
            root: Some(root),
            len: self.len + usize::from(added),
        }
    }

    /// Return a new version without `key`.
    ///
    /// Removing a missing key cheaply returns another handle to this version.
    pub(crate) fn without(&self, key: &K) -> Self {
        let Some(root) = self.root.as_ref() else {
            return self.clone();
        };
        let (root, removed) = remove(root, key);
        if !removed {
            return self.clone();
        }
        let root = root.map(collapse_root);
        Self {
            root,
            len: self.len - 1,
        }
    }

    /// Rebuild this version into densely packed pages.
    ///
    /// Values remain shared, while page sharing with older versions is
    /// removed. This operation is useful after many deletions or when a
    /// storage backend copies one retained version into a new generation.
    pub fn compacted(&self) -> Self {
        let mut entries = Vec::with_capacity(self.len);
        if let Some(root) = self.root.as_deref() {
            collect_entries(root, &mut entries);
        }
        Self {
            root: build_packed(entries),
            len: self.len,
        }
    }
}

impl<'a, K, V> BPlusTreeIter<'a, K, V> {
    fn new(root: Option<&'a Node<K, V>>) -> Self {
        let mut iterator = Self { stack: Vec::new() };
        if let Some(root) = root {
            iterator.push(root);
        }
        iterator
    }

    fn push(&mut self, node: &'a Node<K, V>) {
        match node {
            Node::Leaf(entries) => self.stack.push(Frame::Leaf { entries, next: 0 }),
            Node::Branch(children) => self.stack.push(Frame::Branch { children, next: 0 }),
        }
    }
}

impl<'a, K, V> Iterator for BPlusTreeIter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            match self.stack.last_mut()? {
                Frame::Leaf { entries, next } if *next < entries.len() => {
                    let entry = &entries[*next];
                    *next += 1;
                    return Some((&entry.key, entry.value.as_ref()));
                }
                Frame::Leaf { .. } => {
                    self.stack.pop();
                }
                Frame::Branch { children, next } if *next < children.len() => {
                    let node = children[*next].node.as_ref();
                    *next += 1;
                    self.push(node);
                }
                Frame::Branch { .. } => {
                    self.stack.pop();
                }
            }
        }
    }
}

fn insert<K: Clone + Ord, V>(node: &SharedNode<K, V>, key: K, value: Arc<V>) -> Insertion<K, V> {
    match node.as_ref() {
        Node::Leaf(current) => {
            let mut entries = clone_entries(current);
            let added = match entries.binary_search_by(|entry| entry.key.cmp(&key)) {
                Ok(position) => {
                    entries[position].value = value;
                    false
                }
                Err(position) => {
                    entries.insert(position, Entry { key, value });
                    true
                }
            };
            let (left, right) = split_leaf(entries);
            Insertion { left, right, added }
        }
        Node::Branch(current) => {
            let mut children = clone_children(current);
            let position = child_index(&children, &key);
            let insertion = insert(&children[position].node, key, value);
            children[position] = child(insertion.left);
            if let Some(right) = insertion.right {
                children.insert(position + 1, child(right));
            }
            let (left, right) = split_branch(children);
            Insertion {
                left,
                right,
                added: insertion.added,
            }
        }
    }
}

fn remove<K: Clone + Ord, V>(node: &SharedNode<K, V>, key: &K) -> (Option<SharedNode<K, V>>, bool) {
    match node.as_ref() {
        Node::Leaf(current) => {
            let Ok(position) = current.binary_search_by(|entry| entry.key.cmp(key)) else {
                return (Some(node.clone()), false);
            };
            let mut entries = clone_entries(current);
            entries.remove(position);
            (
                (!entries.is_empty()).then(|| Arc::new(Node::Leaf(entries))),
                true,
            )
        }
        Node::Branch(current) => {
            let position = child_index(current, key);
            let (replacement, removed) = remove(&current[position].node, key);
            if !removed {
                return (Some(node.clone()), false);
            }
            let mut children = clone_children(current);
            match replacement {
                Some(replacement) => children[position] = child(replacement),
                None => {
                    children.remove(position);
                }
            }
            (
                (!children.is_empty()).then(|| Arc::new(Node::Branch(children))),
                true,
            )
        }
    }
}

fn collapse_root<K, V>(mut root: SharedNode<K, V>) -> SharedNode<K, V> {
    loop {
        let Node::Branch(children) = root.as_ref() else {
            return root;
        };
        if children.len() != 1 {
            return root;
        }
        root = children[0].node.clone();
    }
}

fn split_leaf<K, V>(mut entries: Vec<Entry<K, V>>) -> Split<K, V> {
    let right = (entries.len() > FANOUT).then(|| entries.split_off(entries.len() / 2));
    (
        Arc::new(Node::Leaf(entries)),
        right.map(|entries| Arc::new(Node::Leaf(entries))),
    )
}

fn split_branch<K, V>(mut children: Vec<Child<K, V>>) -> Split<K, V> {
    let right = (children.len() > FANOUT).then(|| children.split_off(children.len() / 2));
    (
        Arc::new(Node::Branch(children)),
        right.map(|children| Arc::new(Node::Branch(children))),
    )
}

fn child<K: Clone, V>(node: SharedNode<K, V>) -> Child<K, V> {
    Child {
        first: first_key(node.as_ref()).clone(),
        node,
    }
}

fn first_key<K, V>(node: &Node<K, V>) -> &K {
    match node {
        Node::Leaf(entries) => &entries[0].key,
        Node::Branch(children) => &children[0].first,
    }
}

fn child_index<K: Ord, V>(children: &[Child<K, V>], key: &K) -> usize {
    children
        .partition_point(|child| child.first <= *key)
        .saturating_sub(1)
}

fn clone_entries<K: Clone, V>(entries: &[Entry<K, V>]) -> Vec<Entry<K, V>> {
    entries
        .iter()
        .map(|entry| Entry {
            key: entry.key.clone(),
            value: entry.value.clone(),
        })
        .collect()
}

fn clone_children<K: Clone, V>(children: &[Child<K, V>]) -> Vec<Child<K, V>> {
    children
        .iter()
        .map(|child| Child {
            first: child.first.clone(),
            node: child.node.clone(),
        })
        .collect()
}

fn visit_range<'a, K: Ord, V, R: RangeBounds<K>>(
    node: &'a Node<K, V>,
    bounds: &R,
    visitor: &mut impl FnMut(&'a K, &'a V),
) {
    match node {
        Node::Leaf(entries) => {
            let start = match bounds.start_bound() {
                Bound::Included(key) => entries.partition_point(|entry| entry.key < *key),
                Bound::Excluded(key) => entries.partition_point(|entry| entry.key <= *key),
                Bound::Unbounded => 0,
            };
            for entry in &entries[start..] {
                let beyond_end = match bounds.end_bound() {
                    Bound::Included(key) => entry.key > *key,
                    Bound::Excluded(key) => entry.key >= *key,
                    Bound::Unbounded => false,
                };
                if beyond_end {
                    break;
                }
                visitor(&entry.key, entry.value.as_ref());
            }
        }
        Node::Branch(children) => {
            let start = match bounds.start_bound() {
                Bound::Included(key) | Bound::Excluded(key) => child_index(children, key),
                Bound::Unbounded => 0,
            };
            for child in &children[start..] {
                let beyond_end = match bounds.end_bound() {
                    Bound::Included(key) => child.first > *key,
                    Bound::Excluded(key) => child.first >= *key,
                    Bound::Unbounded => false,
                };
                if beyond_end {
                    break;
                }
                visit_range(child.node.as_ref(), bounds, visitor);
            }
        }
    }
}

fn build_packed<K: Clone, V>(entries: Vec<Entry<K, V>>) -> Option<SharedNode<K, V>> {
    if entries.is_empty() {
        return None;
    }
    let mut leaves = Vec::with_capacity(entries.len().div_ceil(FANOUT));
    let mut entries = entries.into_iter();
    loop {
        let page = entries.by_ref().take(FANOUT).collect::<Vec<_>>();
        if page.is_empty() {
            break;
        }
        leaves.push(Arc::new(Node::Leaf(page)));
    }
    let mut level = leaves;
    while level.len() > 1 {
        let mut parents = Vec::with_capacity(level.len().div_ceil(FANOUT));
        let mut nodes = level.into_iter();
        loop {
            let children = nodes.by_ref().take(FANOUT).map(child).collect::<Vec<_>>();
            if children.is_empty() {
                break;
            }
            parents.push(Arc::new(Node::Branch(children)));
        }
        level = parents;
    }
    level.pop()
}

fn collect_entries<K: Clone, V>(node: &Node<K, V>, output: &mut Vec<Entry<K, V>>) {
    match node {
        Node::Leaf(entries) => output.extend(clone_entries(entries)),
        Node::Branch(children) => {
            for child in children {
                collect_entries(child.node.as_ref(), output);
            }
        }
    }
}

fn collect_stats<K, V>(node: &Node<K, V>, depth: usize, stats: &mut BPlusTreeStats) {
    stats.height = stats.height.max(depth);
    match node {
        Node::Leaf(_) => stats.leaf_pages += 1,
        Node::Branch(children) => {
            stats.branch_pages += 1;
            for child in children {
                collect_stats(child.node.as_ref(), depth + 1, stats);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    struct NotClone(String);

    #[test]
    fn versions_keep_their_own_finite_partial_function() {
        let empty = PersistentBPlusTree::new();
        let first = empty.with_inserted(2, NotClone("two".into()));
        let second = first
            .with_inserted(1, NotClone("one".into()))
            .with_inserted(3, NotClone("three".into()));
        let replaced = second.with_inserted(2, NotClone("new two".into()));
        let removed = replaced.without(&1);

        assert!(empty.is_empty());
        assert_eq!(first.get(&2).map(|value| value.0.as_str()), Some("two"));
        assert_eq!(second.get(&2).map(|value| value.0.as_str()), Some("two"));
        assert_eq!(
            replaced.get(&2).map(|value| value.0.as_str()),
            Some("new two")
        );
        assert!(removed.get(&1).is_none());
        assert_eq!(second.len(), 3);
        assert_eq!(replaced.len(), 3);
        assert_eq!(removed.len(), 2);
    }

    #[test]
    fn iteration_and_ranges_stay_ordered_across_page_splits() {
        let mut tree = PersistentBPlusTree::new();
        for key in (0..257).rev() {
            tree = tree.with_inserted(key, key * 2);
        }
        assert_eq!(
            tree.iter().map(|(key, _)| *key).collect::<Vec<_>>(),
            (0..257).collect::<Vec<_>>()
        );
        let mut inclusive = Vec::new();
        tree.visit_range(100..=110, |key, value| inclusive.push((*key, *value)));
        assert_eq!(
            inclusive,
            (100..=110).map(|key| (key, key * 2)).collect::<Vec<_>>()
        );
        let mut exclusive = Vec::new();
        tree.visit_range((Bound::Excluded(100), Bound::Excluded(105)), |key, _| {
            exclusive.push(*key);
        });
        assert_eq!(exclusive, [101, 102, 103, 104]);
    }

    #[test]
    fn versions_share_unchanged_pages() {
        let mut first = PersistentBPlusTree::new();
        for key in 0..128 {
            first = first.with_inserted(key, key);
        }
        let second = first.with_inserted(127, 999);
        let first_root = first.root.as_ref().unwrap();
        let second_root = second.root.as_ref().unwrap();
        let (Node::Branch(first_children), Node::Branch(second_children)) =
            (first_root.as_ref(), second_root.as_ref())
        else {
            panic!("expected branch roots");
        };
        assert!(Arc::ptr_eq(
            &first_children[0].node,
            &second_children[0].node
        ));
        assert!(!Arc::ptr_eq(
            &first_children.last().unwrap().node,
            &second_children.last().unwrap().node
        ));
    }

    #[test]
    fn compaction_packs_a_sparse_retained_version() {
        let mut tree = PersistentBPlusTree::new();
        for key in 0..1024 {
            tree = tree.with_inserted(key, key);
        }
        for key in 0..900 {
            tree = tree.without(&key);
        }
        let before = tree.stats();
        let compacted = tree.compacted();
        let after = compacted.stats();
        assert_eq!(
            compacted.iter().map(|(key, _)| *key).collect::<Vec<_>>(),
            (900..1024).collect::<Vec<_>>()
        );
        assert_eq!(after.entries, before.entries);
        assert!(after.leaf_pages < before.leaf_pages);
        assert!(after.leaf_pages + after.branch_pages < before.leaf_pages + before.branch_pages);
    }

    #[test]
    fn changes_match_the_standard_ordered_map() {
        let mut tree = PersistentBPlusTree::new();
        let mut expected = BTreeMap::new();
        let mut versions = Vec::new();
        for step in 0..1000 {
            let key = step * 73 % 311;
            if step % 5 == 0 {
                tree = tree.without(&key);
                expected.remove(&key);
            } else {
                tree = tree.with_inserted(key, step);
                expected.insert(key, step);
            }
            if step % 100 == 0 {
                versions.push((tree.clone(), expected.clone()));
            }
        }
        for (version, expected) in versions {
            assert_eq!(
                version
                    .iter()
                    .map(|(key, value)| (*key, *value))
                    .collect::<Vec<_>>(),
                expected.into_iter().collect::<Vec<_>>()
            );
        }
    }
}
