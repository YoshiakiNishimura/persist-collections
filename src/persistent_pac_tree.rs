use std::{ops::RangeBounds, sync::Arc};

const MIN_BLOCK: usize = 16;
const MAX_BLOCK: usize = 32;
const MAX_WEIGHT_RATIO: usize = 4;

type SharedNode<K, V> = Arc<Node<K, V>>;

struct Entry<K, V> {
    key: K,
    value: Arc<V>,
}

enum Node<K, V> {
    Leaf(Vec<Entry<K, V>>),
    Branch {
        left: SharedNode<K, V>,
        right: SharedNode<K, V>,
        len: usize,
    },
}

/// A purely functional ordered map with blocked leaves.
///
/// This is the core PaC-tree representation: binary weight balancing keeps
/// path copying cheap, while sorted leaf arrays avoid one allocation per
/// entry. Encoding and parallel scheduling are deliberately separate layers.
#[must_use = "updates return a new tree version; the original remains unchanged"]
pub struct PersistentPaCTree<K, V> {
    root: Option<SharedNode<K, V>>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PaCTreeStats {
    pub entries: usize,
    pub leaves: usize,
    pub branches: usize,
    pub height: usize,
}

pub struct PaCTreeIter<'a, K, V> {
    stack: Vec<Frame<'a, K, V>>,
}

enum Frame<'a, K, V> {
    Leaf(&'a [Entry<K, V>], usize),
    Node(&'a Node<K, V>),
}

impl<K, V> Clone for PersistentPaCTree<K, V> {
    fn clone(&self) -> Self {
        Self {
            root: self.root.clone(),
        }
    }
}

impl<K, V> Default for PersistentPaCTree<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> PersistentPaCTree<K, V> {
    pub const fn new() -> Self {
        Self { root: None }
    }

    pub fn len(&self) -> usize {
        self.root.as_ref().map_or(0, |root| node_len(root))
    }

    pub fn is_empty(&self) -> bool {
        self.root.is_none()
    }

    pub fn iter(&self) -> PaCTreeIter<'_, K, V> {
        PaCTreeIter::new(self.root.as_deref())
    }

    pub fn stats(&self) -> PaCTreeStats {
        let mut stats = PaCTreeStats {
            entries: self.len(),
            leaves: 0,
            branches: 0,
            height: 0,
        };
        if let Some(root) = self.root.as_deref() {
            collect_stats(root, 1, &mut stats);
        }
        stats
    }
}

impl<K: Ord, V> PersistentPaCTree<K, V> {
    pub fn get(&self, key: &K) -> Option<&V> {
        let mut node = self.root.as_deref()?;
        loop {
            match node {
                Node::Leaf(entries) => {
                    let at = entries.binary_search_by(|entry| entry.key.cmp(key)).ok()?;
                    return Some(entries[at].value.as_ref());
                }
                Node::Branch { left, right, .. } => {
                    node = if key < first_key(right) {
                        left.as_ref()
                    } else {
                        right.as_ref()
                    };
                }
            }
        }
    }

    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    pub fn visit_range<R, F>(&self, bounds: R, mut visitor: F)
    where
        R: RangeBounds<K>,
        F: FnMut(&K, &V),
    {
        if let Some(root) = self.root.as_deref() {
            visit_range(root, &bounds, &mut visitor);
        }
    }
}

impl<K: Clone + Ord, V> PersistentPaCTree<K, V> {
    pub fn with_inserted(&self, key: K, value: V) -> Self {
        let entry = Entry {
            key,
            value: Arc::new(value),
        };
        Self {
            root: Some(match self.root.as_ref() {
                None => Arc::new(Node::Leaf(vec![entry])),
                Some(root) => insert(root, entry),
            }),
        }
    }

    pub fn without(&self, key: &K) -> Self {
        let Some(root) = self.root.as_ref() else {
            return self.clone();
        };
        let (next, removed) = remove(root, key);
        if removed {
            Self { root: next }
        } else {
            self.clone()
        }
    }

    pub fn compacted(&self) -> Self {
        let mut entries = Vec::with_capacity(self.len());
        if let Some(root) = self.root.as_deref() {
            collect_entries(root, &mut entries);
        }
        Self {
            root: build_packed(entries),
        }
    }
}

impl<'a, K, V> PaCTreeIter<'a, K, V> {
    fn new(root: Option<&'a Node<K, V>>) -> Self {
        let mut iterator = Self { stack: Vec::new() };
        if let Some(root) = root {
            iterator.stack.push(Frame::Node(root));
        }
        iterator
    }
}

impl<'a, K, V> Iterator for PaCTreeIter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            match self.stack.pop()? {
                Frame::Leaf(entries, at) if at < entries.len() => {
                    self.stack.push(Frame::Leaf(entries, at + 1));
                    let entry = &entries[at];
                    return Some((&entry.key, entry.value.as_ref()));
                }
                Frame::Leaf(_, _) => {}
                Frame::Node(Node::Leaf(entries)) => {
                    self.stack.push(Frame::Leaf(entries, 0));
                }
                Frame::Node(Node::Branch { left, right, .. }) => {
                    self.stack.push(Frame::Node(right));
                    self.stack.push(Frame::Node(left));
                }
            }
        }
    }
}

fn node_len<K, V>(node: &Node<K, V>) -> usize {
    match node {
        Node::Leaf(entries) => entries.len(),
        Node::Branch { len, .. } => *len,
    }
}

fn first_key<K, V>(mut node: &Node<K, V>) -> &K {
    loop {
        match node {
            Node::Leaf(entries) => return &entries[0].key,
            Node::Branch { left, .. } => node = left,
        }
    }
}

fn branch<K, V>(left: SharedNode<K, V>, right: SharedNode<K, V>) -> SharedNode<K, V> {
    Arc::new(Node::Branch {
        len: node_len(&left) + node_len(&right),
        left,
        right,
    })
}

fn clone_entry<K: Clone, V>(entry: &Entry<K, V>) -> Entry<K, V> {
    Entry {
        key: entry.key.clone(),
        value: entry.value.clone(),
    }
}

fn insert<K: Clone + Ord, V>(root: &SharedNode<K, V>, entry: Entry<K, V>) -> SharedNode<K, V> {
    let updated = match root.as_ref() {
        Node::Leaf(entries) => {
            let mut next = entries.iter().map(clone_entry).collect::<Vec<_>>();
            match next.binary_search_by(|current| current.key.cmp(&entry.key)) {
                Ok(at) => next[at] = entry,
                Err(at) => next.insert(at, entry),
            }
            if next.len() <= MAX_BLOCK {
                Arc::new(Node::Leaf(next))
            } else {
                let right = next.split_off(next.len() / 2);
                branch(Arc::new(Node::Leaf(next)), Arc::new(Node::Leaf(right)))
            }
        }
        Node::Branch { left, right, .. } => {
            if &entry.key < first_key(right) {
                branch(insert(left, entry), right.clone())
            } else {
                branch(left.clone(), insert(right, entry))
            }
        }
    };
    rebalance(updated)
}

fn remove<K: Clone + Ord, V>(root: &SharedNode<K, V>, key: &K) -> (Option<SharedNode<K, V>>, bool) {
    match root.as_ref() {
        Node::Leaf(entries) => {
            let Ok(at) = entries.binary_search_by(|entry| entry.key.cmp(key)) else {
                return (Some(root.clone()), false);
            };
            let mut next = entries.iter().map(clone_entry).collect::<Vec<_>>();
            next.remove(at);
            if next.is_empty() {
                (None, true)
            } else {
                (Some(Arc::new(Node::Leaf(next))), true)
            }
        }
        Node::Branch { left, right, .. } => {
            let (left, right, removed) = if key < first_key(right) {
                let (next, removed) = remove(left, key);
                (next, Some(right.clone()), removed)
            } else {
                let (next, removed) = remove(right, key);
                (Some(left.clone()), next, removed)
            };
            if !removed {
                return (Some(root.clone()), false);
            }
            let next = match (left, right) {
                (Some(left), Some(right)) => rebalance(branch(left, right)),
                (Some(only), None) | (None, Some(only)) => only,
                (None, None) => return (None, true),
            };
            (Some(next), true)
        }
    }
}

fn rebalance<K: Clone, V>(root: SharedNode<K, V>) -> SharedNode<K, V> {
    let Node::Branch { left, right, len } = root.as_ref() else {
        return root;
    };
    let left_len = node_len(left);
    let right_len = node_len(right);
    let sparse_leaf =
        |node: &Node<K, V>| matches!(node, Node::Leaf(entries) if entries.len() < MIN_BLOCK);
    if left_len > right_len.saturating_mul(MAX_WEIGHT_RATIO)
        || right_len > left_len.saturating_mul(MAX_WEIGHT_RATIO)
        || (sparse_leaf(left) || sparse_leaf(right)) && *len > MAX_BLOCK
    {
        let mut entries = Vec::with_capacity(*len);
        collect_entries(&root, &mut entries);
        build_packed(entries).expect("a branch is nonempty")
    } else if *len <= MAX_BLOCK {
        let mut entries = Vec::with_capacity(*len);
        collect_entries(&root, &mut entries);
        Arc::new(Node::Leaf(entries))
    } else {
        root
    }
}

fn collect_entries<K: Clone, V>(node: &Node<K, V>, output: &mut Vec<Entry<K, V>>) {
    match node {
        Node::Leaf(entries) => output.extend(entries.iter().map(clone_entry)),
        Node::Branch { left, right, .. } => {
            collect_entries(left, output);
            collect_entries(right, output);
        }
    }
}

fn build_packed<K, V>(mut entries: Vec<Entry<K, V>>) -> Option<SharedNode<K, V>> {
    if entries.is_empty() {
        return None;
    }
    if entries.len() <= MAX_BLOCK {
        return Some(Arc::new(Node::Leaf(entries)));
    }
    let leaf_count = entries.len().div_ceil(MAX_BLOCK);
    let mut sizes = vec![entries.len() / leaf_count; leaf_count];
    for size in sizes.iter_mut().take(entries.len() % leaf_count) {
        *size += 1;
    }
    let mut leaves = Vec::with_capacity(leaf_count);
    for size in sizes.into_iter().rev() {
        let split = entries.len() - size;
        leaves.push(Arc::new(Node::Leaf(entries.split_off(split))));
    }
    leaves.reverse();
    Some(build_level(leaves))
}

fn build_level<K, V>(mut nodes: Vec<SharedNode<K, V>>) -> SharedNode<K, V> {
    while nodes.len() > 1 {
        let mut next = Vec::with_capacity(nodes.len().div_ceil(2));
        let mut input = nodes.into_iter();
        while let Some(left) = input.next() {
            next.push(match input.next() {
                Some(right) => branch(left, right),
                None => left,
            });
        }
        nodes = next;
    }
    nodes.pop().expect("called with at least one node")
}

fn collect_stats<K, V>(node: &Node<K, V>, depth: usize, stats: &mut PaCTreeStats) {
    stats.height = stats.height.max(depth);
    match node {
        Node::Leaf(_) => stats.leaves += 1,
        Node::Branch { left, right, .. } => {
            stats.branches += 1;
            collect_stats(left, depth + 1, stats);
            collect_stats(right, depth + 1, stats);
        }
    }
}

fn visit_range<K: Ord, V, R: RangeBounds<K>, F: FnMut(&K, &V)>(
    node: &Node<K, V>,
    bounds: &R,
    visitor: &mut F,
) {
    match node {
        Node::Leaf(entries) => {
            for entry in entries {
                if bounds.contains(&entry.key) {
                    visitor(&entry.key, entry.value.as_ref());
                }
            }
        }
        Node::Branch { left, right, .. } => {
            visit_range(left, bounds, visitor);
            visit_range(right, bounds, visitor);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    #[test]
    fn blocked_tree_matches_ordered_map() {
        let mut tree = PersistentPaCTree::new();
        let empty = tree.clone();
        let mut expected = BTreeMap::new();
        for index in 0..3_000_i32 {
            let key = (index * 313) % 2003;
            tree = tree.with_inserted(key, index);
            expected.insert(key, index);
        }
        for key in (0..2003).step_by(3) {
            tree = tree.without(&key);
            expected.remove(&key);
        }
        assert!(empty.is_empty());
        assert_eq!(
            tree.iter()
                .map(|(key, value)| (*key, *value))
                .collect::<Vec<_>>(),
            expected.into_iter().collect::<Vec<_>>()
        );
        let stats = tree.stats();
        assert_eq!(stats.entries, tree.len());
        assert!(stats.leaves > 1);
    }

    #[test]
    fn compaction_preserves_contents() {
        let tree = (0..1_000).fold(PersistentPaCTree::new(), |tree, key| {
            tree.with_inserted(key, key)
        });
        let sparse = (0..1_000)
            .filter(|key| key % 5 != 0)
            .fold(tree, |tree, key| tree.without(&key));
        let compact = sparse.compacted();
        assert_eq!(
            sparse.iter().collect::<Vec<_>>(),
            compact.iter().collect::<Vec<_>>()
        );
    }
}
