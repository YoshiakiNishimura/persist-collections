use std::{ops::RangeBounds, sync::Arc};

type Link<K, V> = Option<Arc<Node<K, V>>>;

#[derive(Clone, Copy, Eq, PartialEq)]
enum Color {
    Red,
    Black,
}

struct Node<K, V> {
    color: Color,
    key: K,
    value: Arc<V>,
    left: Link<K, V>,
    right: Link<K, V>,
    len: usize,
}

/// An immutable left-leaning red-black tree.
///
/// Every update path-copies `O(log n)` nodes and leaves older roots readable.
/// The representation is deterministic and keeps the usual red-black
/// worst-case logarithmic height bound.
#[must_use = "updates return a new tree version; the original remains unchanged"]
pub struct PersistentRedBlackTree<K, V> {
    root: Link<K, V>,
}

pub struct RedBlackTreeIter<'a, K, V> {
    stack: Vec<&'a Node<K, V>>,
}

impl<K, V> Clone for PersistentRedBlackTree<K, V> {
    fn clone(&self) -> Self {
        Self {
            root: self.root.clone(),
        }
    }
}

impl<K, V> Default for PersistentRedBlackTree<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> PersistentRedBlackTree<K, V> {
    pub const fn new() -> Self {
        Self { root: None }
    }

    pub fn len(&self) -> usize {
        size(&self.root)
    }

    pub fn is_empty(&self) -> bool {
        self.root.is_none()
    }

    pub(crate) fn iter(&self) -> RedBlackTreeIter<'_, K, V> {
        RedBlackTreeIter::new(self.root.as_deref())
    }
}

impl<K: Ord, V> PersistentRedBlackTree<K, V> {
    pub(crate) fn get(&self, key: &K) -> Option<&V> {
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

    pub(crate) fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    pub(crate) fn visit_range<'a, R, F>(&'a self, bounds: R, mut visitor: F)
    where
        R: RangeBounds<K>,
        F: FnMut(&'a K, &'a V),
    {
        visit_range(self.root.as_deref(), &bounds, &mut visitor);
    }
}

impl<K: Clone + Ord, V> PersistentRedBlackTree<K, V> {
    pub(crate) fn with_inserted(&self, key: K, value: V) -> Self {
        let root = insert(self.root.as_ref(), key, Arc::new(value));
        Self {
            root: Some(paint(&root, Color::Black)),
        }
    }

    pub(crate) fn without(&self, key: &K) -> Self {
        if !self.contains_key(key) {
            return self.clone();
        }
        let root = delete(self.root.clone().expect("a present key needs a root"), key)
            .map(|root| paint(&root, Color::Black));
        Self { root }
    }
}

impl<'a, K, V> RedBlackTreeIter<'a, K, V> {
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

impl<'a, K, V> Iterator for RedBlackTreeIter<'a, K, V> {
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
    color: Color,
    key: K,
    value: Arc<V>,
    left: Link<K, V>,
    right: Link<K, V>,
) -> Arc<Node<K, V>> {
    Arc::new(Node {
        color,
        len: 1 + size(&left) + size(&right),
        key,
        value,
        left,
        right,
    })
}

fn copy_node<K: Clone, V>(
    source: &Node<K, V>,
    color: Color,
    left: Link<K, V>,
    right: Link<K, V>,
) -> Arc<Node<K, V>> {
    node(color, source.key.clone(), source.value.clone(), left, right)
}

fn paint<K: Clone, V>(source: &Arc<Node<K, V>>, color: Color) -> Arc<Node<K, V>> {
    copy_node(source, color, source.left.clone(), source.right.clone())
}

fn is_red<K, V>(link: &Link<K, V>) -> bool {
    link.as_ref().is_some_and(|node| node.color == Color::Red)
}

fn left_is_red<K, V>(link: &Link<K, V>) -> bool {
    link.as_ref().is_some_and(|node| is_red(&node.left))
}

fn rotate_left<K: Clone, V>(root: Arc<Node<K, V>>) -> Arc<Node<K, V>> {
    let right = root
        .right
        .as_ref()
        .expect("left rotation needs a right child");
    let left = node(
        Color::Red,
        root.key.clone(),
        root.value.clone(),
        root.left.clone(),
        right.left.clone(),
    );
    node(
        root.color,
        right.key.clone(),
        right.value.clone(),
        Some(left),
        right.right.clone(),
    )
}

fn rotate_right<K: Clone, V>(root: Arc<Node<K, V>>) -> Arc<Node<K, V>> {
    let left = root
        .left
        .as_ref()
        .expect("right rotation needs a left child");
    let right = node(
        Color::Red,
        root.key.clone(),
        root.value.clone(),
        left.right.clone(),
        root.right.clone(),
    );
    node(
        root.color,
        left.key.clone(),
        left.value.clone(),
        left.left.clone(),
        Some(right),
    )
}

fn flip_colors<K: Clone, V>(root: Arc<Node<K, V>>) -> Arc<Node<K, V>> {
    let color = match root.color {
        Color::Red => Color::Black,
        Color::Black => Color::Red,
    };
    let flip = |child: &Arc<Node<K, V>>| {
        let color = match child.color {
            Color::Red => Color::Black,
            Color::Black => Color::Red,
        };
        paint(child, color)
    };
    let left = root.left.as_ref().map(flip);
    let right = root.right.as_ref().map(flip);
    copy_node(&root, color, left, right)
}

fn fix_up<K: Clone, V>(mut root: Arc<Node<K, V>>) -> Arc<Node<K, V>> {
    if is_red(&root.right) && !is_red(&root.left) {
        root = rotate_left(root);
    }
    if is_red(&root.left) && left_is_red(&root.left) {
        root = rotate_right(root);
    }
    if is_red(&root.left) && is_red(&root.right) {
        root = flip_colors(root);
    }
    root
}

fn insert<K: Clone + Ord, V>(
    root: Option<&Arc<Node<K, V>>>,
    key: K,
    value: Arc<V>,
) -> Arc<Node<K, V>> {
    let Some(root) = root else {
        return node(Color::Red, key, value, None, None);
    };
    let updated = match key.cmp(&root.key) {
        std::cmp::Ordering::Less => copy_node(
            root,
            root.color,
            Some(insert(root.left.as_ref(), key, value)),
            root.right.clone(),
        ),
        std::cmp::Ordering::Greater => copy_node(
            root,
            root.color,
            root.left.clone(),
            Some(insert(root.right.as_ref(), key, value)),
        ),
        std::cmp::Ordering::Equal => node(
            root.color,
            key,
            value,
            root.left.clone(),
            root.right.clone(),
        ),
    };
    fix_up(updated)
}

fn move_red_left<K: Clone, V>(root: Arc<Node<K, V>>) -> Arc<Node<K, V>> {
    let mut root = flip_colors(root);
    if left_is_red(&root.right) {
        let rotated = rotate_right(root.right.clone().expect("checked right child"));
        root = copy_node(&root, root.color, root.left.clone(), Some(rotated));
        root = flip_colors(rotate_left(root));
    }
    root
}

fn move_red_right<K: Clone, V>(root: Arc<Node<K, V>>) -> Arc<Node<K, V>> {
    let mut root = flip_colors(root);
    if left_is_red(&root.left) {
        root = flip_colors(rotate_right(root));
    }
    root
}

fn minimum<K, V>(mut root: &Arc<Node<K, V>>) -> &Arc<Node<K, V>> {
    while let Some(left) = root.left.as_ref() {
        root = left;
    }
    root
}

fn delete_min<K: Clone, V>(mut root: Arc<Node<K, V>>) -> Link<K, V> {
    root.left.as_ref()?;
    if !is_red(&root.left) && !left_is_red(&root.left) {
        root = move_red_left(root);
    }
    let left = delete_min(root.left.clone().expect("checked left child"));
    Some(fix_up(copy_node(
        &root,
        root.color,
        left,
        root.right.clone(),
    )))
}

fn delete<K: Clone + Ord, V>(mut root: Arc<Node<K, V>>, key: &K) -> Link<K, V> {
    if key < &root.key {
        if root.left.is_some() {
            if !is_red(&root.left) && !left_is_red(&root.left) {
                root = move_red_left(root);
            }
            let left = delete(root.left.clone().expect("checked left child"), key);
            root = copy_node(&root, root.color, left, root.right.clone());
        }
    } else {
        if is_red(&root.left) {
            root = rotate_right(root);
        }
        if key == &root.key && root.right.is_none() {
            return None;
        }
        if root.right.is_some() {
            if !is_red(&root.right) && !left_is_red(&root.right) {
                root = move_red_right(root);
            }
            if key == &root.key {
                let successor = minimum(root.right.as_ref().expect("checked right child"));
                let right = delete_min(root.right.clone().expect("checked right child"));
                root = node(
                    root.color,
                    successor.key.clone(),
                    successor.value.clone(),
                    root.left.clone(),
                    right,
                );
            } else {
                let right = delete(root.right.clone().expect("checked right child"), key);
                root = copy_node(&root, root.color, root.left.clone(), right);
            }
        }
    }
    Some(fix_up(root))
}

fn visit_range<'a, K: Ord, V, R: RangeBounds<K>, F: FnMut(&'a K, &'a V)>(
    node: Option<&'a Node<K, V>>,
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    #[test]
    fn updates_match_btree_map_and_preserve_versions() {
        let mut tree = PersistentRedBlackTree::new();
        let empty = tree.clone();
        let mut expected = BTreeMap::new();
        for index in 0..2_000_i32 {
            let key = (index * 137) % 997;
            tree = tree.with_inserted(key, index);
            expected.insert(key, index);
        }
        for index in 0..700_i32 {
            let key = (index * 89) % 997;
            tree = tree.without(&key);
            expected.remove(&key);
        }
        assert!(empty.is_empty());
        assert_eq!(tree.len(), expected.len());
        assert_eq!(
            tree.iter()
                .map(|(key, value)| (*key, *value))
                .collect::<Vec<_>>(),
            expected.into_iter().collect::<Vec<_>>()
        );
    }

    #[test]
    fn range_is_ordered() {
        let mut tree = PersistentRedBlackTree::new();
        for key in 0..100 {
            tree = tree.with_inserted(key, key * 2);
        }
        let mut selected = Vec::new();
        tree.visit_range(20..30, |key, value| selected.push((*key, *value)));
        assert_eq!(
            selected,
            (20..30).map(|key| (key, key * 2)).collect::<Vec<_>>()
        );
    }
}
