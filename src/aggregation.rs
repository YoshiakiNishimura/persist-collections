//! Persistent positional AVL sequence with an ordered fold at each node.
use crate::{
    AppendPosition, ApplyRule, Collection, CollectionShape, InsertPosition, OrderedAddresses,
    RemovePosition, ReplacePosition, Shape, VecChange,
    logical::typed::laws::{Concat, Monoid},
};
use std::{fmt, io, ops::RangeBounds, sync::Arc};

/// Pure aggregation. combine must be associative with empty as two-sided
/// identity. Results must depend only on values, never on tree shape.
pub trait Aggregation<T> {
    type Summary: Clone;
    fn empty(&self) -> Self::Summary;
    fn lift(&self, item: &Arc<T>) -> Self::Summary;
    fn combine(&self, left: &Self::Summary, right: &Self::Summary) -> Self::Summary;
}

#[derive(Clone, Copy)]
pub struct Minimum;
#[derive(Clone, Copy)]
pub struct Maximum;

macro_rules! extremum {
    ($op:ident, $better:tt) => {
        impl<T: Ord + Clone> Aggregation<T> for $op {
            type Summary = Option<T>;
            fn empty(&self) -> Option<T> {
                None
            }
            fn lift(&self, x: &Arc<T>) -> Option<T> {
                Some((**x).clone())
            }
            fn combine(&self, l: &Option<T>, r: &Option<T>) -> Option<T> {
                match (l, r) {
                    (None, _) => r.clone(),
                    (Some(a), Some(b)) if b $better a => r.clone(),
                    _ => l.clone(),
                }
            }
        }
    };
}
extremum!(Minimum, <);
extremum!(Maximum, >);

/// Use an existing sealed monoid when its values are cheap to clone.
#[derive(Clone, Copy)]
pub struct ViaMonoid<O>(pub O);
impl<T: Clone, O: Monoid<T>> Aggregation<T> for ViaMonoid<O> {
    type Summary = T;
    fn empty(&self) -> T {
        O::identity()
    }
    fn lift(&self, x: &Arc<T>) -> T {
        (**x).clone()
    }
    fn combine(&self, a: &T, b: &T) -> T {
        O::combine(a.clone(), b.clone())
    }
}

/// Ordered fragments. Reading the byte length or cloning a snapshot is O(1).
#[derive(Clone, Default)]
pub struct Rope {
    bytes: usize,
    root: Option<Arc<Fragment>>,
}
enum Fragment {
    Text(Arc<String>),
    Pair(Rope, Rope),
}
impl Rope {
    pub fn len(&self) -> usize {
        self.bytes
    }
    pub fn is_empty(&self) -> bool {
        self.bytes == 0
    }
}
impl fmt::Display for Rope {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.root.as_deref() {
            None => Ok(()),
            Some(Fragment::Text(t)) => f.write_str(t),
            Some(Fragment::Pair(a, b)) => {
                a.fmt(f)?;
                b.fmt(f)
            }
        }
    }
}
impl Aggregation<String> for Concat {
    type Summary = Rope;
    fn empty(&self) -> Rope {
        Rope::default()
    }
    fn lift(&self, x: &Arc<String>) -> Rope {
        Rope {
            bytes: x.len(),
            root: Some(Arc::new(Fragment::Text(x.clone()))),
        }
    }
    fn combine(&self, a: &Rope, b: &Rope) -> Rope {
        if a.is_empty() {
            return b.clone();
        }
        if b.is_empty() {
            return a.clone();
        }
        Rope {
            bytes: a.bytes + b.bytes,
            root: Some(Arc::new(Fragment::Pair(a.clone(), b.clone()))),
        }
    }
}

type Link<T, S> = Arc<Node<T, S>>;
struct Node<T, S> {
    len: usize,
    height: usize,
    total: S,
    kind: Kind<T, S>,
}
enum Kind<T, S> {
    Leaf(Arc<T>),
    Branch(Link<T, S>, Link<T, S>),
}

impl<T, S> Node<T, S> {
    fn leaf(op: &impl Aggregation<T, Summary = S>, x: T) -> Link<T, S> {
        let x = Arc::new(x);
        Arc::new(Self {
            len: 1,
            height: 1,
            total: op.lift(&x),
            kind: Kind::Leaf(x),
        })
    }
    fn branch(op: &impl Aggregation<T, Summary = S>, l: Link<T, S>, r: Link<T, S>) -> Link<T, S> {
        Arc::new(Self {
            len: l.len + r.len,
            height: 1 + l.height.max(r.height),
            total: op.combine(&l.total, &r.total),
            kind: Kind::Branch(l, r),
        })
    }
    fn children(&self) -> (&Link<T, S>, &Link<T, S>) {
        let Kind::Branch(l, r) = &self.kind else {
            unreachable!("a taller subtree must branch")
        };
        (l, r)
    }
    fn balance(op: &impl Aggregation<T, Summary = S>, l: Link<T, S>, r: Link<T, S>) -> Link<T, S> {
        let node = |x, y| Self::branch(op, x, y);
        if l.height > r.height + 1 {
            let (a, b) = l.children();
            if a.height >= b.height {
                return node(a.clone(), node(b.clone(), r));
            }
            let (x, y) = b.children();
            return node(node(a.clone(), x.clone()), node(y.clone(), r));
        }
        if r.height > l.height + 1 {
            let (a, b) = r.children();
            if b.height >= a.height {
                return node(node(l, a.clone()), b.clone());
            }
            let (x, y) = a.children();
            return node(node(l, x.clone()), node(y.clone(), b.clone()));
        }
        node(l, r)
    }
    fn build(
        op: &impl Aggregation<T, Summary = S>,
        items: &mut impl Iterator<Item = T>,
        len: usize,
    ) -> Link<T, S> {
        if len == 1 {
            return Self::leaf(op, items.next().unwrap());
        }
        let l = Self::build(op, items, len / 2);
        let r = Self::build(op, items, len - len / 2);
        Self::branch(op, l, r)
    }
    fn edit(
        self: &Arc<Self>,
        op: &impl Aggregation<T, Summary = S>,
        at: usize,
        edit: Edit<T>,
    ) -> Option<Link<T, S>> {
        match &self.kind {
            Kind::Leaf(_) => match edit {
                Edit::Remove => None,
                Edit::Replace(x) => Some(Self::leaf(op, x)),
                Edit::Insert(x) => {
                    let new = Self::leaf(op, x);
                    Some(if at == 0 {
                        Self::branch(op, new, self.clone())
                    } else {
                        Self::branch(op, self.clone(), new)
                    })
                }
            },
            Kind::Branch(l, r) if at < l.len => Some(match l.edit(op, at, edit) {
                None => r.clone(),
                Some(next) => Self::balance(op, next, r.clone()),
            }),
            Kind::Branch(l, r) => Some(match r.edit(op, at - l.len, edit) {
                None => l.clone(),
                Some(next) => Self::balance(op, l.clone(), next),
            }),
        }
    }
}
enum Edit<T> {
    Insert(T),
    Remove,
    Replace(T),
}

/// A sequence indexed by current position. Clones share immutable subtrees.
pub struct AggregationTree<T, O: Aggregation<T>> {
    root: Option<Link<T, O::Summary>>,
    op: O,
}
impl<T, O: Aggregation<T> + Clone> Clone for AggregationTree<T, O> {
    fn clone(&self) -> Self {
        Self {
            root: self.root.clone(),
            op: self.op.clone(),
        }
    }
}
impl<T, O: Aggregation<T>> AggregationTree<T, O> {
    pub fn new(items: impl IntoIterator<Item = T>, op: O) -> Self {
        let mut items = items.into_iter().collect::<Vec<_>>().into_iter();
        let len = items.len();
        let root = (len > 0).then(|| Node::build(&op, &mut items, len));
        Self { root, op }
    }
    pub fn len(&self) -> usize {
        self.root.as_ref().map_or(0, |n| n.len)
    }
    pub fn is_empty(&self) -> bool {
        self.root.is_none()
    }
    pub fn total(&self) -> O::Summary {
        self.root
            .as_ref()
            .map_or_else(|| self.op.empty(), |n| n.total.clone())
    }
    fn edit(&mut self, at: usize, change: Edit<T>) -> io::Result<()> {
        if at > self.len() || (at == self.len() && !matches!(change, Edit::Insert(_))) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "position outside aggregation tree",
            ));
        }
        self.root = match &self.root {
            Some(n) => n.edit(&self.op, at, change),
            None => {
                let Edit::Insert(x) = change else {
                    unreachable!()
                };
                Some(Node::leaf(&self.op, x))
            }
        };
        Ok(())
    }
    pub fn insert(&mut self, at: usize, x: T) -> io::Result<()> {
        self.edit(at, Edit::Insert(x))
    }
    pub fn delete(&mut self, at: usize) -> io::Result<()> {
        self.edit(at, Edit::Remove)
    }
    pub fn replace(&mut self, at: usize, x: T) -> io::Result<()> {
        self.edit(at, Edit::Replace(x))
    }
    pub fn apply(&mut self, c: VecChange<T>) -> io::Result<()> {
        match c {
            VecChange::Push(x) => self.insert(self.len(), x),
            VecChange::Insert { at, value } => self.insert(at, value),
            VecChange::Replace { at, value } => self.replace(at, value),
            VecChange::Remove { at } => self.delete(at),
        }
    }
}
impl<T, O: Aggregation<T>> CollectionShape for AggregationTree<T, O> {
    const SHAPE: Shape = Shape {
        family: "aggregation_tree",
        ..Vec::<T>::SHAPE
    };
}
impl<T, O: Aggregation<T>> Collection for AggregationTree<T, O> {
    type Address = usize;
    type Item = T;
    type Change = VecChange<T>;
    fn apply(&mut self, c: Self::Change) -> io::Result<()> {
        AggregationTree::apply(self, c)
    }
    fn entries(&self) -> impl Iterator<Item = (usize, &T)> {
        self.entries_in(..)
    }
    fn at(&self, mut at: usize) -> Option<&T> {
        let mut n = self.root.as_deref()?;
        if at >= n.len {
            return None;
        }
        while let Kind::Branch(l, r) = &n.kind {
            if at < l.len {
                n = l
            } else {
                at -= l.len;
                n = r
            }
        }
        let Kind::Leaf(x) = &n.kind else {
            unreachable!()
        };
        Some(x)
    }
}
impl<T, O: Aggregation<T>> OrderedAddresses for AggregationTree<T, O> {
    fn entries_in(&self, bounds: impl RangeBounds<usize>) -> impl Iterator<Item = (usize, &T)> {
        let range = crate::operations::position_interval(self.len(), bounds);
        let mut stack: Vec<_> = self.root.as_deref().map(|n| (0, n)).into_iter().collect();
        std::iter::from_fn(move || {
            while let Some((start, n)) = stack.pop() {
                if start >= range.end || start + n.len <= range.start {
                    continue;
                }
                match &n.kind {
                    Kind::Leaf(v) => return Some((start, v.as_ref())),
                    Kind::Branch(l, r) => {
                        stack.push((start + l.len, r));
                        stack.push((start, l));
                    }
                }
            }
            None
        })
    }
}
impl<T, O: Aggregation<T>> ApplyRule<AggregationTree<T, O>> for VecChange<T> {
    fn apply_to(self, t: &mut AggregationTree<T, O>) -> io::Result<()> {
        t.apply(self)
    }
}
impl<T, O: Aggregation<T>> AppendPosition for AggregationTree<T, O> {
    fn append_position(&mut self, x: T) -> io::Result<()> {
        self.insert(self.len(), x)
    }
}
impl<T, O: Aggregation<T>> InsertPosition for AggregationTree<T, O> {
    fn insert_position(&mut self, i: usize, x: T) -> io::Result<()> {
        self.insert(i, x)
    }
}
impl<T, O: Aggregation<T>> RemovePosition for AggregationTree<T, O> {
    fn remove_position(&mut self, i: usize) -> io::Result<()> {
        self.delete(i)
    }
}
impl<T, O: Aggregation<T>> ReplacePosition for AggregationTree<T, O> {
    fn replace_position(&mut self, i: usize, x: T) -> io::Result<()> {
        self.replace(i, x)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;
    struct Count<'a>(&'a Cell<usize>);
    impl Aggregation<usize> for Count<'_> {
        type Summary = usize;
        fn empty(&self) -> usize {
            0
        }
        fn lift(&self, x: &Arc<usize>) -> usize {
            **x
        }
        fn combine(&self, a: &usize, b: &usize) -> usize {
            self.0.set(self.0.get() + 1);
            a + b
        }
    }
    fn verify(n: &Node<usize, usize>) -> (usize, usize, usize) {
        let expected = match &n.kind {
            Kind::Leaf(x) => (1, 1, **x),
            Kind::Branch(l, r) => {
                let (a, h, x) = verify(l);
                let (b, k, y) = verify(r);
                assert!(h.abs_diff(k) <= 1);
                (a + b, 1 + h.max(k), x + y)
            }
        };
        assert_eq!((n.len, n.height, n.total), expected);
        expected
    }

    #[test]
    fn logarithmic_replacement_and_avl_invariants() -> io::Result<()> {
        let calls = Cell::new(0);
        let mut tree = AggregationTree::new(0..4096, Count(&calls));
        assert_eq!(calls.replace(0), 4095);
        tree.replace(1024, 99)?;
        assert_eq!(calls.replace(0), 12);
        assert_eq!(tree.total(), (0..4096).sum::<usize>() - 1024 + 99);
        assert_eq!(calls.get(), 0);
        for i in 0..512 {
            let at = match i % 3 {
                0 => 0,
                1 => tree.len(),
                _ => tree.len() / 2,
            };
            tree.insert(at, i)?;
            verify(tree.root.as_deref().unwrap());
        }
        while !tree.is_empty() {
            tree.delete(tree.len() / 3)?;
            if let Some(n) = tree.root.as_deref() {
                verify(n);
            }
        }
        assert_eq!(tree.total(), 0);
        Ok(())
    }
}
