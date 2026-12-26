use serde::{Deserialize, Serialize};
use std::io;

use persist_collections_proof_kernel::{
    Descent, FANOUT, LookupPage, PointRead, RangeRead, TreeEdit, insert_split, point_get,
    promote_child, range_visit, rewrite,
};

#[derive(Clone, Copy, Deserialize, Serialize)]
pub(super) struct Link<K, A> {
    pub(super) first: K,
    #[serde(rename = "offset")]
    pub(super) address: A,
}

#[derive(Clone, Deserialize, Serialize)]
pub(super) enum Page<K, V, A> {
    Leaf(Vec<(K, V)>),
    Branch(Vec<Link<K, A>>),
}

pub(super) trait ReadPages<K, V> {
    type Address: Copy;

    fn read_page(&mut self, address: Self::Address) -> io::Result<Page<K, V, Self::Address>>;
}

pub(super) trait WritePages<K, V>: ReadPages<K, V> {
    /// Write a new or replacement page. The strategy decides whether to reuse
    /// the previous address, and is responsible for staging and publication.
    fn write_page(
        &mut self,
        previous: Option<Self::Address>,
        page: Page<K, V, Self::Address>,
    ) -> io::Result<Self::Address>;
}

pub(super) struct BPlusTree<K, A> {
    root: Option<Link<K, A>>,
}

type Split<K, A> = (Link<K, A>, Option<Link<K, A>>);

impl<K: Copy + Ord, A: Copy> BPlusTree<K, A> {
    pub(super) fn from_root(root: Option<Link<K, A>>) -> Self {
        Self { root }
    }

    pub(super) fn root(&self) -> Option<Link<K, A>> {
        self.root
    }

    pub(super) fn get<V>(
        &self,
        pages: &mut impl ReadPages<K, V, Address = A>,
        key: K,
    ) -> io::Result<Option<V>> {
        let mut reader = Lookup {
            pages,
            key,
            marker: std::marker::PhantomData::<V>,
        };
        point_get(&mut reader, self.root)
    }

    pub(super) fn visit<V>(
        &self,
        pages: &mut impl ReadPages<K, V, Address = A>,
        first: K,
        last: K,
        mut emit: impl FnMut(K, &V) -> io::Result<()>,
    ) -> io::Result<()> {
        let mut scan = Scan {
            lookup: Lookup {
                pages,
                key: first,
                marker: std::marker::PhantomData::<V>,
            },
            last,
            emit: &mut emit,
        };
        range_visit(&mut scan, self.root, first <= last)
    }

    pub(super) fn insert<V>(
        &mut self,
        pages: &mut impl WritePages<K, V, Address = A>,
        key: K,
        value: V,
    ) -> io::Result<()> {
        let root = match self.root {
            None => write(pages, None, Page::Leaf(vec![(key, value)]))?,
            Some(root) => {
                let mut edit = Insertion {
                    pages,
                    key,
                    value: Some(value),
                };
                let (left, right) = rewrite(&mut edit, root, true)?
                    .ok_or_else(|| io::Error::other("insert returned missing"))?;
                match right {
                    Some(right) => write(pages, None, Page::Branch(vec![left, right]))?,
                    None => left,
                }
            }
        };
        self.root = Some(root);
        Ok(())
    }

    pub(super) fn delete<V>(
        &mut self,
        pages: &mut impl WritePages<K, V, Address = A>,
        key: K,
    ) -> io::Result<bool> {
        let Some(root) = self.root else {
            return Ok(false);
        };
        let mut edit = Removal {
            pages,
            key,
            marker: std::marker::PhantomData::<V>,
        };
        match rewrite(&mut edit, root, true)? {
            None => Ok(false),
            Some(root) => {
                self.root = root;
                Ok(true)
            }
        }
    }
}

pub(super) fn read<K: Copy + Ord, V, A: Copy>(
    pages: &mut impl ReadPages<K, V, Address = A>,
    link: Link<K, A>,
) -> io::Result<Page<K, V, A>> {
    let page = pages.read_page(link.address)?;
    validate_page(&page, link.first)?;
    Ok(page)
}

pub(super) fn validate_page<K: Copy + Ord, V, A>(page: &Page<K, V, A>, first: K) -> io::Result<()> {
    let valid = match page {
        Page::Leaf(rows) => {
            rows.len() <= FANOUT
                && rows.first().is_some_and(|row| row.0 == first)
                && rows.windows(2).all(|pair| pair[0].0 < pair[1].0)
        }
        Page::Branch(children) => {
            children.len() <= FANOUT
                && children.first().is_some_and(|child| child.first == first)
                && children
                    .windows(2)
                    .all(|pair| pair[0].first < pair[1].first)
        }
    };
    if !valid {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "invalid B+ tree page ordering",
        ));
    }
    Ok(())
}

pub(super) fn write<K: Copy, V, A: Copy>(
    pages: &mut impl WritePages<K, V, Address = A>,
    previous: Option<A>,
    page: Page<K, V, A>,
) -> io::Result<Link<K, A>> {
    let first = match &page {
        Page::Leaf(rows) => rows[0].0,
        Page::Branch(children) => children[0].first,
    };
    Ok(Link {
        first,
        address: pages.write_page(previous, page)?,
    })
}

struct Parent<K, A> {
    address: A,
    children: Vec<Link<K, A>>,
    slot: usize,
}

struct Insertion<'a, K, V, P> {
    pages: &'a mut P,
    key: K,
    value: Option<V>,
}

impl<K: Copy + Ord, V, P: WritePages<K, V>> TreeEdit for Insertion<'_, K, V, P> {
    type Link = Link<K, P::Address>;
    type Branch = Parent<K, P::Address>;
    type Output = Split<K, P::Address>;
    type Error = io::Error;

    fn enter(
        &mut self,
        link: Self::Link,
    ) -> io::Result<Descent<Self::Link, Self::Branch, Self::Output>> {
        match read(self.pages, link)? {
            Page::Branch(children) => {
                let slot = child_index(&children, self.key);
                let child = children[slot];
                Ok(Descent::Branch(
                    Parent {
                        address: link.address,
                        children,
                        slot,
                    },
                    child,
                ))
            }
            Page::Leaf(mut rows) => {
                let position = leaf_search(&rows, &self.key).err().ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "duplicate B+ tree key")
                })?;
                let value = self
                    .value
                    .take()
                    .ok_or_else(|| io::Error::other("insert visited a second leaf"))?;
                rows.insert(position, (self.key, value));
                let right = insert_split(rows.len()).map(|mid| Page::Leaf(rows.split_off(mid)));
                let left = write(self.pages, Some(link.address), Page::Leaf(rows))?;
                let right = right.map(|p| write(self.pages, None, p)).transpose()?;
                Ok(Descent::Leaf((left, right)))
            }
        }
    }

    fn rebuild(
        &mut self,
        parent: Self::Branch,
        (left, right): Self::Output,
        _root: bool,
    ) -> io::Result<Self::Output> {
        let Parent {
            address,
            mut children,
            slot,
        } = parent;
        children[slot] = left;
        if let Some(right) = right {
            children.insert(slot + 1, right);
        }
        let right = insert_split(children.len()).map(|mid| Page::Branch(children.split_off(mid)));
        let left = write(self.pages, Some(address), Page::Branch(children))?;
        Ok((left, right.map(|p| write(self.pages, None, p)).transpose()?))
    }
}

struct Removal<'a, K, V, P> {
    pages: &'a mut P,
    key: K,
    marker: std::marker::PhantomData<V>,
}

impl<K: Copy + Ord, V, P: WritePages<K, V>> TreeEdit for Removal<'_, K, V, P> {
    type Link = Link<K, P::Address>;
    type Branch = Parent<K, P::Address>;
    type Output = Option<Self::Link>;
    type Error = io::Error;

    fn enter(
        &mut self,
        link: Self::Link,
    ) -> io::Result<Descent<Self::Link, Self::Branch, Self::Output>> {
        match read(self.pages, link)? {
            Page::Branch(children) => {
                let slot = child_index(&children, self.key);
                let child = children[slot];
                Ok(Descent::Branch(
                    Parent {
                        address: link.address,
                        children,
                        slot,
                    },
                    child,
                ))
            }
            Page::Leaf(mut rows) => {
                let Ok(position) = leaf_search(&rows, &self.key) else {
                    return Ok(Descent::Missing);
                };
                rows.remove(position);
                let result = if rows.is_empty() {
                    None
                } else {
                    Some(write(self.pages, Some(link.address), Page::Leaf(rows))?)
                };
                Ok(Descent::Leaf(result))
            }
        }
    }
    fn rebuild(
        &mut self,
        parent: Self::Branch,
        child: Self::Output,
        root: bool,
    ) -> io::Result<Self::Output> {
        let Parent {
            address,
            mut children,
            slot,
        } = parent;
        if let Some(child) = child {
            children[slot] = child;
        } else {
            children.remove(slot);
        }
        if promote_child(root, children.len()) {
            return Ok(Some(children[0]));
        }
        if children.is_empty() {
            return Ok(None);
        }
        write(self.pages, Some(address), Page::Branch(children)).map(Some)
    }
}

struct Scan<'a, K, V, P, F> {
    lookup: Lookup<'a, K, V, P>,
    last: K,
    emit: &'a mut F,
}

impl<K: Ord + Copy, V, P: ReadPages<K, V>, F: FnMut(K, &V) -> io::Result<()>> RangeRead
    for Scan<'_, K, V, P, F>
{
    type Link = Link<K, P::Address>;
    type Branch = Search<K, Vec<Self::Link>>;
    type Rows = LeafSearch<K, Vec<(K, V)>>;
    type Error = io::Error;

    fn read(&mut self, link: Self::Link) -> io::Result<LookupPage<Self::Branch, Self::Rows>> {
        self.lookup.read(link)
    }

    fn child(&self, branch: &Self::Branch, index: usize) -> Option<Self::Link> {
        let child = branch.children[index];
        (child.first <= self.last).then_some(child)
    }

    fn within(&self, rows: &Self::Rows, index: usize) -> bool {
        rows.rows[index].0 <= self.last
    }

    fn emit(&mut self, rows: &Self::Rows, index: usize) -> io::Result<()> {
        let (key, value) = &rows.rows[index];
        (self.emit)(*key, value)
    }
}

struct Lookup<'a, K, V, P> {
    pages: &'a mut P,
    key: K,
    marker: std::marker::PhantomData<V>,
}

impl<K: Ord + Copy, V, P: ReadPages<K, V>> PointRead for Lookup<'_, K, V, P> {
    type Link = Link<K, P::Address>;
    type Branch = Search<K, Vec<Self::Link>>;
    type Rows = LeafSearch<K, Vec<(K, V)>>;
    type Value = V;
    type Error = io::Error;

    fn below(&self, root: &Self::Link) -> bool {
        self.key < root.first
    }

    fn read(&mut self, link: Self::Link) -> io::Result<LookupPage<Self::Branch, Self::Rows>> {
        let key = self.key;
        match read(self.pages, link)? {
            Page::Branch(children) => {
                let len = children.len();
                Ok(LookupPage::Branch(Search { children, key }, len))
            }
            Page::Leaf(rows) => {
                let len = rows.len();
                Ok(LookupPage::Leaf(LeafSearch { rows, key }, len))
            }
        }
    }

    fn child(branch: Self::Branch, index: usize) -> Self::Link {
        branch.children[index]
    }
    fn value(mut leaf: Self::Rows, index: usize) -> V {
        leaf.rows.swap_remove(index).1
    }
}

struct LeafSearch<K, R> {
    rows: R,
    key: K,
}

impl<K: Ord, V, R: std::ops::Deref<Target = [(K, V)]>> persist_collections_proof_kernel::LeafKeys
    for LeafSearch<K, R>
{
    fn less(&self, slot: usize) -> bool {
        self.rows[slot].0 < self.key
    }
    fn equal(&self, slot: usize) -> bool {
        self.rows[slot].0 == self.key
    }
}

fn leaf_search<K: Ord + Copy, V>(rows: &[(K, V)], key: &K) -> Result<usize, usize> {
    persist_collections_proof_kernel::leaf_search(&LeafSearch { rows, key: *key }, rows.len())
}

struct Search<K, C> {
    children: C,
    key: K,
}

impl<K: Ord, A, C: std::ops::Deref<Target = [Link<K, A>]>> persist_collections_proof_kernel::Fences
    for Search<K, C>
{
    fn at_or_before(&self, slot: usize) -> bool {
        self.children[slot].first <= self.key
    }
}

fn child_index<K: Ord, A>(children: &[Link<K, A>], key: K) -> usize {
    persist_collections_proof_kernel::child_index(&Search { children, key }, children.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn leaf_positions_match_slice_search_and_linear_rank() {
        for len in 0..=FANOUT {
            let mut rows: Vec<_> = (0..len).map(|i| (2 + 3 * i as u64, i)).collect();
            for extreme in [false, true] {
                if extreme && len > 0 {
                    rows[len - 1].0 = u64::MAX;
                }
                for key in (0..=52).chain([u64::MAX - 1, u64::MAX]) {
                    let pos = leaf_search(&rows, &key);
                    assert_eq!(pos, rows.binary_search_by_key(&key, |r| r.0));
                    let rank = rows.iter().filter(|r| r.0 < key).count();
                    let mut edited = rows.clone();
                    match pos {
                        Ok(i) => {
                            assert_eq!(i, rank);
                            assert_eq!(edited.remove(i).0, key);
                            assert!(edited.iter().all(|r| r.0 != key));
                        }
                        Err(i) => {
                            assert_eq!(i, rank);
                            edited.insert(i, (key, 99));
                            assert_eq!(leaf_search(&edited, &key), Ok(i));
                        }
                    }
                    assert!(edited.windows(2).all(|w| w[0].0 < w[1].0));
                }
            }
        }
    }

    #[test]
    fn duplicate_insert_and_missing_delete_leave_pages_untouched() -> io::Result<()> {
        let mut pages = InPlace::default();
        let mut tree = BPlusTree::from_root(None);
        for key in 0..160 {
            tree.insert(&mut pages, key * 2, key)?;
        }
        let before = (pages.pages.len(), pages.rewrites);
        for key in 0..160 {
            assert_eq!(
                tree.insert(&mut pages, key * 2, -1).unwrap_err().kind(),
                io::ErrorKind::InvalidData
            );
            assert!(!tree.delete(&mut pages, key * 2 + 1)?);
            assert_eq!(tree.get(&mut pages, key * 2)?, Some(key));
            assert_eq!(tree.get(&mut pages, key * 2 + 1)?, None);
        }
        assert_eq!(before, (pages.pages.len(), pages.rewrites));
        Ok(())
    }

    #[test]
    fn routing_matches_linear_predecessor_for_every_fanout() {
        for len in 1..=FANOUT {
            let mut children: Vec<_> = (0..len)
                .map(|address| Link {
                    first: 10 + 4 * address as u64,
                    address,
                })
                .collect();
            for key in 0..=80 {
                let expected = children.iter().rposition(|c| c.first <= key).unwrap_or(0);
                assert_eq!(child_index(&children, key), expected);
            }
            children[len - 1].first = u64::MAX;
            assert_eq!(child_index(&children, u64::MAX), len - 1);
            assert_eq!(child_index(&children, u64::MAX - 1), len.saturating_sub(2));
        }
    }

    #[test]
    fn routing_tracks_fence_changes_after_insert_and_delete() -> io::Result<()> {
        let mut pages = InPlace::default();
        let mut tree = BPlusTree::from_root(None);
        for key in 1..=40 {
            tree.insert(&mut pages, key * 10, key)?;
        }
        tree.insert(&mut pages, 1, -1)?;
        assert_eq!(tree.get(&mut pages, 1)?, Some(-1));
        assert!(tree.delete(&mut pages, 1)?);
        assert_eq!(tree.get(&mut pages, 1)?, None);
        // With fanout 16, inserting the 17th row places key 90 at the next fence.
        assert_eq!(tree.get(&mut pages, 90)?, Some(9));
        assert!(tree.delete(&mut pages, 90)?);
        assert!(!tree.delete(&mut pages, 90)?);
        tree.insert(&mut pages, 95, 95)?;
        let mut found = Vec::new();
        tree.visit(&mut pages, 80, 100, |k, _| {
            found.push(k);
            Ok(())
        })?;
        assert_eq!(found, [80, 95, 100]);
        Ok(())
    }

    #[derive(Default)]
    struct InPlace {
        pages: Vec<Page<i32, i32, usize>>,
        rewrites: usize,
    }

    impl ReadPages<i32, i32> for InPlace {
        type Address = usize;

        fn read_page(&mut self, at: usize) -> io::Result<Page<i32, i32, usize>> {
            Ok(self.pages[at].clone())
        }
    }

    impl WritePages<i32, i32> for InPlace {
        fn write_page(
            &mut self,
            previous: Option<usize>,
            page: Page<i32, i32, usize>,
        ) -> io::Result<usize> {
            if let Some(at) = previous {
                self.pages[at] = page;
                self.rewrites += 1;
                Ok(at)
            } else {
                let at = self.pages.len();
                self.pages.push(page);
                Ok(at)
            }
        }
    }

    #[test]
    fn get_propagates_selected_page_errors_and_skips_below_minimum() -> io::Result<()> {
        #[derive(Default)]
        struct Reader(Vec<usize>);
        impl ReadPages<u64, String> for Reader {
            type Address = usize;
            fn read_page(&mut self, at: usize) -> io::Result<Page<u64, String, usize>> {
                self.0.push(at);
                match at {
                    4 => Ok(Page::Branch(vec![
                        Link {
                            first: 10,
                            address: 1,
                        },
                        Link {
                            first: 30,
                            address: 2,
                        },
                        Link {
                            first: 50,
                            address: 3,
                        },
                    ])),
                    1 => Ok(Page::Leaf(vec![(10, "ten".into())])),
                    2 => Err(io::Error::from(io::ErrorKind::UnexpectedEof)),
                    3 => Ok(Page::Leaf(vec![(51, "wrong fence".into())])),
                    _ => panic!("unexpected address"),
                }
            }
        }
        let mut reader = Reader::default();
        let empty = BPlusTree::from_root(None);
        assert_eq!(empty.get(&mut reader, 0)?, None);
        let tree = BPlusTree::from_root(Some(Link {
            first: 10,
            address: 4,
        }));
        assert_eq!(tree.get(&mut reader, 9)?, None);
        assert!(reader.0.is_empty());
        assert_eq!(tree.get(&mut reader, 10)?.as_deref(), Some("ten"));
        assert_eq!(tree.get(&mut reader, 29)?, None);
        assert_eq!(
            tree.get(&mut reader, 30).unwrap_err().kind(),
            io::ErrorKind::UnexpectedEof
        );
        assert_eq!(
            tree.get(&mut reader, 50).unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
        assert_eq!(reader.0, [4, 1, 4, 1, 4, 2, 4, 3]);
        Ok(())
    }

    #[test]
    fn visit_matches_ordered_restriction_and_stops_on_callback_failure() -> io::Result<()> {
        let mut pages = InPlace::default();
        let mut tree = BPlusTree::from_root(None);
        tree.visit(&mut pages, 0, 9, |_, _| panic!("empty tree"))?;
        let mut model = std::collections::BTreeMap::new();
        for i in 0..321 {
            let key = 2 * ((i * 37) % 321);
            tree.insert(&mut pages, key, i)?;
            model.insert(key, i);
        }
        for phase in 0..2 {
            if phase == 1 {
                for k in (0..642).step_by(6) {
                    assert!(tree.delete(&mut pages, k)?);
                    model.remove(&k);
                }
            }
            for first in -1..=642 {
                for last in [first - 1, first, first + 1, first + 33, 642] {
                    let mut seen = Vec::new();
                    tree.visit(&mut pages, first, last, |k, v| {
                        seen.push((k, *v));
                        Ok(())
                    })?;
                    let expected: Vec<_> = model
                        .iter()
                        .filter_map(|(&k, &v)| (first <= k && k <= last).then_some((k, v)))
                        .collect();
                    assert_eq!(seen, expected, "{first}..={last}");
                }
            }
        }
        let mut prefix = Vec::new();
        let error = tree
            .visit(&mut pages, 0, 642, |k, _| {
                if prefix.len() == 29 {
                    return Err(io::Error::from(io::ErrorKind::Interrupted));
                }
                prefix.push(k);
                Ok(())
            })
            .unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::Interrupted);
        assert_eq!(prefix, model.keys().take(29).copied().collect::<Vec<_>>());
        Ok(())
    }

    #[test]
    fn point_get_matches_map_after_splits_and_deletions() -> io::Result<()> {
        let mut pages = InPlace::default();
        let mut tree = BPlusTree::from_root(None);
        let mut model = std::collections::BTreeMap::new();
        for i in 0..321 {
            let k = 2 * ((i * 37) % 321);
            tree.insert(&mut pages, k, i)?;
            model.insert(k, i);
        }
        for phase in 0..=3 {
            for k in -1..=642 {
                assert_eq!(tree.get(&mut pages, k)?, model.get(&k).copied());
            }
            for k in (phase * 2..642).step_by(6) {
                assert_eq!(tree.delete(&mut pages, k)?, model.remove(&k).is_some());
            }
        }
        assert!(model.is_empty());
        Ok(())
    }

    #[test]
    fn tree_supports_in_place_pages_without_a_file_or_publication_strategy() -> io::Result<()> {
        let mut pages = InPlace::default();
        let mut tree = BPlusTree::from_root(None);
        for step in 0..257 {
            let id = step * 73 % 257;
            tree.insert(&mut pages, id, id * 2)?;
        }
        assert!(pages.rewrites > 0);
        for key in (10..=20).step_by(2) {
            assert!(tree.delete(&mut pages, key)?);
        }
        assert!(!tree.delete(&mut pages, 10)?);
        assert_eq!(tree.get(&mut pages, 17)?, Some(34));
        assert!(tree.insert(&mut pages, 17, 99).is_err());
        let mut rows = Vec::new();
        tree.visit(&mut pages, 10, 20, |key, value| {
            rows.push((key, *value));
            Ok(())
        })?;
        assert_eq!(rows, [(11, 22), (13, 26), (15, 30), (17, 34), (19, 38)]);
        Ok(())
    }
}
