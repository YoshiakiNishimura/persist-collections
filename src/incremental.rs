//! In-memory, value-only aggregates. The wrapper owns the collection so
//! that mutation and aggregate publication share one exclusive borrow.
use crate::{
    ApplyRule, ArrayChange, AssociateKey, Collection, CollectionShape, IdChange, IdRecords,
    InsertAllocatedKey, MapChange, OrderedAddresses, PersistentBPlusTree, RemoveKey, Shape,
    VecChange,
    logical::typed::laws::{Mapping, WrappingSum},
};
use std::{io, ops::RangeBounds};

mod sealed {
    pub trait Source {}
    impl<T> Source for Vec<T> {}
    impl<T, const N: usize> Source for [T; N] {}
    impl Source for crate::IdRecords {}
    impl<K, V> Source for crate::PersistentBPlusTree<K, V> {}
}

/// A successful edit removes at most one old contribution and adds at most
/// one new contribution. Failed edits leave the source unchanged.
pub trait DeltaSource: Collection + sealed::Source {
    type Value: Clone;
    fn value(item: &Self::Item) -> &Self::Value;
    fn delta<'a>(
        &'a self,
        change: &'a Self::Change,
    ) -> (Option<&'a Self::Value>, Option<&'a Self::Value>);
}

impl<T: Clone> DeltaSource for Vec<T> {
    type Value = T;
    fn value(item: &T) -> &T {
        item
    }
    fn delta<'a>(&'a self, c: &'a VecChange<T>) -> (Option<&'a T>, Option<&'a T>) {
        match c {
            VecChange::Push(v) | VecChange::Insert { value: v, .. } => (None, Some(v)),
            VecChange::Remove { at } => (self.get(*at), None),
            VecChange::Replace { at, value } => (self.get(*at), Some(value)),
        }
    }
}
impl<T: Clone, const N: usize> DeltaSource for [T; N] {
    type Value = T;
    fn value(item: &T) -> &T {
        item
    }
    fn delta<'a>(&'a self, c: &'a ArrayChange<T>) -> (Option<&'a T>, Option<&'a T>) {
        let ArrayChange::Replace { at, value } = c;
        (self.get(*at), Some(value))
    }
}
impl DeltaSource for IdRecords {
    type Value = String;
    fn value(item: &crate::IdRecord) -> &String {
        item.text_value()
    }
    fn delta<'a>(&'a self, c: &'a IdChange<String>) -> (Option<&'a String>, Option<&'a String>) {
        match c {
            IdChange::Insert { text, .. } => (None, Some(text)),
            IdChange::Delete { id } => (self.at(*id).map(Self::value), None),
        }
    }
}
impl<K: Clone + Ord, V: Clone> DeltaSource for PersistentBPlusTree<K, V> {
    type Value = V;
    fn value(item: &V) -> &V {
        item
    }
    fn delta<'a>(&'a self, c: &'a MapChange<K, V>) -> (Option<&'a V>, Option<&'a V>) {
        match c {
            MapChange::Associate { key, value } => (self.at(key.clone()), Some(value)),
            MapChange::Remove { key } => (self.at(key.clone()), None),
        }
    }
}

/// A materialized homomorphic sum over occurrences. Rebuild once from an
/// owned snapshot, then maintain it with single-change deltas.
#[derive(Clone)]
pub struct Incremental<C, F> {
    source: C,
    mapping: F,
    total: u64,
}

impl<C: DeltaSource, F: Mapping<C::Value, Output = u64>> Incremental<C, F> {
    pub fn new(source: C, mapping: F) -> io::Result<Self> {
        if !F::homomorphism().is_some_and(|h| h.target_is::<WrappingSum>()) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected a certified homomorphism into WrappingSum",
            ));
        }
        let total = source.entries().fold(0u64, |sum, (_, item)| {
            sum.wrapping_add(mapping.apply_ref(C::value(item)))
        });
        Ok(Self {
            source,
            mapping,
            total,
        })
    }
    pub fn total(&self) -> u64 {
        self.total
    }
    pub fn source(&self) -> &C {
        &self.source
    }
    pub fn into_inner(self) -> C {
        self.source
    }

    pub fn apply(&mut self, change: C::Change) -> io::Result<()> {
        let next = staged_total(&self.source, &self.mapping, self.total, &change);
        self.source.apply(change)?;
        self.total = next;
        Ok(())
    }
}

impl<C: CollectionShape, F> CollectionShape for Incremental<C, F> {
    const SHAPE: Shape = C::SHAPE;
}

macro_rules! forward {
    ($source:ty) => {
        type Address = <$source as Collection>::Address;
        type Item = <$source as Collection>::Item;
        type Change = <$source as Collection>::Change;
        fn entries(&self) -> impl Iterator<Item = (Self::Address, &Self::Item)> {
            self.source.entries()
        }
        fn at(&self, k: Self::Address) -> Option<&Self::Item> {
            self.source.at(k)
        }
        fn apply(&mut self, c: Self::Change) -> io::Result<()> {
            Incremental::apply(self, c)
        }
    };
}
impl<C: OrderedAddresses, F> OrderedAddresses for Incremental<C, F>
where
    Self: Collection<Address = C::Address, Item = C::Item>,
{
    fn entries_in(
        &self,
        bounds: impl RangeBounds<C::Address>,
    ) -> impl Iterator<Item = (C::Address, &C::Item)> {
        self.source.entries_in(bounds)
    }
}

impl<T: Clone, F: Mapping<T, Output = u64>> Collection for Incremental<Vec<T>, F> {
    forward!(Vec<T>);
}
impl<T: Clone, F: Mapping<T, Output = u64>> ApplyRule<Incremental<Vec<T>, F>> for VecChange<T> {
    fn apply_to(self, c: &mut Incremental<Vec<T>, F>) -> io::Result<()> {
        c.apply(self)
    }
}
impl<T: Clone, F: Mapping<T, Output = u64>> Incremental<Vec<T>, F> {
    pub fn insert(&mut self, at: usize, value: T) -> io::Result<()> {
        self.apply(VecChange::Insert { at, value })
    }
    pub fn delete(&mut self, at: usize) -> io::Result<()> {
        self.apply(VecChange::Remove { at })
    }
}
impl<T: Clone, F: Mapping<T, Output = u64>, const N: usize> Collection for Incremental<[T; N], F> {
    forward!([T; N]);
}
impl<T: Clone, F: Mapping<T, Output = u64>, const N: usize> ApplyRule<Incremental<[T; N], F>>
    for ArrayChange<T>
{
    fn apply_to(self, c: &mut Incremental<[T; N], F>) -> io::Result<()> {
        c.apply(self)
    }
}

impl<F: Mapping<String, Output = u64>> Collection for Incremental<IdRecords, F> {
    forward!(IdRecords);
}
impl<F: Mapping<String, Output = u64>> ApplyRule<Incremental<IdRecords, F>> for IdChange<String> {
    fn apply_to(self, c: &mut Incremental<IdRecords, F>) -> io::Result<()> {
        c.apply(self)
    }
}
impl<F: Mapping<String, Output = u64>> InsertAllocatedKey for Incremental<IdRecords, F> {
    type Value = String;
    fn insert_allocated_key(&mut self, id: u64, text: String, next_id: u64) -> io::Result<()> {
        self.apply(IdChange::Insert { id, text, next_id })
    }
}
impl<F: Mapping<String, Output = u64>> RemoveKey for Incremental<IdRecords, F> {
    fn remove_key(&mut self, id: u64) -> io::Result<()> {
        self.delete(id)
    }
}
impl<F: Mapping<String, Output = u64>> Incremental<IdRecords, F> {
    pub fn insert(&mut self, text: String) -> io::Result<u64> {
        let id = self.source.next_id();
        self.apply(self.source.prepare_insert(text)?)?;
        Ok(id)
    }
    pub fn delete(&mut self, id: u64) -> io::Result<()> {
        self.apply(IdChange::Delete { id })
    }
}

impl<K: Clone + Ord, V: Clone, F: Mapping<V, Output = u64>> Collection
    for Incremental<PersistentBPlusTree<K, V>, F>
{
    forward!(PersistentBPlusTree<K,V>);
}
impl<K: Clone + Ord, V: Clone, F: Mapping<V, Output = u64>> AssociateKey
    for Incremental<PersistentBPlusTree<K, V>, F>
{
    fn associate_key(&mut self, k: K, v: V) -> io::Result<()> {
        self.insert(k, v)
    }
}
impl<K: Clone + Ord, V: Clone, F: Mapping<V, Output = u64>> RemoveKey
    for Incremental<PersistentBPlusTree<K, V>, F>
{
    fn remove_key(&mut self, key: K) -> io::Result<()> {
        self.delete(key)
    }
}
impl<K: Clone + Ord, V: Clone, F: Mapping<V, Output = u64>>
    Incremental<PersistentBPlusTree<K, V>, F>
{
    /// Associate a new or existing key, preserving the tree's upsert semantics.
    pub fn insert(&mut self, key: K, value: V) -> io::Result<()> {
        self.apply(MapChange::Associate { key, value })
    }
    pub fn delete(&mut self, key: K) -> io::Result<()> {
        self.apply(MapChange::Remove { key })
    }
}

impl<T: Clone, F: Mapping<T, Output = u64>> crate::AppendPosition for Incremental<Vec<T>, F> {
    fn append_position(&mut self, value: T) -> io::Result<()> {
        self.apply(VecChange::Push(value))
    }
}
impl<T: Clone, F: Mapping<T, Output = u64>> crate::InsertPosition for Incremental<Vec<T>, F> {
    fn insert_position(&mut self, at: usize, value: T) -> io::Result<()> {
        self.insert(at, value)
    }
}
impl<T: Clone, F: Mapping<T, Output = u64>> crate::RemovePosition for Incremental<Vec<T>, F> {
    fn remove_position(&mut self, at: usize) -> io::Result<()> {
        self.delete(at)
    }
}
impl<T: Clone, F: Mapping<T, Output = u64>> crate::ReplacePosition for Incremental<Vec<T>, F> {
    fn replace_position(&mut self, at: usize, value: T) -> io::Result<()> {
        self.apply(VecChange::Replace { at, value })
    }
}
impl<T: Clone, F: Mapping<T, Output = u64>, const N: usize> crate::ReplacePosition
    for Incremental<[T; N], F>
{
    fn replace_position(&mut self, at: usize, value: T) -> io::Result<()> {
        self.apply(ArrayChange::Replace { at, value })
    }
}

pub(crate) fn staged_total<C: DeltaSource, F: Mapping<C::Value, Output = u64>>(
    source: &C,
    mapping: &F,
    total: u64,
    change: &C::Change,
) -> u64 {
    let (old, new) = source.delta(change);
    let term = |v: Option<&C::Value>| v.map_or(0, |x| mapping.apply_ref(x));
    total.wrapping_sub(term(old)).wrapping_add(term(new))
}
