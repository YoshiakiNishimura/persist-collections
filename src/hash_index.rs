//! A secondary index borrowing one immutable ordered version.
use crate::{ApplyRule, Collection, CollectionShape, OrderedAddresses, QueryStats, Shape};
use std::{collections::HashMap, convert::Infallible, io, ops::RangeBounds};

/// An ordered collection view with exact text postings. Build once and reuse.
/// As with predicates, the text projection must remain stable while borrowed.
///
/// ```compile_fail
/// use persist_collections::{HashIndex, PersistentBPlusTree, AssociateKey};
/// let mut tree = PersistentBPlusTree::<u64, String>::new();
/// let index = HashIndex::build(&tree);
/// tree.associate_key(1, String::new()).unwrap();
/// drop(index);
/// ```
pub struct HashIndex<'a, C: QueryStats> {
    source: &'a C,
    postings: HashMap<&'a str, Vec<(u64, &'a C::Item)>>,
}

impl<'a, C: QueryStats> HashIndex<'a, C>
where
    C::Item: AsRef<str>,
{
    pub fn build(source: &'a C) -> Self {
        let mut postings = HashMap::<_, Vec<_>>::new();
        for (id, value) in source.entries() {
            postings
                .entry(value.as_ref())
                .or_default()
                .push((id, value));
        }
        Self { source, postings }
    }
}

impl<C: QueryStats> CollectionShape for HashIndex<'_, C> {
    const SHAPE: Shape = C::SHAPE;
}

impl<C: QueryStats> ApplyRule<HashIndex<'_, C>> for Infallible {
    fn apply_to(self, _: &mut HashIndex<'_, C>) -> io::Result<()> {
        match self {}
    }
}

impl<C: QueryStats> Collection for HashIndex<'_, C> {
    type Address = u64;
    type Item = C::Item;
    type Change = Infallible;
    fn entries(&self) -> impl Iterator<Item = (u64, &Self::Item)> {
        self.source.entries()
    }
    fn at(&self, id: u64) -> Option<&Self::Item> {
        self.source.at(id)
    }
    fn apply(&mut self, change: Infallible) -> io::Result<()> {
        match change {}
    }
}

impl<C: QueryStats> OrderedAddresses for HashIndex<'_, C> {
    fn entries_in(
        &self,
        bounds: impl RangeBounds<u64>,
    ) -> impl Iterator<Item = (u64, &Self::Item)> {
        self.source.entries_in(bounds)
    }
}

impl<C: QueryStats> QueryStats for HashIndex<'_, C> {
    const BUFFERS_RANGE: bool = C::BUFFERS_RANGE;
    fn entry_count(&self) -> usize {
        self.source.entry_count()
    }
    fn postings(&self, text: &str) -> Option<&[(u64, &Self::Item)]> {
        Some(self.postings.get(text).map_or(&[], Vec::as_slice))
    }
}
