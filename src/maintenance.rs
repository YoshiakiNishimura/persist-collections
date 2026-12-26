//! Owned secondary data for mutable, ordered u64 collections.
use crate::{
    ApplyRule, AssociateKey, Collection, CollectionShape, Estimate, IdChange, IdRecords,
    InsertAllocatedKey, MapChange, OrderedAddresses, PersistentBPlusTree, QueryStats,
    RecordPredicate, RemoveKey, Shape, Statistics,
};
use std::{
    collections::HashMap,
    io,
    ops::{RangeBounds, RangeInclusive},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Maintenance {
    /// Edit only the changed ID in the ordered keys and text postings.
    Immediate,
    /// Coalesce touched IDs until an explicit flush. Never query dirty postings.
    Deferred,
    /// Recreate all secondary data after every successful change.
    Rebuild,
}

#[derive(Default, serde::Serialize, serde::Deserialize)]
pub(crate) struct Secondary {
    keys: Vec<u64>,
    by_text: HashMap<String, Vec<u64>>,
}

fn edit(ids: &mut Vec<u64>, id: u64, present: bool) {
    match (ids.binary_search(&id), present) {
        (Ok(i), false) => {
            ids.remove(i);
        }
        (Err(i), true) => ids.insert(i, id),
        _ => {}
    }
}

impl Secondary {
    fn build<C: QueryStats<Item: AsRef<str>>>(source: &C) -> Self {
        let mut data = Self::default();
        for (id, value) in source.entries() {
            data.keys.push(id);
            data.by_text
                .entry(value.as_ref().to_owned())
                .or_default()
                .push(id);
        }
        data
    }

    fn update(&mut self, id: u64, old: Option<&str>, new: Option<&str>) {
        if old == new {
            return;
        }
        if old.is_some() != new.is_some() {
            edit(&mut self.keys, id, new.is_some());
        }
        if let Some(text) = old {
            let ids = self
                .by_text
                .get_mut(text)
                .expect("previously indexed value");
            edit(ids, id, false);
            if ids.is_empty() {
                self.by_text.remove(text);
            }
        }
        if let Some(text) = new {
            edit(self.by_text.entry(text.to_owned()).or_default(), id, true);
        }
    }

    fn ids(&self, t: &str) -> &[u64] {
        self.by_text.get(t).map_or(&[], Vec::as_slice)
    }
}

fn count(ids: &[u64], bounds: &RangeInclusive<u64>) -> u64 {
    if bounds.is_empty() {
        return 0;
    }
    (ids.partition_point(|id| id <= bounds.end()) - ids.partition_point(|id| id < bounds.start()))
        as u64
}

/// Owns the source so that all supported mutations pass through maintenance.
/// Ordered key and posting lists also provide exact range and frequency statistics.
pub struct Maintained<C> {
    source: C,
    policy: Maintenance,
    index: Secondary,
    // Text at the last clean version, once per touched ID.
    pending: HashMap<u64, Option<String>>,
}

impl<C: QueryStats<Item: AsRef<str>>> Maintained<C> {
    pub fn new(source: C, policy: Maintenance) -> Self {
        let index = Secondary::build(&source);
        Self {
            source,
            policy,
            index,
            pending: HashMap::new(),
        }
    }
    pub fn source(&self) -> &C {
        &self.source
    }
    pub fn into_inner(self) -> C {
        self.source
    }
    pub fn pending_count(&self) -> usize {
        self.pending.len()
    }
    pub fn flush(&mut self) {
        for (id, old) in self.pending.drain() {
            self.index
                .update(id, old.as_deref(), self.source.at(id).map(AsRef::as_ref));
        }
    }
    pub fn rebuild(&mut self) {
        self.index = Secondary::build(&self.source);
        self.pending.clear();
    }
    pub fn set_policy(&mut self, policy: Maintenance) {
        if self.policy != policy {
            self.flush();
            self.policy = policy;
        }
    }

    fn change(&mut self, id: u64, change: C::Change) -> io::Result<()> {
        let old = match self.policy {
            Maintenance::Rebuild => None,
            Maintenance::Deferred if self.pending.contains_key(&id) => None,
            _ => self.source.at(id).map(|v| v.as_ref().to_owned()),
        };
        self.source.apply(change)?;
        match self.policy {
            Maintenance::Immediate => {
                self.index
                    .update(id, old.as_deref(), self.source.at(id).map(AsRef::as_ref))
            }
            Maintenance::Deferred => {
                self.pending.entry(id).or_insert(old);
            }
            Maintenance::Rebuild => self.rebuild(),
        }
        Ok(())
    }
}

impl Maintained<IdRecords> {
    pub fn insert(&mut self, text: String) -> io::Result<u64> {
        let change = self.source.prepare_insert(text)?;
        let IdChange::Insert { id, .. } = change else {
            unreachable!()
        };
        self.change(id, change)?;
        Ok(id)
    }
    pub fn delete(&mut self, id: u64) -> io::Result<()> {
        self.remove_key(id)
    }
}

impl<V: AsRef<str>> Maintained<PersistentBPlusTree<u64, V>> {
    pub fn insert(&mut self, id: u64, value: V) -> io::Result<()> {
        self.associate_key(id, value)
    }
    pub fn delete(&mut self, id: u64) -> io::Result<()> {
        self.remove_key(id)
    }
}

impl<C: CollectionShape> CollectionShape for Maintained<C> {
    const SHAPE: Shape = C::SHAPE;
}

impl Collection for Maintained<IdRecords> {
    type Address = u64;
    type Item = crate::IdRecord;
    type Change = IdChange<String>;

    fn entries(&self) -> impl Iterator<Item = (u64, &Self::Item)> {
        self.source.entries()
    }
    fn at(&self, id: u64) -> Option<&Self::Item> {
        self.source.at(id)
    }
    fn apply(&mut self, change: Self::Change) -> io::Result<()> {
        let (IdChange::Insert { id, .. } | IdChange::Delete { id }) = change;
        self.change(id, change)
    }
}

impl<V: AsRef<str>> Collection for Maintained<PersistentBPlusTree<u64, V>> {
    type Address = u64;
    type Item = V;
    type Change = MapChange<u64, V>;

    fn entries(&self) -> impl Iterator<Item = (u64, &V)> {
        self.source.entries()
    }
    fn at(&self, id: u64) -> Option<&V> {
        self.source.at(id)
    }
    fn apply(&mut self, change: Self::Change) -> io::Result<()> {
        let (MapChange::Associate { key, .. } | MapChange::Remove { key }) = change;
        self.change(key, change)
    }
}

impl ApplyRule<Maintained<IdRecords>> for IdChange<String> {
    fn apply_to(self, c: &mut Maintained<IdRecords>) -> io::Result<()> {
        c.apply(self)
    }
}
impl InsertAllocatedKey for Maintained<IdRecords> {
    type Value = String;
    fn insert_allocated_key(&mut self, id: u64, text: String, next_id: u64) -> io::Result<()> {
        self.apply(IdChange::Insert { id, text, next_id })
    }
}
impl RemoveKey for Maintained<IdRecords> {
    fn remove_key(&mut self, id: u64) -> io::Result<()> {
        self.apply(IdChange::Delete { id })
    }
}
impl<V: AsRef<str>> AssociateKey for Maintained<PersistentBPlusTree<u64, V>> {
    fn associate_key(&mut self, key: u64, value: V) -> io::Result<()> {
        self.apply(MapChange::Associate { key, value })
    }
}
impl<V: AsRef<str>> RemoveKey for Maintained<PersistentBPlusTree<u64, V>> {
    fn remove_key(&mut self, key: u64) -> io::Result<()> {
        self.apply(MapChange::Remove { key })
    }
}

impl<C: QueryStats> OrderedAddresses for Maintained<C>
where
    Self: Collection<Address = u64, Item = C::Item>,
{
    fn entries_in(
        &self,
        bounds: impl RangeBounds<u64>,
    ) -> impl Iterator<Item = (u64, &Self::Item)> {
        self.source.entries_in(bounds)
    }
}

impl<C: QueryStats> QueryStats for Maintained<C>
where
    Self: Collection<Address = u64, Item = C::Item>,
{
    const BUFFERS_RANGE: bool = C::BUFFERS_RANGE;
    fn entry_count(&self) -> usize {
        self.source.entry_count()
    }
    fn pending_index_edits(&self) -> bool {
        !self.pending.is_empty()
    }
    fn posting_ids(&self, text: &str) -> Option<&[u64]> {
        self.pending.is_empty().then(|| self.index.ids(text))
    }
    fn live_estimate<T: AsRef<str>>(&self, p: &RecordPredicate<T>) -> Option<Estimate> {
        self.estimate(p, self.entry_count() as u64)
    }
}

impl<C, T: AsRef<str>> Statistics<T> for Maintained<C> {
    fn estimate(&self, p: &RecordPredicate<T>, _: u64) -> Option<Estimate> {
        if !self.pending.is_empty() {
            return None;
        }
        let bounds = p.id_bounds();
        let candidates = count(&self.index.keys, &bounds);
        let matches = match crate::statistics::equality(p) {
            Ok(None) => candidates,
            Ok(Some(t)) => count(self.index.ids(t), &bounds),
            Err(()) => 0,
        };
        Some(Estimate {
            candidates,
            matches,
        })
    }
}

#[cfg(all(feature = "json", feature = "checksum"))]
impl Maintained<IdRecords> {
    pub(crate) fn secondary(&self) -> &Secondary {
        &self.index
    }

    /// Validate the complete relation, including ordering and negative lookups.
    /// A sequence number alone cannot identify a store or a replaced WAL tail.
    pub(crate) fn restore_index(source: IdRecords, index: Secondary) -> Result<Self, IdRecords> {
        let valid = index
            .keys
            .iter()
            .copied()
            .eq(source.entries().map(|(id, _)| id))
            && index.by_text.iter().all(|(text, ids)| {
                !ids.is_empty()
                    && ids.windows(2).all(|w| w[0] < w[1])
                    && ids
                        .iter()
                        .all(|&id| source.at(id).is_some_and(|r| r.text() == text))
            })
            && index.by_text.values().map(Vec::len).sum::<usize>() == index.keys.len();
        if !valid {
            return Err(source);
        }
        Ok(Self {
            source,
            index,
            policy: Maintenance::Immediate,
            pending: HashMap::new(),
        })
    }
}
