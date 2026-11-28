use std::{ops::RangeBounds, sync::Arc};

const MIN_CAPACITY: usize = 16;
const LEAF_SEGMENT: usize = 16;

struct Entry<K, V> {
    key: K,
    value: Arc<V>,
}

struct Packed<K, V> {
    slots: Vec<Option<Entry<K, V>>>,
    positions: Vec<usize>,
}

/// An immutable Packed Memory Array ordered map.
///
/// Entries remain sorted in a gapped array. Updates rebalance the smallest
/// sufficiently sparse aligned segment, while a compact rank directory gives
/// logarithmic lookup. Values are shared between versions. The slot array is
/// copied per update, making this a correctness and locality baseline rather
/// than the batch-parallel CPMA algorithm from the research paper.
#[must_use = "updates return a new map version; the original remains unchanged"]
pub struct PersistentPackedMemoryMap<K, V> {
    packed: Arc<Packed<K, V>>,
}

pub struct PackedMemoryMapIter<'a, K, V> {
    packed: &'a Packed<K, V>,
    next: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PackedMemoryMapStats {
    pub entries: usize,
    pub capacity: usize,
    pub gaps: usize,
}

impl<K, V> Clone for PersistentPackedMemoryMap<K, V> {
    fn clone(&self) -> Self {
        Self {
            packed: self.packed.clone(),
        }
    }
}

impl<K, V> Default for PersistentPackedMemoryMap<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> PersistentPackedMemoryMap<K, V> {
    pub fn new() -> Self {
        Self {
            packed: Arc::new(Packed {
                slots: std::iter::repeat_with(|| None).take(MIN_CAPACITY).collect(),
                positions: Vec::new(),
            }),
        }
    }

    pub fn len(&self) -> usize {
        self.packed.positions.len()
    }

    pub fn is_empty(&self) -> bool {
        self.packed.positions.is_empty()
    }

    pub fn iter(&self) -> PackedMemoryMapIter<'_, K, V> {
        PackedMemoryMapIter {
            packed: &self.packed,
            next: 0,
        }
    }

    pub fn stats(&self) -> PackedMemoryMapStats {
        PackedMemoryMapStats {
            entries: self.len(),
            capacity: self.packed.slots.len(),
            gaps: self.packed.slots.len() - self.len(),
        }
    }
}

impl<K: Ord, V> PersistentPackedMemoryMap<K, V> {
    fn search(&self, key: &K) -> Result<usize, usize> {
        self.packed.positions.binary_search_by(|position| {
            self.packed.slots[*position]
                .as_ref()
                .expect("rank directory points to an entry")
                .key
                .cmp(key)
        })
    }

    pub fn get(&self, key: &K) -> Option<&V> {
        let rank = self.search(key).ok()?;
        let position = self.packed.positions[rank];
        Some(
            self.packed.slots[position]
                .as_ref()
                .expect("rank directory points to an entry")
                .value
                .as_ref(),
        )
    }

    pub fn contains_key(&self, key: &K) -> bool {
        self.search(key).is_ok()
    }

    pub fn visit_range<R, F>(&self, bounds: R, mut visitor: F)
    where
        R: RangeBounds<K>,
        F: FnMut(&K, &V),
    {
        for (key, value) in self.iter() {
            if bounds.contains(key) {
                visitor(key, value);
            }
        }
    }
}

impl<K: Clone + Ord, V> PersistentPackedMemoryMap<K, V> {
    pub fn with_inserted(&self, key: K, value: V) -> Self {
        let value = Arc::new(value);
        match self.search(&key) {
            Ok(rank) => {
                let mut slots = clone_slots(&self.packed.slots);
                let position = self.packed.positions[rank];
                slots[position] = Some(Entry { key, value });
                Self {
                    packed: Arc::new(Packed {
                        slots,
                        positions: self.packed.positions.clone(),
                    }),
                }
            }
            Err(rank) => self.insert_new(rank, Entry { key, value }),
        }
    }

    pub fn without(&self, key: &K) -> Self {
        let Ok(rank) = self.search(key) else {
            return self.clone();
        };
        let mut slots = clone_slots(&self.packed.slots);
        slots[self.packed.positions[rank]] = None;
        let len = self.len() - 1;
        if slots.len() > MIN_CAPACITY && len.saturating_mul(4) < slots.len() {
            let entries = slots.into_iter().flatten().collect();
            return from_entries(entries, target_capacity(len));
        }
        Self {
            packed: Arc::new(Packed {
                positions: positions(&slots),
                slots,
            }),
        }
    }

    pub fn compacted(&self) -> Self {
        let entries = clone_slots(&self.packed.slots)
            .into_iter()
            .flatten()
            .collect();
        from_entries(entries, target_capacity(self.len()))
    }

    /// Apply an insertion batch with one final redistribution.
    ///
    /// Repeated keys use the last value encountered in the batch.
    pub fn with_inserted_batch<I>(&self, updates: I) -> Self
    where
        I: IntoIterator<Item = (K, V)>,
    {
        let mut entries = clone_slots(&self.packed.slots)
            .into_iter()
            .flatten()
            .collect::<Vec<_>>();
        for (key, value) in updates {
            let entry = Entry {
                key,
                value: Arc::new(value),
            };
            match entries.binary_search_by(|current| current.key.cmp(&entry.key)) {
                Ok(at) => entries[at] = entry,
                Err(at) => entries.insert(at, entry),
            }
        }
        let capacity = target_capacity(entries.len());
        from_entries(entries, capacity)
    }

    /// Apply a deletion batch with one final redistribution.
    pub fn without_batch<I>(&self, keys: I) -> Self
    where
        I: IntoIterator<Item = K>,
    {
        let mut entries = clone_slots(&self.packed.slots)
            .into_iter()
            .flatten()
            .collect::<Vec<_>>();
        for key in keys {
            if let Ok(at) = entries.binary_search_by(|entry| entry.key.cmp(&key)) {
                entries.remove(at);
            }
        }
        let capacity = target_capacity(entries.len());
        from_entries(entries, capacity)
    }

    fn insert_new(&self, rank: usize, entry: Entry<K, V>) -> Self {
        let mut slots = clone_slots(&self.packed.slots);
        let target = if rank == self.len() {
            self.packed
                .positions
                .last()
                .map_or(0, |position| position + 1)
        } else {
            self.packed.positions[rank]
        }
        .min(slots.len() - 1);

        let mut segment_size = LEAF_SEGMENT.min(slots.len());
        let mut selected = None;
        while segment_size <= slots.len() {
            let start = target / segment_size * segment_size;
            let end = (start + segment_size).min(slots.len());
            let occupied = slots[start..end].iter().flatten().count();
            let level_fraction = segment_size as f64 / slots.len() as f64;
            let maximum_density = 1.0 - 0.25 * level_fraction;
            if (occupied + 1) as f64 <= maximum_density * (end - start) as f64 {
                selected = Some((start, end));
                break;
            }
            if segment_size == slots.len() {
                break;
            }
            segment_size = (segment_size * 2).min(slots.len());
        }

        let (start, end) = match selected {
            Some(segment) => segment,
            None => {
                let mut entries = slots.into_iter().flatten().collect::<Vec<_>>();
                entries.insert(rank, entry);
                return from_entries(entries, self.packed.slots.len() * 2);
            }
        };
        let before = slots[..start].iter().flatten().count();
        let local_rank = rank - before;
        let mut entries = slots[start..end]
            .iter()
            .flatten()
            .map(clone_entry)
            .collect::<Vec<_>>();
        entries.insert(local_rank, entry);
        for slot in &mut slots[start..end] {
            *slot = None;
        }
        distribute(&mut slots[start..end], entries);
        Self {
            packed: Arc::new(Packed {
                positions: positions(&slots),
                slots,
            }),
        }
    }
}

impl<'a, K, V> Iterator for PackedMemoryMapIter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        let position = *self.packed.positions.get(self.next)?;
        self.next += 1;
        let entry = self.packed.slots[position]
            .as_ref()
            .expect("rank directory points to an entry");
        Some((&entry.key, entry.value.as_ref()))
    }
}

fn clone_entry<K: Clone, V>(entry: &Entry<K, V>) -> Entry<K, V> {
    Entry {
        key: entry.key.clone(),
        value: entry.value.clone(),
    }
}

fn clone_slots<K: Clone, V>(slots: &[Option<Entry<K, V>>]) -> Vec<Option<Entry<K, V>>> {
    slots
        .iter()
        .map(|slot| slot.as_ref().map(clone_entry))
        .collect()
}

fn positions<K, V>(slots: &[Option<Entry<K, V>>]) -> Vec<usize> {
    slots
        .iter()
        .enumerate()
        .filter_map(|(position, slot)| slot.as_ref().map(|_| position))
        .collect()
}

fn target_capacity(len: usize) -> usize {
    (len.saturating_mul(2))
        .max(MIN_CAPACITY)
        .next_power_of_two()
}

fn from_entries<K, V>(
    entries: Vec<Entry<K, V>>,
    capacity: usize,
) -> PersistentPackedMemoryMap<K, V> {
    let mut slots = std::iter::repeat_with(|| None)
        .take(capacity.max(MIN_CAPACITY))
        .collect::<Vec<_>>();
    distribute(&mut slots, entries);
    PersistentPackedMemoryMap {
        packed: Arc::new(Packed {
            positions: positions(&slots),
            slots,
        }),
    }
}

fn distribute<K, V>(slots: &mut [Option<Entry<K, V>>], entries: Vec<Entry<K, V>>) {
    let count = entries.len();
    if count == 0 {
        return;
    }
    let capacity = slots.len();
    for (index, entry) in entries.into_iter().enumerate() {
        let position = ((index + 1) * capacity / (count + 1)).min(capacity - 1);
        debug_assert!(slots[position].is_none());
        slots[position] = Some(entry);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    #[test]
    fn local_rebalancing_preserves_map_semantics() {
        let mut map = PersistentPackedMemoryMap::new();
        let empty = map.clone();
        let mut expected = BTreeMap::new();
        for index in 0..2_000_i32 {
            let key = (index * 157) % 1201;
            map = map.with_inserted(key, index);
            expected.insert(key, index);
        }
        for key in (0..1201).step_by(3) {
            map = map.without(&key);
            expected.remove(&key);
        }
        assert!(empty.is_empty());
        assert_eq!(
            map.iter()
                .map(|(key, value)| (*key, *value))
                .collect::<Vec<_>>(),
            expected.into_iter().collect::<Vec<_>>()
        );
        assert_eq!(map.stats().entries, map.len());
    }

    #[test]
    fn compaction_keeps_gaps_and_contents() {
        let map = (0..100).fold(PersistentPackedMemoryMap::new(), |map, key| {
            map.with_inserted(key, key)
        });
        let compact = map.compacted();
        assert_eq!(
            map.iter().collect::<Vec<_>>(),
            compact.iter().collect::<Vec<_>>()
        );
        assert!(compact.stats().gaps >= compact.len());
    }

    #[test]
    fn batches_apply_duplicate_keys_and_deletions_once() {
        let map = PersistentPackedMemoryMap::new().with_inserted_batch([
            (2, "old"),
            (1, "one"),
            (2, "two"),
            (3, "three"),
        ]);
        assert_eq!(map.get(&2), Some(&"two"));
        let reduced = map.without_batch([1, 9]);
        assert_eq!(
            reduced.iter().collect::<Vec<_>>(),
            vec![(&2, &"two"), (&3, &"three")]
        );
        assert_eq!(map.len(), 3);
    }
}
