use super::*;

/// Linux mapping advice during validation and subsequent probing.
/// Both hints affect all users of the same mapping. Coordinate readers
/// when their access patterns differ. This does not change file contents.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IndexAccess {
    pub build: AccessPattern,
    pub query: AccessPattern,
}

impl IndexAccess {
    fn run<T>(
        self,
        mut apply: impl FnMut(AccessPattern) -> io::Result<()>,
        build: impl FnOnce() -> io::Result<T>,
    ) -> io::Result<T> {
        apply(self.build)?;
        let result = build();
        // Also switch after a budget rejection or decoding error. Preserve
        // the primary error when the second advice call fails as well.
        let switched = apply(self.query);
        result.and_then(|value| switched.map(|()| value))
    }
}

/// One sorted key and one borrowed value slice per row in a pinned mapping.
/// No index entry or value is persisted. The mapping must stay immutable
/// for the entire session, as required by [ReadSession::map_committed].
pub struct MappedBinaryIndex<'a, K> {
    rows: Vec<(K, &'a [u8])>,
}

impl<'a, K: Ord> MappedBinaryIndex<'a, K> {
    /// Inline storage reserved for keys and slice descriptors.
    pub fn reserved_bytes(&self) -> usize {
        self.rows.capacity() * size_of::<(K, &[u8])>()
    }

    /// Look up a value without decoding or copying the page again.
    pub fn get(&self, key: &K) -> Option<&'a [u8]> {
        let i = self.rows.binary_search_by(|(k, _)| k.cmp(key)).ok()?;
        Some(self.rows[i].1)
    }

    /// Inclusive ascending interval. Inverted intervals are empty.
    pub fn range(&self, first: &K, last: &K) -> &[(K, &'a [u8])] {
        if first > last {
            return &[];
        }
        &self.rows[leaf_bounds(&self.rows, first, last)]
    }
}

impl<K: Copy + Ord + DeserializeOwned> ReadSession<K, crate::BinaryValue, crate::Postcard> {
    /// As [Self::mapped_binary_index], with an explicit readahead plan.
    /// If the build hint fails, construction does not start. A failed query
    /// hint after successful construction returns an error, not an index.
    pub fn mapped_binary_index_with_access(
        &self,
        budget: usize,
        access: IndexAccess,
    ) -> io::Result<Option<MappedBinaryIndex<'_, K>>> {
        access.run(
            |p| self.advise_mapping(p),
            || self.mapped_binary_index(budget),
        )
    }

    /// As [Self::mapped_leaf_index], using the same hint error semantics
    /// as [Self::mapped_binary_index_with_access].
    pub fn mapped_leaf_index_with_access(
        &self,
        budget: usize,
        access: IndexAccess,
    ) -> io::Result<Option<MappedLeafIndex<'_, K>>> {
        access.run(
            |p| self.advise_mapping(p),
            || self.mapped_leaf_index(budget),
        )
    }

    /// Build a disposable index by validating the full mapped snapshot once.
    /// Returns None when the requested table exceeds the inline byte budget.
    /// This budget excludes traversal scratch, mappings and any existing page
    /// pool. Prefer CachePolicy::Disabled when using only the index.
    /// Nonempty snapshots require [Self::map_committed] before construction.
    pub fn mapped_binary_index(
        &self,
        budget: usize,
    ) -> io::Result<Option<MappedBinaryIndex<'_, K>>> {
        let Ok(count) = usize::try_from(self.state.len) else {
            return Ok(None);
        };
        if count > budget / size_of::<(K, &[u8])>() {
            return Ok(None);
        }
        let mut index = MappedBinaryIndex { rows: Vec::new() };
        index
            .rows
            .try_reserve_exact(count)
            .map_err(io::Error::other)?;
        if index.reserved_bytes() > budget {
            return Ok(None);
        }
        self.walk_mapped(|_, rows| {
            index.rows.extend(rows);
            Ok(true)
        })?;
        Ok(Some(index))
    }

    /// Build one fence key and address per validated leaf. The budget
    /// covers the retained table, not temporary decoding or mapped bytes.
    /// Unlike [Self::mapped_binary_index], this decodes a leaf on demand.
    pub fn mapped_leaf_index(&self, budget: usize) -> io::Result<Option<MappedLeafIndex<'_, K>>> {
        let cap = budget / size_of::<Link<K>>();
        if self.state.len.div_ceil(FANOUT as u64) > cap as u64 {
            return Ok(None);
        }
        let mut leaves = Vec::new();
        let complete = self.walk_mapped(|link, _| {
            if leaves.len() == cap {
                return Ok(false);
            }
            if leaves.len() == leaves.capacity() {
                let target = leaves.len().saturating_mul(2).max(1).min(cap);
                leaves
                    .try_reserve_exact(target - leaves.len())
                    .map_err(io::Error::other)?;
                if leaves.capacity() > cap {
                    return Ok(false);
                }
            }
            leaves.push(link);
            Ok(true)
        })?;
        Ok(complete.then_some(MappedLeafIndex {
            session: self,
            leaves,
        }))
    }

    fn mapped_page(&self, link: &Link<K>) -> io::Result<Page<K, &[u8]>> {
        let reader = self
            .pages
            .as_ref()
            .ok_or_else(|| invalid("missing index reader"))?;
        let map = reader.mapping.as_deref().ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                "index requires a pinned mapping",
            )
        })?;
        let mut payload = mapped_payload(map, reader.end, link.address)?;
        crate::Postcard::read_header(&mut payload)?;
        let page: Page<K, &[u8]> = crate::Postcard::body(payload)?;
        PageReader::<crate::Postcard>::validate_page(link, page)
    }

    fn walk_mapped<'a>(
        &'a self,
        mut emit: impl FnMut(Link<K>, Vec<(K, &'a [u8])>) -> io::Result<bool>,
    ) -> io::Result<bool> {
        let Some(root) = &self.state.root else {
            if self.state.len != 0 {
                return Err(invalid("missing index root"));
            }
            return Ok(true);
        };
        let mut stack = vec![root.clone()];
        let mut remaining = self.state.len;
        let mut previous = None;
        while let Some(link) = stack.pop() {
            match self.mapped_page(&link)? {
                Page::Branch(children) => stack.extend(children.into_iter().rev()),
                Page::Leaf(rows) => {
                    if rows.len() as u64 > remaining || previous.is_some_and(|k| k >= link.first) {
                        return Err(invalid("invalid mapped leaf sequence"));
                    }
                    remaining -= rows.len() as u64;
                    previous = rows.last().map(|p| p.0);
                    if !emit(link, rows)? {
                        return Ok(false);
                    }
                }
            }
        }
        if remaining != 0 {
            return Err(invalid("mapped row count mismatch"));
        }
        Ok(true)
    }
}

/// Sparse directory bound to a single immutable mapped snapshot.
pub struct MappedLeafIndex<'a, K> {
    session: &'a ReadSession<K, crate::BinaryValue, crate::Postcard>,
    leaves: Vec<Link<K>>,
}

impl<K: Copy + Ord + DeserializeOwned> MappedLeafIndex<'_, K> {
    /// Capacity of the fence array in bytes.
    pub fn reserved_bytes(&self) -> usize {
        self.leaves.capacity() * size_of::<Link<K>>()
    }

    fn read(&self, link: &Link<K>) -> io::Result<Vec<(K, &[u8])>> {
        match self.session.mapped_page(link)? {
            Page::Leaf(rows) => Ok(rows),
            Page::Branch(_) => Err(invalid("expected indexed leaf")),
        }
    }

    /// Decode the last leaf whose lower fence does not exceed the key.
    pub fn get(&self, key: &K) -> io::Result<Option<&[u8]>> {
        let end = self.leaves.partition_point(|link| &link.first <= key);
        let Some(link) = self.leaves[..end].last() else {
            return Ok(None);
        };
        let rows = self.read(link)?;
        Ok(rows
            .binary_search_by_key(key, |r| r.0)
            .ok()
            .map(|i| rows[i].1))
    }

    /// Visit an inclusive interval in key order. An error stops traversal;
    /// the callback may have already seen earlier rows.
    pub fn visit<'a>(
        &'a self,
        first: &K,
        last: &K,
        mut emit: impl FnMut(K, &'a [u8]),
    ) -> io::Result<()> {
        if first > last {
            return Ok(());
        }
        let start = self
            .leaves
            .partition_point(|link| &link.first <= first)
            .saturating_sub(1);
        for link in &self.leaves[start..] {
            if &link.first > last {
                break;
            }
            let rows = self.read(link)?;
            for &(k, v) in &rows[leaf_bounds(&rows, first, last)] {
                emit(k, v);
            }
        }
        Ok(())
    }
}

impl<K: Clone + Ord + DeserializeOwned> ReadSession<K, crate::BinaryValue, crate::Postcard> {
    /// Automatically gate adaptive_binary_batch with Linux I/O observations.
    /// An already pinned immutable mapping is required for mapped probes.
    /// Counter changes affect the following batch. Reset heat before a known
    /// workload change. Empty batches contribute no evidence.
    pub fn observed_binary_batch(
        &mut self,
        keys: &[K],
        unit: std::num::NonZeroU64,
        heat: &mut crate::adaptive::ReadHeat,
    ) -> io::Result<(Vec<Option<crate::BinaryValue>>, bool)> {
        if keys.is_empty() {
            return Ok((Vec::new(), false));
        }
        if !self.pages.as_ref().is_some_and(|r| r.mapping.is_some()) {
            heat.reset();
            return self.adaptive_binary_batch(keys, unit, false, &mut heat.controller);
        }
        let before = crate::adaptive::ReadHeat::sample();
        let result = self.adaptive_binary_batch(
            keys,
            unit,
            before.is_some() && heat.warm(),
            &mut heat.controller,
        );
        if result.is_ok() {
            heat.complete(before, crate::adaptive::ReadHeat::sample());
        } else {
            heat.reset();
        }
        result
    }

    /// Compare positioned reads with a mapping already pinned by map_committed.
    /// Supply a separate controller per stream and start with false. Only mark
    /// batches warm after observing residency or warming the working set.
    /// Cold batches and absent mappings reset the controller to positioned.
    /// The returned flag identifies the path selected, including probe batches.
    /// This never creates a mapping. Its safety contract remains in effect
    /// through positioned batches until use_positioned_reads or session drop.
    pub fn adaptive_binary_batch(
        &mut self,
        keys: &[K],
        unit: std::num::NonZeroU64,
        warm: bool,
        controller: &mut crate::adaptive::PairedLatency,
    ) -> io::Result<(Vec<Option<crate::BinaryValue>>, bool)> {
        let Some(count) = std::num::NonZeroUsize::new(keys.len()) else {
            return Ok((Vec::new(), false));
        };
        let eligible = warm && self.pages.as_ref().is_some_and(|r| r.mapping.is_some());
        if !eligible {
            controller.restart();
        }
        let mapped = eligible && controller.use_alternative();
        let start = std::time::Instant::now();
        let saved = if mapped {
            None
        } else {
            self.pages.as_mut().and_then(|r| r.mapping.take())
        };
        let result = self.get_binary_batch(keys, unit, BinaryBatch::Direct);
        if let Some(mapping) = saved {
            self.pages.as_mut().expect("pinned reader").mapping = Some(mapping);
        }
        let rows = result?;
        if eligible {
            controller.observe(count, start.elapsed());
        }
        Ok((rows, mapped))
    }
}

#[cfg(test)]
mod access_tests {
    use super::*;

    #[test]
    fn advice_order_and_first_error() {
        use AccessPattern::{Normal, Random};
        for mask in 0..8 {
            let mut hints = Vec::new();
            let mut built = false;
            let check = |bit: i32| {
                if mask & bit == 0 {
                    Ok(())
                } else {
                    Err(io::Error::other(bit.to_string()))
                }
            };
            let result = IndexAccess {
                build: Normal,
                query: Random,
            }
            .run(
                |p| {
                    hints.push(p);
                    check(if p == Normal { 1 } else { 4 })
                },
                || {
                    built = true;
                    check(2)
                },
            );
            assert_eq!(built, mask & 1 == 0);
            assert_eq!(
                hints,
                if built {
                    vec![Normal, Random]
                } else {
                    vec![Normal]
                }
            );
            assert_eq!(
                result.err().map(|e| e.to_string()),
                [1, 2, 4]
                    .into_iter()
                    .find(|b| mask & b != 0)
                    .map(|b| b.to_string())
            );
        }
    }
}
