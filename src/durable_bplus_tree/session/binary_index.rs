use super::*;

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
