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
        let Some(root) = &self.state.root else {
            if count != 0 {
                return Err(invalid("missing index root"));
            }
            return Ok(Some(MappedBinaryIndex { rows: Vec::new() }));
        };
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
        let mut index = MappedBinaryIndex { rows: Vec::new() };
        index
            .rows
            .try_reserve_exact(count)
            .map_err(io::Error::other)?;
        if index.reserved_bytes() > budget {
            return Ok(None);
        }
        let mut stack = vec![root.clone()];
        while let Some(link) = stack.pop() {
            let mut payload = mapped_payload(map, reader.end, link.address)?;
            crate::Postcard::read_header(&mut payload)?;
            let page: Page<K, &[u8]> = crate::Postcard::body(payload)?;
            match PageReader::<crate::Postcard>::validate_page(&link, page)? {
                Page::Branch(children) => stack.extend(children.into_iter().rev()),
                Page::Leaf(rows) => {
                    if rows.len() > count - index.rows.len()
                        || index.rows.last().is_some_and(|(k, _)| k >= &link.first)
                    {
                        return Err(invalid("invalid mapped leaf sequence"));
                    }
                    index.rows.extend(rows);
                }
            }
        }
        if index.rows.len() != count {
            return Err(invalid("mapped row count mismatch"));
        }
        Ok(Some(index))
    }
}
