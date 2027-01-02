//! Windowed range reads sharing the pinned point cache.
use super::*;

impl<K: Clone + Ord + DeserializeOwned, V: DeserializeOwned, F: SnapshotFormat>
    ReadSession<K, V, F>
{
    /// Visit a closed range in order, borrowing each row for one callback.
    /// All uses the session pool for both leaves and branches. Branches
    /// retains only branches. Disabled uses only the supplied scratch windows.
    /// Each probe updates the same counters as point reads. A resident page
    /// bypasses disk and decoding, including any checksum revalidation.
    ///
    /// Use deterministic decoding and immutable data, including nested fields.
    /// Do not mutate cached values through interior mutability. A full scan
    /// larger than the cache can displace hot pages. For one-off scans prefer
    /// the buffered visitor without admission.
    ///
    /// # Errors
    /// Stops on a read, validation or callback error. A prefix may already
    /// have been delivered. A failed miss is never admitted.
    pub fn try_visit_range_borrowed<const PREFETCH: bool>(
        &mut self,
        first: &K,
        last: &K,
        buffers: &mut ScanBuffers<PREFETCH>,
        emit: impl FnMut(&K, &V) -> io::Result<()>,
    ) -> io::Result<()> {
        self.borrowed_scan(first, last, buffers, emit, &mut ())
    }

    pub(super) fn borrowed_scan<const PREFETCH: bool>(
        &mut self,
        first: &K,
        last: &K,
        buffers: &mut ScanBuffers<PREFETCH>,
        mut emit: impl FnMut(&K, &V) -> io::Result<()>,
        probe: &mut impl ScanProbe<K, V>,
    ) -> io::Result<()> {
        let (Some(reader), Some(root)) = (&self.pages, &self.state.root) else {
            return Ok(());
        };
        if first > last {
            return Ok(());
        }
        let ScanBuffers {
            primary,
            secondary,
            start_aligned,
            ..
        } = buffers;
        primary.reset();
        if let Some(other) = secondary.as_mut() {
            other.reset();
        }
        let pool = &mut self.pool;
        let mut stack = vec![root.clone()];
        let mut initial = true;
        while let Some(link) = stack.pop() {
            let address = link.address;
            let since = probe.clock();
            let cached = if address == pool.root_address {
                pool.root_entry.as_ref()
            } else if let Some(i) = pool.resident_slot(address) {
                pool.direct[i].as_ref()
            } else {
                pool.entries.get(&address)
            };
            probe.looked(since);
            (pool.stats.hits, pool.stats.misses) =
                cache_probe(pool.stats.hits, pool.stats.misses, cached.is_some());
            let mut fresh = None;
            let page = if let Some((page, _)) = cached {
                check_fence(page, &link)?;
                probe.hit(page);
                page
            } else {
                let loaded = if initial
                    && *start_aligned
                    && primary
                        .boundary
                        .is_some_and(|unit| address.is_multiple_of(unit.get()))
                {
                    primary.read_initial(reader, &link, probe)?
                } else {
                    primary.read_charged(reader, &link, secondary.as_mut(), probe)?
                };
                &fresh.insert(loaded).0
            };
            match page {
                Page::Branch(children) => {
                    let start = child_index(children, first);
                    let end = children.partition_point(|c| &c.first <= last);
                    // Child admissions may evict this page before its siblings run.
                    stack.extend(children.iter().take(end).skip(start).rev().cloned());
                }
                Page::Leaf(rows) => {
                    initial = false;
                    let selected = if rows.first().is_some_and(|r| first <= &r.0)
                        && rows.last().is_some_and(|r| &r.0 <= last)
                    {
                        rows.as_slice()
                    } else {
                        &rows[leaf_bounds(rows, first, last)]
                    };
                    for (k, v) in selected {
                        emit(k, v)?;
                    }
                }
            }
            if let Some((page, charge)) = fresh {
                let since = probe.clock();
                pool.admit(address, page, charge);
                probe.admitted(since);
            }
        }
        Ok(())
    }
}
