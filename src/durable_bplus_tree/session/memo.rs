//! Reuse leaf decoding across scans without relying on file or generation identity.
use super::*;

struct Entry<K, V> {
    payload: Box<[u8]>,
    page: Page<K, V>,
}

/// Caller-owned FIFO of decoded range leaves. Each hit requires a fresh read,
/// exact payload equality (including any checksum) and a matching fence.
/// No file handle or snapshot is retained. Use separate caches across trust domains.
///
/// Requires deterministic, context-independent decoding and immutable keys and
/// values. Do not mutate borrowed data through interior mutability. Discard this
/// cache if the codec's semantics change. A hit skips decoding, including its
/// checksum computation, because every byte was already validated on admission.
pub struct ScanMemo<K, V, F> {
    entries: HashMap<u64, Entry<K, V>>,
    fifo: VecDeque<u64>,
    limit: usize,
    used: usize,
    hits: u64,
    format: PhantomData<F>,
}

impl<K, V, F> ScanMemo<K, V, F> {
    /// Limit the retained encoded payload bytes. Decoded values and bookkeeping
    /// use additional memory. Zero disables admission.
    pub fn new(limit: usize) -> Self {
        Self {
            entries: HashMap::new(),
            fifo: VecDeque::new(),
            limit,
            used: 0,
            hits: 0,
            format: PhantomData,
        }
    }

    /// Encoded bytes currently retained.
    pub fn encoded_bytes(&self) -> usize {
        self.used
    }

    /// Cumulative number of leaf decodes avoided, saturating at u64::MAX.
    pub fn hits(&self) -> u64 {
        self.hits
    }

    fn admit(&mut self, address: u64, payload: &[u8], page: Page<K, V>) {
        if payload.is_empty() || payload.len() > self.limit {
            return;
        }
        if let Some(old) = self.entries.remove(&address) {
            self.used -= old.payload.len();
            self.fifo.retain(|&id| id != address);
        }
        while self.used > self.limit - payload.len() {
            let Some(id) = self.fifo.pop_front() else {
                return;
            };
            if let Some(old) = self.entries.remove(&id) {
                self.used -= old.payload.len();
            }
        }
        self.entries.insert(
            address,
            Entry {
                payload: payload.into(),
                page,
            },
        );
        self.fifo.push_back(address);
        self.used += payload.len();
    }
}

impl<K: Clone + Ord + DeserializeOwned, V: DeserializeOwned, F: SnapshotFormat>
    ReadSession<K, V, F>
{
    /// Visit an inclusive range in ascending order, borrowing rows for the
    /// callback only. See [ScanMemo] for the decoding contract. Does not use
    /// the session's point cache. A read or callback error can follow a prefix.
    pub fn try_visit_range_memoized(
        &self,
        first: &K,
        last: &K,
        memo: &mut ScanMemo<K, V, F>,
        mut emit: impl FnMut(&K, &V) -> io::Result<()>,
    ) -> io::Result<()> {
        let (Some(reader), Some(root)) = (&self.pages, &self.state.root) else {
            return Ok(());
        };
        if first > last {
            return Ok(());
        }
        let mut pending = vec![root.clone()];
        let mut previous = None;
        while let Some(link) = pending.pop() {
            let mut process = |bytes: &[u8]| -> io::Result<()> {
                let mut fresh = None;
                let page = if let Some(hit) = memo
                    .entries
                    .get(&link.address)
                    .filter(|e| e.payload.as_ref() == bytes)
                {
                    check_fence(&hit.page, &link)?;
                    memo.hits = cache_event(memo.hits);
                    &hit.page
                } else {
                    fresh.insert(PageReader::<F>::decode_page(&link, bytes)?)
                };
                match page {
                    Page::Branch(children) => {
                        let start = child_index(children, first);
                        let end = children.partition_point(|c| &c.first <= last);
                        pending.extend(children.iter().take(end).skip(start).rev().cloned());
                    }
                    Page::Leaf(rows) => {
                        if previous.as_ref().is_some_and(|key| key >= &link.first) {
                            return Err(invalid("leaf order"));
                        }
                        previous = rows.last().map(|(key, _)| key.clone());
                        for (k, v) in rows {
                            if first <= k && k <= last {
                                emit(k, v)?;
                            }
                        }
                        if let Some(leaf) = fresh {
                            memo.admit(link.address, bytes, leaf);
                        }
                    }
                }
                Ok(())
            };
            #[cfg(unix)]
            reader.read_prefix::<MAX_READ_PREFIX, _, _>(&link, None, &mut [], &mut process)?;
            #[cfg(not(unix))]
            {
                let (_, payload) = {
                    let _guard = self
                        .cursor_lock
                        .lock()
                        .map_err(|_| invalid("cursor lock"))?;
                    read_record_bytes(&reader.file, link.address, reader.end)?
                };
                process(&payload)?;
            }
        }
        Ok(())
    }
}
