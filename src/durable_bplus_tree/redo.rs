//! Exclusive, ordered blind puts. Replaying a checkpoint twice is harmless.
use super::*;
use std::collections::BTreeMap;

const HEADER: usize = 28; // magic, schema, byte offset, length, header CRC

/// Single-owner Linux redo overlay. Use an existing, dedicated durable
/// directory. Never access its private base tree directly or mix files
/// between stores. The schema identifies K, V and the deterministic codec.
/// Recovery assumes durable acknowledged bytes and a prefix of the last
/// append. Checksum failures stop recovery. Call checkpoint to bound memory
/// and replay time. Dropping a handle does not require a checkpoint.
pub struct RedoTree<K, V, F> {
    tree: DurableBPlusTree<K, V, F>,
    log: File,
    pending: BTreeMap<K, V>,
    stopped: bool,
}

impl<
    K: Clone + Ord + Serialize + DeserializeOwned,
    V: Clone + Serialize + DeserializeOwned,
    F: SnapshotFormat,
> RedoTree<K, V, F>
{
    /// Hold the log lock until drop. A second opener fails without waiting.
    pub fn open(dir: impl AsRef<Path>, schema: u64) -> io::Result<Self> {
        let dir = dir.as_ref();
        let base = dir.join("base");
        let path = dir.join("puts.redo");
        let mut log = OpenOptions::new()
            .create(!base.try_exists()?)
            .read(true)
            .write(true)
            .truncate(false)
            .open(path)?;
        log.try_lock()?;
        if !base.try_exists()? && log.metadata()?.len() != 0 {
            return Err(invalid("missing redo base"));
        }
        let tree = DurableBPlusTree::open(base, schema)?;
        let mut pending = BTreeMap::new();
        let end = log.metadata()?.len();
        let mut pos = 0;
        while end - pos >= HEADER as u64 {
            let mut h = [0; HEADER];
            log.read_exact(&mut h)?;
            if &h[..4] != b"PCR1"
                || read_u64(&h[4..12]) != schema
                || read_u64(&h[12..20]) != pos
                || read_u32(&h[24..]) != crc32(&h[..24])
            {
                return Err(invalid("invalid redo header"));
            }
            let n = read_u32(&h[20..24]) as usize;
            if n > MAX_RECORD_BYTES {
                return Err(invalid("oversized redo frame"));
            }
            let size = (HEADER + n + 4) as u64;
            if end - pos < size {
                break;
            }
            let mut payload = vec![0; n];
            log.read_exact(&mut payload)?;
            let mut checksum = [0; 4];
            log.read_exact(&mut checksum)?;
            if crc32(&payload) != read_u32(&checksum) {
                return Err(invalid("invalid redo checksum"));
            }
            let (k, v) = F::decode_slice::<(K, V)>(&payload)?;
            pending.insert(k, v);
            pos += size;
        }
        if pos != end {
            log.set_len(pos)?;
        }
        log.seek(SeekFrom::Start(pos))?;
        log.sync_all()?;
        sync_directory(dir)?;
        Ok(Self {
            tree,
            log,
            pending,
            stopped: false,
        })
    }

    /// Seed an empty store before any put.
    pub fn load_sorted(&mut self, rows: impl IntoIterator<Item = (K, V)>) -> io::Result<()> {
        self.ready()?;
        if !self.pending.is_empty() || !self.tree.is_empty() {
            return Err(invalid("bulk load requires an empty redo store"));
        }
        self.stopped = true;
        self.tree.load_sorted(0, rows)?;
        self.stopped = false;
        Ok(())
    }

    fn ready(&self) -> io::Result<()> {
        if self.stopped {
            return Err(io::Error::other("reopen redo store after uncertain I/O"));
        }
        Ok(())
    }

    /// One local sync per put. Never retry automatically after uncertain I/O.
    pub fn put(&mut self, key: K, value: V) -> io::Result<()> {
        self.ready()?;
        let mut frame = vec![0; HEADER];
        F::encode(&mut frame, &(&key, &value))?;
        let n = frame.len() - HEADER;
        if n > MAX_RECORD_BYTES {
            return Err(invalid("oversized redo frame"));
        }
        frame[..4].copy_from_slice(b"PCR1");
        frame[4..12].copy_from_slice(&self.tree.schema.to_le_bytes());
        frame[12..20].copy_from_slice(&self.log.stream_position()?.to_le_bytes());
        frame[20..24].copy_from_slice(&(n as u32).to_le_bytes());
        let header_crc = crc32(&frame[..24]);
        frame[24..28].copy_from_slice(&header_crc.to_le_bytes());
        frame.extend_from_slice(&crc32(&frame[HEADER..]).to_le_bytes());
        self.stopped = true;
        self.log
            .write_all(&frame)
            .and_then(|_| self.log.sync_data())
            .map_err(|e| io::Error::other(crate::SaveOutcomeUnknown::new(e)))?;
        self.pending.insert(key, value);
        self.stopped = false;
        Ok(())
    }

    /// The borrow freezes both the overlay and the base for this lookup group.
    pub fn lookup(
        &self,
        policy: CachePolicy,
    ) -> io::Result<impl FnMut(&K) -> io::Result<Option<V>> + '_> {
        self.ready()?;
        let mut view = self.tree.read_session(policy)?;
        Ok(move |k: &K| match self.pending.get(k) {
            Some(v) => Ok(Some(v.clone())),
            None => view.get(k),
        })
    }

    /// Publish the last put per key before retiring any redo bytes.
    pub fn checkpoint(&mut self) -> io::Result<()> {
        self.ready()?;
        if self.pending.is_empty() {
            return Ok(());
        }
        self.stopped = true;
        let mut batch = self.tree.begin_write();
        for (k, v) in &self.pending {
            batch.put(k.clone(), v.clone());
        }
        batch.commit()?;
        self.log.set_len(0)?;
        self.log.rewind()?;
        self.log.sync_all()?;
        self.pending.clear();
        self.stopped = false;
        Ok(())
    }
}
