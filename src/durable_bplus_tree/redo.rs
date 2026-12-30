//! Exclusive, ordered blind puts. Replaying a checkpoint twice is harmless.
use super::*;
use std::{collections::BTreeMap, sync::Arc};

/// Single-use typed redo body. No log offset, checksum or commit decision.
pub struct EncodedRedo<K, V, F> {
    rows: Vec<(K, V)>,
    bytes: Vec<u8>,
    format: std::marker::PhantomData<F>,
}

type RetainedBase<K, V, F> = Box<(CachePolicy, ReadSession<K, V, F>)>;

#[derive(Clone)]
enum SpareStorage {
    Zero(u64, Arc<Vec<u8>>),
    Reserve,
}

// Prefix arguments are in two-byte units, including for Escaped.
fn scaled_prefix(cap: u64, logical: u64, physical: u64) -> u64 {
    if logical == 0 {
        return cap;
    }
    let scaled = (u128::from(cap) * u128::from(physical)).div_ceil(2 * u128::from(logical));
    scaled.min(u128::from(cap)) as u64
}

fn spare_demand(cap: u64, frame: u64, after: u64) -> u64 {
    // Validated nonempty frame, including its header and checksum.
    let slots = cap / frame;
    after
        .saturating_sub(slots.saturating_sub(1))
        .saturating_mul(frame)
        .min(cap)
}

const HEADER: usize = 28; // magic, schema, byte offset, length, header CRC

/// Physical layout of a pipeline's log files. Choose once per directory.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum RedoLayout {
    /// PCR1 single puts and PCR2 atomic groups ending at EOF.
    #[default]
    Append,
    /// Experimental sparse segments. Two nonzero bytes per logical byte;
    /// zeros denote unused space. Recovery scans the entire physical file
    /// and buffers its used logical prefix. Requires intact acknowledged
    /// bytes and prefix writes. Gaps and checksum failures stop recovery.
    Fixed,
    /// Fixed-capacity file using FF 01 for zero and FF 02 for FF.
    /// Logical offsets, barriers and the twofold worst-case reservation
    /// are unchanged. Requires intact acknowledged bytes and prefix writes.
    Escaped,
}

impl RedoLayout {
    fn physical(self, n: u64) -> io::Result<u64> {
        match self {
            Self::Append => Ok(n),
            Self::Fixed | Self::Escaped if n <= i64::MAX as u64 / 2 => Ok(2 * n),
            Self::Fixed | Self::Escaped => Err(invalid("fixed segment too large")),
        }
    }

    fn size_empty(self, file: &File, bytes: u64) -> io::Result<()> {
        if self != Self::Append {
            file.set_len(self.physical(bytes)?)?;
        }
        Ok(())
    }

    fn suffix(self) -> &'static str {
        match self {
            Self::Append => "",
            Self::Fixed => ".fixed",
            Self::Escaped => ".escaped",
        }
    }

    fn path(self, dir: &Path, epoch: u64) -> PathBuf {
        let suffix = self.suffix();
        dir.join(format!("segment-{epoch:020}{suffix}"))
    }
}

fn take_batch_u32(bytes: &mut &[u8]) -> io::Result<usize> {
    let (n, rest) = bytes
        .split_at_checked(4)
        .ok_or_else(|| invalid("truncated atomic redo field"))?;
    *bytes = rest;
    Ok(read_u32(n) as usize)
}

fn fixed_encode(bytes: &[u8]) -> Vec<u8> {
    bytes
        .iter()
        .flat_map(|b| [(b >> 4) + 1, (b & 15) + 1])
        .collect()
}

fn escaped_encode(input: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(input.len().saturating_mul(2));
    for &b in input {
        match b {
            0 => out.extend_from_slice(&[255, 1]),
            255 => out.extend_from_slice(&[255, 2]),
            _ => out.push(b),
        }
    }
    out
}

// A crash may leave just a high nibble or escape marker. Never bridge a zero gap.
fn fixed_prefix(input: impl Read) -> io::Result<(Vec<u8>, u64)> {
    scan_prefix::<false>(input)
}

fn scan_prefix<const ESCAPE: bool>(input: impl Read) -> io::Result<(Vec<u8>, u64)> {
    let mut escaped = false;
    let mut bytes = Vec::new();
    let mut high = None;
    let mut used = 0;
    let mut padding = false;
    use std::io::BufRead;
    let mut reader = io::BufReader::new(input);
    loop {
        let block = match reader.fill_buf() {
            Ok([]) => break,
            Ok(block) => block,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        };
        let len = block.len();
        let end = if padding {
            0
        } else {
            block.iter().position(|&b| b == 0).unwrap_or(len)
        };
        // Reduce entire padding blocks without skipping any later reads.
        if block[end..].iter().fold(0u8, |acc, &b| acc | b) != 0 {
            return Err(invalid("invalid fixed redo prefix"));
        }
        padding |= end < len;
        for &digit in &block[..end] {
            if ESCAPE {
                if escaped {
                    bytes.push(match digit {
                        1 => 0,
                        2 => 255,
                        _ => return Err(invalid("invalid redo escape")),
                    });
                    escaped = false;
                } else if digit == 255 {
                    escaped = true;
                } else {
                    bytes.push(digit);
                }
                continue;
            }
            if digit > 16 {
                return Err(invalid("invalid fixed redo prefix"));
            }
            if let Some(hi) = high.take() {
                bytes.push(hi | (digit - 1));
            } else {
                high = Some((digit - 1) << 4);
            }
        }
        used += end as u64;
        reader.consume(len);
    }
    Ok((bytes, used))
}

/// Hard bounds on distinct pending keys and encoded redo file length.
/// These are not process memory limits. Decoder allocations and scratch
/// space for encoding a candidate record are additional.
#[derive(Debug, Clone, Copy)]
pub struct RedoLimits {
    pub keys: usize,
    pub bytes: u64,
}

/// Local acknowledgement barrier for a single-owner redo log.
/// Selected at open; the format and checkpoint protocol are unchanged.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum RedoSync {
    /// Write the entire frame, then explicitly call fdatasync.
    #[default]
    Data,
    /// Open the log with Linux O_SYNC. Every successful write includes
    /// a file-integrity barrier. Short writes may require several barriers.
    FileOnWrite,
}

/// Scheduling of the recovery barrier for a single append log.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum RedoRecovery {
    /// Validate and repair the tail before syncing.
    #[default]
    Serial,
    /// Sync a nonempty locked log while decoding it on the caller thread.
    /// A repaired tail always requires another sync before publication.
    Overlap,
}

fn join_recovery<T>(
    barrier: impl FnOnce() -> io::Result<()> + Send,
    replay: impl FnOnce() -> io::Result<T>,
) -> io::Result<T> {
    std::thread::scope(|scope| {
        let worker = std::thread::Builder::new().spawn_scoped(scope, barrier)?;
        let decoded = replay();
        let synced = worker
            .join()
            .unwrap_or_else(|_| Err(io::Error::other("redo sync worker panicked")));
        match (synced, decoded) {
            (Err(sync), Err(read)) => Err(io::Error::new(
                sync.kind(),
                format!("redo sync: {sync}; replay: {read}"),
            )),
            (Err(sync), _) => Err(sync),
            (Ok(()), result) => result,
        }
    })
}

impl RedoSync {
    fn open_log(self, path: PathBuf, create: bool, exclusive: bool) -> io::Result<File> {
        use std::os::unix::fs::OpenOptionsExt;
        let mut options = OpenOptions::new();
        if self == RedoSync::FileOnWrite {
            options.custom_flags(rustix::fs::OFlags::SYNC.bits() as i32);
        }
        let log = options
            .create(create)
            .create_new(exclusive)
            .read(true)
            .write(true)
            .truncate(false)
            .open(path)?;
        if self == RedoSync::FileOnWrite
            && !rustix::fs::fcntl_getfl(&log)?.contains(rustix::fs::OFlags::SYNC)
        {
            return Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "O_SYNC unavailable",
            ));
        }
        log.try_lock()?;
        Ok(log)
    }
}

/// Single-owner Linux redo overlay. Use an existing, dedicated durable
/// directory. Never access its private base tree directly or mix files
/// between stores. The schema identifies K, V and the deterministic codec.
/// Recovery assumes durable acknowledged bytes and a prefix of the last
/// append. Checksum failures stop recovery. Call checkpoint to bound memory
/// and replay time. Dropping a handle does not require a checkpoint.
pub struct RedoTree<K, V, F> {
    tree: DurableBPlusTree<K, V, F>,
    // Unmap before dropping the exclusive log guard.
    retained: Option<RetainedBase<K, V, F>>,
    log: File,
    layout: RedoLayout,
    sync: RedoSync,
    checkpoint_buffer: Option<std::num::NonZeroUsize>,
    pending: BTreeMap<K, V>,
    stopped: bool,
    limits: RedoLimits,
    end: u64,
}

impl<
    K: Clone + Ord + Serialize + DeserializeOwned,
    V: Clone + Serialize + DeserializeOwned,
    F: SnapshotFormat,
> RedoTree<K, V, F>
{
    /// Hold the log lock until drop. A second opener fails without waiting.
    pub fn open(dir: impl AsRef<Path>, schema: u64) -> io::Result<Self> {
        Self::open_bounded(
            dir,
            schema,
            RedoLimits {
                keys: usize::MAX,
                bytes: u64::MAX,
            },
        )
    }

    /// Checkpoint before a put would exceed either bound. If the existing
    /// log exceeds the requested bounds, reopen with larger limits and
    /// checkpoint first. No existing entries are discarded on rejection.
    pub fn open_bounded(
        dir: impl AsRef<Path>,
        schema: u64,
        limits: RedoLimits,
    ) -> io::Result<Self> {
        Self::open_with_sync(dir, schema, limits, RedoSync::Data)
    }

    /// Choose a local barrier. Requires a filesystem honoring Linux sync
    /// semantics. Neither mode implies replication or remote acknowledgement.
    pub fn open_with_sync(
        dir: impl AsRef<Path>,
        schema: u64,
        limits: RedoLimits,
        sync: RedoSync,
    ) -> io::Result<Self> {
        Self::open_with_recovery(dir, schema, limits, sync, RedoRecovery::Serial)
    }

    /// Choose recovery scheduling independently from the write barrier.
    /// Overlap uses one temporary worker and a duplicate log descriptor.
    pub fn open_with_recovery(
        dir: impl AsRef<Path>,
        schema: u64,
        limits: RedoLimits,
        sync: RedoSync,
        recovery: RedoRecovery,
    ) -> io::Result<Self> {
        let dir = dir.as_ref();
        Self::segment(
            dir,
            schema,
            limits,
            sync,
            (RedoLayout::Append, recovery),
            dir.join("puts.redo"),
            !dir.join("base").try_exists()?,
        )
    }

    fn segment(
        dir: &Path,
        schema: u64,
        limits: RedoLimits,
        sync: RedoSync,
        (layout, recovery): (RedoLayout, RedoRecovery),
        path: PathBuf,
        create: bool,
    ) -> io::Result<Self> {
        if limits.keys == 0 || limits.bytes < (HEADER + 4) as u64 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "invalid redo bounds",
            ));
        }
        let capacity = layout.physical(limits.bytes)?;
        let base = dir.join("base");
        let mut log = sync.open_log(path, create, false)?;
        let length = log.metadata()?.len();
        if length > capacity {
            return Err(invalid("existing redo exceeds byte limit"));
        }
        let overlap = recovery == RedoRecovery::Overlap && length != 0;
        let sync_log = overlap.then(|| log.try_clone()).transpose()?;
        let mut decoded = Vec::new();
        let mut buffered;
        let mut cursor;
        let (reader, end, used): (&mut dyn Read, u64, u64) = if layout != RedoLayout::Append {
            let (bytes, used) = if layout == RedoLayout::Escaped {
                scan_prefix::<true>(&mut log)?
            } else {
                fixed_prefix(&mut log)?
            };
            if bytes.len() as u64 > limits.bytes {
                return Err(invalid("decoded redo exceeds logical limit"));
            }
            let end = bytes.len() as u64;
            decoded = bytes;
            cursor = decoded.as_slice();
            (&mut cursor, end, used)
        } else {
            // Coalesce adjacent small frames. The verified position, not
            // the read-ahead cursor, determines the final truncation/seek.
            buffered = std::io::BufReader::new(&mut log);
            (&mut buffered, length, length)
        };
        if !base.try_exists()? && used != 0 {
            return Err(invalid("missing redo base"));
        }
        let tree = DurableBPlusTree::open(base, schema)?;
        let mut replay = || Self::replay_frames(reader, end, schema, limits);
        let (pending, pos) = match sync_log {
            Some(file) => join_recovery(|| file.sync_all(), replay)?,
            None => replay()?,
        };
        // Discard an incomplete final frame or dangling marker at the
        // encoded boundary of the last verified logical frame.
        let physical = if layout == RedoLayout::Escaped {
            pos + decoded[..pos as usize]
                .iter()
                .filter(|&&b| b == 0 || b == 255)
                .count() as u64
        } else {
            layout.physical(pos)?
        };
        if physical != used {
            log.set_len(physical)?;
            if layout != RedoLayout::Append {
                log.sync_all()?;
            }
        }
        layout.size_empty(&log, limits.bytes)?;
        log.seek(SeekFrom::Start(physical))?;
        if !overlap || physical != used {
            log.sync_all()?;
        }
        sync_directory(dir)?;
        Ok(Self {
            tree,
            log,
            layout,
            pending,
            checkpoint_buffer: None,
            retained: None,
            sync,
            stopped: false,
            limits,
            end: pos,
        })
    }

    fn replay_frames(
        reader: &mut dyn Read,
        end: u64,
        schema: u64,
        limits: RedoLimits,
    ) -> io::Result<(BTreeMap<K, V>, u64)> {
        let mut pending = BTreeMap::new();
        let mut frame = Vec::new();
        let mut pos = 0;
        while end - pos >= HEADER as u64 {
            let mut h = [0; HEADER];
            reader.read_exact(&mut h)?;
            let atomic = &h[..4] == b"PCR2";
            if (!atomic && &h[..4] != b"PCR1")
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
            // Read the payload and its CRC together. Keep the allocation
            // across frames, but never expose stale bytes to the decoder.
            frame.resize(n + 4, 0);
            reader.read_exact(&mut frame)?;
            let (payload, checksum) = frame.split_at(n);
            if crc32(payload) != read_u32(checksum) {
                return Err(invalid("invalid redo checksum"));
            }
            // pending remains private to open until every frame validates.
            let mut apply = |bytes: &[u8]| -> io::Result<()> {
                let (k, v) = F::decode_slice::<(K, V)>(bytes)?;
                if pending.len() == limits.keys && !pending.contains_key(&k) {
                    return Err(invalid("existing redo exceeds key limit"));
                }
                pending.insert(k, v);
                Ok(())
            };
            if atomic {
                let mut body = payload;
                let count = take_batch_u32(&mut body)?;
                if count == 0 || count > body.len() / 4 {
                    return Err(invalid("invalid atomic redo count"));
                }
                for _ in 0..count {
                    let len = take_batch_u32(&mut body)?;
                    let (row, rest) = body
                        .split_at_checked(len)
                        .ok_or_else(|| invalid("invalid atomic redo row"))?;
                    apply(row)?;
                    body = rest;
                }
                if !body.is_empty() {
                    return Err(invalid("trailing atomic redo bytes"));
                }
            } else {
                apply(payload)?;
            }
            pos += size;
        }
        Ok((pending, pos))
    }

    /// Distinct keys and encoded bytes since the last checkpoint.
    pub fn pending_usage(&self) -> io::Result<(usize, u64)> {
        self.ready()?;
        Ok((self.pending.len(), self.end))
    }

    /// Seed an empty store before any put.
    pub fn load_sorted(&mut self, rows: impl IntoIterator<Item = (K, V)>) -> io::Result<()> {
        self.ready()?;
        if !self.pending.is_empty() || !self.tree.is_empty() {
            return Err(invalid("bulk load requires an empty redo store"));
        }
        self.stopped = true;
        self.retained = None;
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

    /// A local barrier before success. Never retry automatically after uncertain I/O.
    pub fn put(&mut self, key: K, value: V) -> io::Result<()> {
        self.ready()?;
        let frame = self.encode(&key, &value)?;
        if self.full(&key, &frame) {
            self.checkpoint()?;
        }
        self.append(key, value, frame)
    }

    fn encode(&self, key: &K, value: &V) -> io::Result<Vec<u8>> {
        let mut frame = vec![0; HEADER];
        F::encode(&mut frame, &(key, value))?;
        let n = frame.len() - HEADER;
        if n > MAX_RECORD_BYTES {
            return Err(invalid("oversized redo frame"));
        }
        let size = (frame.len() + 4) as u64;
        if size > self.limits.bytes {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "single put exceeds redo byte limit",
            ));
        }
        Ok(frame)
    }

    fn full(&self, key: &K, frame: &[u8]) -> bool {
        (frame.len() + 4) as u64 > self.limits.bytes - self.end
            || (self.pending.len() == self.limits.keys && !self.pending.contains_key(key))
    }

    /// Share a local barrier across ordered, independent blind puts.
    /// This is NOT an atomic transaction. After an interrupted call recovery
    /// can expose any complete prefix. An uncertain write stops the handle;
    /// reopen before resolving the group. Duplicate keys retain input order.
    /// Reject a group larger than one fresh segment before any checkpoint.
    pub fn put_group(&mut self, rows: Vec<(K, V)>) -> io::Result<()> {
        self.ready()?;
        if rows.is_empty() {
            return Ok(());
        }
        let (rotate, buffer) = self.prepare_group(&rows)?;
        if rotate {
            self.checkpoint()?;
        }
        self.append_group(rows, &buffer)
    }

    /// Atomically sync a group of blind puts as one PCR2 frame. The last
    /// occurrence of a key wins. An interrupted append exposes all or none
    /// under the same durable-prefix assumptions as a single put. Older
    /// readers reject PCR2. Checkpoint before downgrading.
    pub fn put_atomic(&mut self, rows: Vec<(K, V)>) -> io::Result<()> {
        self.ready()?;
        if rows.is_empty() {
            return Ok(());
        }
        let (rotate, bytes) = self.prepare_atomic(&rows)?;
        if rotate {
            self.checkpoint()?;
        }
        self.append_group(rows, &bytes)
    }

    /// Encode a nonempty PCR2 group without reading or locking a writer.
    /// The owner must keep serialized keys and values stable (including any
    /// shared interior state) until publication. This performs no I/O and
    /// grants no durability. Use bounded queues to limit speculative memory.
    pub fn encode_atomic(
        rows: Vec<(K, V)>,
        limits: RedoLimits,
    ) -> io::Result<EncodedRedo<K, V, F>> {
        if rows.is_empty() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "empty redo group",
            ));
        }
        let (bytes, _) = Self::atomic_body(&rows, limits)?;
        Ok(EncodedRedo {
            rows,
            bytes,
            format: std::marker::PhantomData,
        })
    }

    /// Recheck the live budget and pending keys, then seal at the current
    /// append position. Has the same synchronization contract as put_atomic.
    pub fn put_encoded(&mut self, group: EncodedRedo<K, V, F>) -> io::Result<()> {
        self.ready()?;
        let EncodedRedo { rows, bytes, .. } = group;
        let distinct: std::collections::BTreeSet<_> = rows.iter().map(|(k, _)| k).collect();
        if distinct.len() > self.limits.keys || bytes.len() as u64 + 4 > self.limits.bytes {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "atomic group exceeds redo limits",
            ));
        }
        let (rotate, bytes) = self.finish_atomic(bytes, distinct)?;
        if rotate {
            self.checkpoint()?;
        }
        self.append_group(rows, &bytes)
    }

    fn prepare_atomic(&self, rows: &[(K, V)]) -> io::Result<(bool, Vec<u8>)> {
        let (bytes, distinct) = Self::atomic_body(rows, self.limits)?;
        self.finish_atomic(bytes, distinct)
    }

    // PCR2 count and length-prefixed tuples have no dependency on log position.
    fn atomic_body(
        rows: &[(K, V)],
        limits: RedoLimits,
    ) -> io::Result<(Vec<u8>, std::collections::BTreeSet<&K>)> {
        let too_large = || {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                "atomic group exceeds redo limits",
            )
        };
        if rows.len() > (MAX_RECORD_BYTES - 4) / 4 {
            return Err(too_large());
        }
        let mut bytes = vec![0; HEADER];
        bytes.extend_from_slice(&(rows.len() as u32).to_le_bytes());
        let mut distinct = std::collections::BTreeSet::new();
        for (k, v) in rows {
            distinct.insert(k);
            if distinct.len() > limits.keys {
                return Err(too_large());
            }
            let at = bytes.len();
            bytes.extend_from_slice(&[0; 4]);
            F::encode(&mut bytes, &(k, v))?;
            if bytes.len() - HEADER > MAX_RECORD_BYTES || bytes.len() as u64 + 4 > limits.bytes {
                return Err(too_large());
            }
            let len = (bytes.len() - at - 4) as u32;
            bytes[at..at + 4].copy_from_slice(&len.to_le_bytes());
        }
        Ok((bytes, distinct))
    }

    fn finish_atomic(
        &self,
        mut bytes: Vec<u8>,
        distinct: std::collections::BTreeSet<&K>,
    ) -> io::Result<(bool, Vec<u8>)> {
        let new_keys = distinct
            .into_iter()
            .filter(|k| !self.pending.contains_key(*k))
            .count();
        let rotate = new_keys > self.limits.keys - self.pending.len()
            || bytes.len() as u64 + 4 > self.limits.bytes - self.end;
        bytes.extend_from_slice(&[0; 4]);
        self.seal_version(&mut bytes, if rotate { 0 } else { self.end }, b"PCR2");
        Ok((rotate, bytes))
    }

    // Encode relative to the future log before starting any I/O. Both
    // rotation mechanisms start the successor at byte zero.
    fn prepare_group(&self, rows: &[(K, V)]) -> io::Result<(bool, Vec<u8>)> {
        let too_large = || io::Error::new(io::ErrorKind::InvalidInput, "group exceeds redo limits");
        let mut ends = Vec::new();
        let mut buffer = Vec::new();
        let mut distinct = std::collections::BTreeSet::new();
        for (k, v) in rows {
            distinct.insert(k);
            if distinct.len() > self.limits.keys {
                return Err(too_large());
            }
            let begin = buffer.len();
            let payload = begin.checked_add(HEADER).ok_or_else(too_large)?;
            buffer.resize(payload, 0);
            F::encode(&mut buffer, &(k, v))?;
            if buffer.len() - payload > MAX_RECORD_BYTES {
                return Err(invalid("oversized redo frame"));
            }
            let end = buffer.len().checked_add(4).ok_or_else(too_large)?;
            if (end - begin) as u64 > self.limits.bytes {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "single put exceeds redo byte limit",
                ));
            }
            if end as u64 > self.limits.bytes {
                return Err(too_large());
            }
            buffer.resize(end, 0);
            ends.push(end);
        }
        let new_keys = distinct
            .into_iter()
            .filter(|k| !self.pending.contains_key(*k))
            .count();
        let rotate = new_keys > self.limits.keys - self.pending.len()
            || buffer.len() as u64 > self.limits.bytes - self.end;
        let start = if rotate { 0 } else { self.end };
        let mut begin = 0;
        for end in ends {
            self.seal_reserved(&mut buffer[begin..end], start + begin as u64);
            begin = end;
        }
        Ok((rotate, buffer))
    }

    #[cfg(all(test, feature = "postcard"))]
    fn prepare_group_reference(&self, rows: &[(K, V)]) -> io::Result<(bool, Vec<u8>)> {
        let too_large = || io::Error::new(io::ErrorKind::InvalidInput, "group exceeds redo limits");
        let mut frames = Vec::new();
        let mut distinct = std::collections::BTreeSet::new();
        let mut bytes = 0usize;
        for (k, v) in rows {
            distinct.insert(k);
            if distinct.len() > self.limits.keys {
                return Err(too_large());
            }
            let frame = self.encode(k, v)?;
            bytes = bytes.checked_add(frame.len() + 4).ok_or_else(too_large)?;
            if bytes as u64 > self.limits.bytes {
                return Err(too_large());
            }
            frames.push(frame);
        }
        let new_keys = distinct
            .into_iter()
            .filter(|k| !self.pending.contains_key(*k))
            .count();
        let mut buffer = Vec::new();
        buffer.try_reserve_exact(bytes).map_err(io::Error::other)?;
        let rotate = new_keys > self.limits.keys - self.pending.len()
            || bytes as u64 > self.limits.bytes - self.end;
        let start = if rotate { 0 } else { self.end };
        for mut frame in frames {
            self.seal(&mut frame, start + buffer.len() as u64);
            buffer.extend_from_slice(&frame);
        }
        Ok((rotate, buffer))
    }

    fn append_group(&mut self, rows: Vec<(K, V)>, buffer: &[u8]) -> io::Result<()> {
        self.commit_bytes(buffer)?;
        for (k, v) in rows {
            self.pending.insert(k, v);
        }
        self.stopped = false;
        Ok(())
    }

    fn append(&mut self, key: K, value: V, mut frame: Vec<u8>) -> io::Result<()> {
        self.seal(&mut frame, self.end);
        self.commit_bytes(&frame)?;
        self.pending.insert(key, value);
        self.stopped = false;
        Ok(())
    }
    fn seal(&self, frame: &mut Vec<u8>, offset: u64) {
        frame.extend_from_slice(&[0; 4]);
        self.seal_reserved(frame, offset);
    }
    fn seal_reserved(&self, bytes: &mut [u8], offset: u64) {
        self.seal_version(bytes, offset, b"PCR1");
    }
    fn seal_version(&self, bytes: &mut [u8], offset: u64, magic: &[u8; 4]) {
        let (frame, trailer) = bytes.split_at_mut(bytes.len() - 4);
        let n = frame.len() - HEADER;
        frame[..4].copy_from_slice(magic);
        frame[4..12].copy_from_slice(&self.tree.schema.to_le_bytes());
        frame[12..20].copy_from_slice(&offset.to_le_bytes());
        frame[20..24].copy_from_slice(&(n as u32).to_le_bytes());
        let header_crc = crc32(&frame[..24]);
        frame[24..28].copy_from_slice(&header_crc.to_le_bytes());
        trailer.copy_from_slice(&crc32(&frame[HEADER..]).to_le_bytes());
    }
    #[cfg(all(test, feature = "postcard"))]
    pub(super) fn replace_log_for_test(&mut self, file: File) -> File {
        std::mem::replace(&mut self.log, file)
    }

    fn commit_bytes(&mut self, bytes: &[u8]) -> io::Result<()> {
        self.stopped = true;
        let encoded;
        let physical = match self.layout {
            RedoLayout::Append => bytes,
            RedoLayout::Escaped => {
                encoded = escaped_encode(bytes);
                &encoded
            }
            RedoLayout::Fixed => {
                encoded = fixed_encode(bytes);
                &encoded
            }
        };
        self.log
            .write_all(physical)
            .and_then(|_| match self.sync {
                RedoSync::Data => self.log.sync_data(),
                RedoSync::FileOnWrite => Ok(()),
            })
            .map_err(|e| io::Error::other(crate::SaveOutcomeUnknown::new(e)))?;
        self.end += bytes.len() as u64;
        Ok(())
    }

    /// Pin the committed base and copy the current last put for each pending
    /// key. Cost per live session is O(pending keys) plus cloned payloads and
    /// the selected base cache. Prefer open_bounded to cap overlay growth.
    /// The session can outlive writes, checkpoints and this writer. A stopped
    /// writer must be reopened before taking another snapshot.
    pub fn read_session(&self, policy: CachePolicy) -> io::Result<RedoReadSession<K, V, F>> {
        self.ready()?;
        Ok(RedoReadSession {
            base: self.tree.read_session(policy)?,
            pending: self.pending.clone(),
        })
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

    /// Like lookup, but retain the pinned base session across groups until
    /// base publication, a policy change, explicit release or drop. The
    /// first miss in the live overlay opens the session lazily. A hit never
    /// consults cached base rows. The mutable borrow excludes parallel users.
    pub fn lookup_reused(
        &mut self,
        policy: CachePolicy,
    ) -> io::Result<impl FnMut(&K) -> io::Result<Option<V>> + '_> {
        self.lookup_with(policy, |session, key| session.get(key))
    }

    fn lookup_with<'a>(
        &'a mut self,
        policy: CachePolicy,
        mut read: impl FnMut(&mut ReadSession<K, V, F>, &K) -> io::Result<Option<V>> + 'a,
    ) -> io::Result<impl FnMut(&K) -> io::Result<Option<V>> + 'a> {
        self.ready()?;
        if self
            .retained
            .as_ref()
            .is_some_and(|ctx| ctx.0 != policy || ctx.1.generation() != self.tree.generation())
        {
            self.retained = None;
        }
        Ok(move |key: &K| {
            if let Some(v) = self.pending.get(key) {
                return Ok(Some(v.clone()));
            }
            if self.retained.is_none() {
                self.retained = Some(Box::new((policy, self.tree.read_session(policy)?)));
            }
            read(&mut self.retained.as_mut().expect("opened base").1, key)
        })
    }

    /// Open a fresh positioned base session before a lookup group, even
    /// if every key will hit the overlay. This replaces any retained mapping
    /// or cached pages. Publication and policy changes still release the pin.
    pub fn prepare_lookup(&mut self, policy: CachePolicy) -> io::Result<()> {
        self.ready()?;
        let session = self.tree.read_session(policy)?;
        self.retained = Some(Box::new((policy, session)));
        Ok(())
    }

    /// Install a fresh, read-only mapping for lookup_reused with this policy.
    /// The mapping is scoped to the current base version. Base publication,
    /// release_lookup or a policy change discards it. Later sessions use
    /// positioned reads until explicitly mapped again. Returns owned values
    /// through lookup_reused. Mapping faults may terminate the process.
    ///
    /// # Safety
    /// Prevent external modification, truncation and hole punching of the
    /// base file until release_lookup or drop. Never bypass the log lock.
    ///
    /// ```compile_fail,E0499
    /// use persist_collections::{CachePolicy, Postcard, RedoTree};
    /// fn cannot_publish(db:&mut RedoTree<u64,u64,Postcard>) -> std::io::Result<()> {
    ///     let mut get = db.lookup_reused(CachePolicy::Disabled)?;
    ///     db.checkpoint()?;
    ///     let _ = get(&1)?;
    ///     Ok(())
    /// }
    /// ```
    #[cfg(feature = "mmap")]
    pub unsafe fn map_lookup(
        &mut self,
        policy: CachePolicy,
        pattern: AccessPattern,
    ) -> io::Result<()> {
        self.ready()?;
        let mut session = self.tree.read_session(policy)?;
        // SAFETY: caller excludes external writers. Our puts append only to
        // the separate log. Both base mutation paths release the pin first.
        unsafe {
            session.map_committed(pattern)?;
        }
        self.retained = Some(Box::new((policy, session)));
        Ok(())
    }

    /// Drop the retained pin and free the page pool without a checkpoint.
    pub fn release_lookup(&mut self) {
        self.retained = None;
    }

    /// Base probes only. Overlay hits never enter the page pool.
    pub fn retained_stats(&self) -> Option<CacheStats> {
        self.retained.as_ref().map(|ctx| ctx.1.stats())
    }

    /// Coalesce checkpoint page writes within this encoded-byte budget.
    /// This does not change the redo segment limits or acknowledgement policy.
    pub fn with_checkpoint_buffer(mut self, bytes: std::num::NonZeroUsize) -> Self {
        self.checkpoint_buffer = Some(bytes);
        self
    }

    // A sealed segment is unlinked after publication. Do not truncate and
    // sync it first: until unlink is durable it can safely replay in full.
    fn publish_pending(&mut self) -> io::Result<()> {
        self.ready()?;
        if self.pending.is_empty() {
            return Ok(());
        }
        self.stopped = true;
        self.retained = None;
        let mut batch = self.tree.begin_write();
        for (k, v) in std::mem::take(&mut self.pending) {
            batch.put(k, v);
        }
        match self.checkpoint_buffer {
            Some(bytes) => batch.commit_buffered(bytes)?,
            None => batch.commit()?,
        };
        Ok(())
    }

    /// Offer a soft checkpoint based on distinct pending keys and
    /// encoded bytes. False leaves the synced log for a later checkpoint.
    /// Hard segment limits still force a checkpoint before overflow.
    pub fn checkpoint_if(&mut self, due: impl FnOnce(usize, u64) -> bool) -> io::Result<bool> {
        let (keys, bytes) = self.pending_usage()?;
        if bytes == 0 || !due(keys, bytes) {
            return Ok(false);
        }
        self.checkpoint()?;
        Ok(true)
    }

    /// Publish the last put per key before retiring any redo bytes.
    pub fn checkpoint(&mut self) -> io::Result<()> {
        self.publish_pending()?;
        if self.end == 0 {
            return Ok(());
        }
        self.log.set_len(0)?;
        self.log.rewind()?;
        self.log.sync_all()?;
        if self.layout != RedoLayout::Append {
            self.layout.size_empty(&self.log, self.limits.bytes)?;
            self.log.sync_all()?;
        }
        self.end = 0;
        self.stopped = false;
        Ok(())
    }
}

/// An owned read-only snapshot of a RedoTree. The pending overlay takes
/// precedence over the pinned base, including at both range endpoints.
pub struct RedoReadSession<K, V, F> {
    base: ReadSession<K, V, F>,
    pending: BTreeMap<K, V>,
}

impl<
    K: Clone + Ord + Serialize + DeserializeOwned,
    V: Clone + Serialize + DeserializeOwned,
    F: SnapshotFormat,
> RedoReadSession<K, V, F>
{
    /// Read a key at capture time.
    pub fn get(&mut self, key: &K) -> io::Result<Option<V>> {
        match self.pending.get(key) {
            Some(v) => Ok(Some(v.clone())),
            None => self.base.get(key),
        }
    }

    /// Inclusive ascending range. Reversed bounds return an empty vector.
    pub fn range(&mut self, first: &K, last: &K) -> io::Result<Vec<(K, V)>> {
        if first > last {
            return Ok(Vec::new());
        }
        self.merge_range(first, last, false)
    }

    /// Inclusive range with decoded base-page admission. Pending values
    /// still override the pinned base, including after a writer checkpoint.
    pub fn range_cached(&mut self, first: &K, last: &K) -> io::Result<Vec<(K, V)>> {
        if first > last {
            return Ok(Vec::new());
        }
        self.merge_range(first, last, true)
    }

    fn merge_range(&mut self, first: &K, last: &K, cached: bool) -> io::Result<Vec<(K, V)>> {
        let rows = if cached {
            self.base.range_cached(first, last)?
        } else {
            self.base.range(first, last)?
        };
        Ok(super::session::merge_ordered(
            rows,
            self.pending.range(first..=last).map(|(k, v)| (k, Some(v))),
        ))
    }
}

// The opaque identity stays allocated while any cache refers to it.
// Epoch numbers or paths alone can alias across independent stores.
type Frozen<K, V, F> = (BTreeMap<K, V>, ReadSession<K, V, F>, Arc<()>);

type CachedLayer<K, V> = (Arc<()>, Arc<BTreeMap<K, V>>);

/// Optional one-entry cache for [PipelinedRedo::shared_read_session].
/// Drop it to release the cached sealed layer or base file pins. Existing views retain their
/// own references. Safe to reuse across rotations, reopen and other stores.
pub struct RedoLayerCache<K, V> {
    base: Option<super::session::BaseHandles>,
    entry: Option<CachedLayer<K, V>>,
}
impl<K, V> Default for RedoLayerCache<K, V> {
    fn default() -> Self {
        Self {
            base: None,
            entry: None,
        }
    }
}

/// A pinned base, an optional immutable sealed layer and private active puts.
/// Only this opt-in type requires Sync keys and values to cross threads.
pub struct SharedRedoReadSession<K, V, F> {
    base: ReadSession<K, V, F>,
    sealed: Option<Arc<BTreeMap<K, V>>>,
    active: BTreeMap<K, V>,
}
impl<
    K: Clone + Ord + Serialize + DeserializeOwned,
    V: Clone + Serialize + DeserializeOwned,
    F: SnapshotFormat,
> SharedRedoReadSession<K, V, F>
{
    /// The newest layer containing the key wins.
    pub fn get(&mut self, key: &K) -> io::Result<Option<V>> {
        match self
            .active
            .get(key)
            .or_else(|| self.sealed.as_ref()?.get(key))
        {
            Some(v) => Ok(Some(v.clone())),
            None => self.base.get(key),
        }
    }
    /// Merge only the requested inclusive interval in key order.
    pub fn range(&mut self, first: &K, last: &K) -> io::Result<Vec<(K, V)>> {
        if first > last {
            return Ok(Vec::new());
        }
        let mut rows = self.base.range(first, last)?;
        for layer in self
            .sealed
            .as_deref()
            .into_iter()
            .chain(std::iter::once(&self.active))
        {
            rows = super::session::merge_ordered(
                rows,
                layer.range(first..=last).map(|(k, v)| (k, Some(v))),
            );
        }
        Ok(rows)
    }
}

/// Experimental Linux single-owner redo with two bounded segments. Use a
/// separate, existing, durable directory exclusively with this API. Limits
/// apply per segment; one sealed map is additionally cloned for publication.
/// A second rotation waits for the first. Recovery assumes atomic directory
/// operations plus the same storage contract as RedoTree.
/// A worker error surfaces on the next rotation or explicit checkpoint.
/// Drop joins without reporting errors. Call checkpoint to observe failures.
/// Acknowledged active records remain recoverable after worker failure.
pub struct PipelinedRedo<K, V, F> {
    owner: Arc<()>,
    active: RedoTree<K, V, F>,
    handoff: bool,
    inherit_pages: bool,
    #[cfg(feature = "mmap")]
    frozen_mapping: Option<AccessPattern>,
    #[cfg(feature = "mmap")]
    prefault: FrozenPrefault,
    frozen_policy: CachePolicy,
    frozen: Option<Frozen<K, V, F>>,
    worker: Option<std::thread::JoinHandle<io::Result<Option<File>>>>,
    prepare: bool,
    prime_fixed: bool,
    spare_storage: Option<SpareStorage>,
    scale_spare: bool,
    spare: Option<File>,
    epoch: u64,
    dir: PathBuf,
    _guard: File,
}

impl<K, V, F> Drop for PipelinedRedo<K, V, F> {
    fn drop(&mut self) {
        if let Some(job) = self.worker.take() {
            let _ = job.join();
        }
    }
}

impl<
    K: Clone + Ord + Serialize + DeserializeOwned + Send + 'static,
    V: Clone + Serialize + DeserializeOwned + Send + 'static,
    F: SnapshotFormat + Send + 'static,
> PipelinedRedo<K, V, F>
{
    /// On restart finish the older segment before accepting newer writes.
    pub fn open(dir: impl AsRef<Path>, schema: u64, limits: RedoLimits) -> io::Result<Self> {
        Self::open_with_sync(dir, schema, limits, RedoSync::Data)
    }

    /// Choose the local acknowledgment barrier for all segments, including
    /// recovered logs and prepared successors. The choice is per open.
    pub fn open_with_sync(
        dir: impl AsRef<Path>,
        schema: u64,
        limits: RedoLimits,
        sync: RedoSync,
    ) -> io::Result<Self> {
        Self::open_with_layout(dir, schema, limits, sync, RedoLayout::Append)
    }

    /// Select a persistent segment layout and a per-open local barrier.
    /// Fixed files require twice the configured logical byte limit. The
    /// filename distinguishes layouts even when a checkpoint empties a log.
    pub fn open_with_layout(
        dir: impl AsRef<Path>,
        schema: u64,
        limits: RedoLimits,
        sync: RedoSync,
        layout: RedoLayout,
    ) -> io::Result<Self> {
        let dir = dir.as_ref().canonicalize()?;
        let guard = File::open(&dir)?;
        guard.try_lock()?;
        let mut epochs = Vec::new();
        for entry in fs::read_dir(&dir)? {
            let entry = entry?;
            if let Some(s) = entry.file_name().to_string_lossy().strip_prefix("segment-") {
                let s = s
                    .strip_suffix(layout.suffix())
                    .ok_or_else(|| invalid("unexpected redo layout"))?;
                let epoch = s
                    .parse::<u64>()
                    .map_err(|_| invalid("invalid segment number"))?;
                if entry.path() != layout.path(&dir, epoch) {
                    return Err(invalid("invalid segment path"));
                }
                epochs.push(epoch);
            }
        }
        epochs.sort_unstable();
        if dir.join("puts.redo").try_exists()?
            || epochs.len() > 2
            || (epochs.is_empty() && dir.join("base").try_exists()?)
            || (epochs.len() == 2 && epochs[0].checked_add(1) != Some(epochs[1]))
        {
            return Err(invalid("invalid redo segment set"));
        }
        let epoch = epochs.last().copied().unwrap_or(0);
        let open = |e, create| {
            RedoTree::<K, V, F>::segment(
                &dir,
                schema,
                limits,
                sync,
                (layout, RedoRecovery::Serial),
                layout.path(&dir, e),
                create,
            )
        };
        if epochs.len() == 2 {
            let mut old = open(epochs[0], false)?;
            old.publish_pending()?;
            fs::remove_file(layout.path(&dir, epochs[0]))?;
            sync_directory(&dir)?;
        }
        let active = open(epoch, epochs.is_empty())?;
        Ok(Self {
            owner: Arc::new(()),
            active,
            handoff: false,
            inherit_pages: false,
            #[cfg(feature = "mmap")]
            frozen_mapping: None,
            #[cfg(feature = "mmap")]
            prefault: FrozenPrefault::Lazy,
            frozen_policy: CachePolicy::Disabled,
            frozen: None,
            worker: None,
            prepare: false,
            prime_fixed: false,
            spare_storage: None,
            scale_spare: false,
            spare: None,
            dir,
            epoch,
            _guard: guard,
        })
    }

    /// Cache decoded base pages in the owner’s pinned view from the next
    /// rotation until publication is joined. Disabled by default. Captured
    /// reader sessions keep their independent policies and page budgets.
    pub fn with_frozen_cache(mut self, policy: CachePolicy) -> Self {
        self.frozen_policy = policy;
        self
    }

    /// Allow rotation to move a retained base into the sealed segment's
    /// view when its generation and policy match. Disabled by default.
    /// A handoff carries the original page budget and probe counters.
    pub fn with_cache_handoff(mut self) -> Self {
        self.handoff = true;
        self
    }

    /// At consecutive rotations reuse decoded pages across append-only
    /// publication while both arena pins overlap. A fresh root and file
    /// handle are still acquired. Miss/hit counters restart; unreachable
    /// pages age out under the existing FIFO budget. Off by default.
    pub fn with_pinned_page_reuse(mut self) -> Self {
        self.inherit_pages = true;
        self
    }

    /// Map the owner's next and subsequent frozen base prefixes during
    /// rotation. Initial active reads and independent snapshots still use
    /// positioned reads. Mapping errors abort rotation before the new put.
    /// Storage faults on access can terminate the process (SIGBUS).
    ///
    /// # Safety
    /// Until this pipeline drops, exclude external changes to its files
    /// (including writes through aliases, replacement, truncation and hole
    /// punching). Use a coherent local filesystem. Never bypass arena pins.
    #[cfg(feature = "mmap")]
    pub unsafe fn with_frozen_mapping(mut self, pattern: AccessPattern) -> Self {
        self.frozen_mapping = Some(pattern);
        self
    }

    /// Best-effort prefault of a bounded prefix on future frozen mappings.
    /// No effect without with_frozen_mapping. Worker runs before publication
    /// and can delay the next join. Inline charges rotation directly.
    #[cfg(feature = "mmap")]
    pub fn with_frozen_prefault(mut self, policy: FrozenPrefault) -> Self {
        self.prefault = policy;
        self
    }

    /// Current frozen view only. Counters follow the session and omit
    /// overlay hits and independent readers. None after publication is joined.
    pub fn frozen_stats(&self) -> Option<CacheStats> {
        self.frozen.as_ref().map(|(_, view, _)| view.stats())
    }

    /// After retiring the previous segment, prepare a durable empty
    /// successor in the same worker. The first rotation is still inline.
    /// This can leave an empty newest epoch on disk after drop.
    pub fn with_preparation(mut self) -> Self {
        self.prepare = true;
        self
    }

    /// Prepare the current empty segment from a bounded forecast without
    /// changing the hint or the acknowledged write protocol.
    pub fn prime_predicted(
        &mut self,
        forecast: &impl crate::adaptive::BytePredictor,
        scratch: &mut [u8],
    ) -> io::Result<u64> {
        let bytes = forecast.predict().min(self.active.limits.bytes);
        self.prime_fixed_prefix(bytes, scratch)?;
        Ok(bytes)
    }

    /// Observe the current active segment only after successful checkpoint.
    /// A previously rotated segment belongs to a different interval.
    /// A failed checkpoint leaves the predictor untouched. Priming the next
    /// segment is a separate call so its failure cannot mask this success.
    pub fn checkpoint_observed(
        &mut self,
        forecast: &mut impl crate::adaptive::BytePredictor,
    ) -> io::Result<u64> {
        let bytes = self.active.pending_usage()?.1;
        self.checkpoint()?;
        forecast.observe(bytes);
        Ok(bytes)
    }

    /// Write and sync zeros across the current empty Fixed segment once.
    /// This may reduce allocation work on subsequent synchronous puts. It
    /// costs twice the logical segment size in writes and does not reserve
    /// blocks on all filesystems. Checkpoint or rotation can discard the
    /// benefit. Call again on a new empty segment to opt in for another run.
    /// The caller supplies the write buffer, which is cleared. Reopen on I/O error.
    pub fn prime_empty_fixed(&mut self, scratch: &mut [u8]) -> io::Result<()> {
        self.prime_fixed_prefix(self.active.limits.bytes, scratch)
    }

    /// Prime only the predicted prefix of an idle, empty Fixed segment.
    /// The estimate counts logical redo bytes (including frame overhead).
    /// Fixed encoding writes twice this many physical bytes. A short estimate
    /// does not limit future puts. Zero skips I/O, estimates above the segment
    /// limit are rejected. As for [Self::prime_empty_fixed], use nonempty
    /// scratch and reopen after I/O failure.
    pub fn prime_fixed_prefix(&mut self, logical_bytes: u64, scratch: &mut [u8]) -> io::Result<()> {
        let active = &mut self.active;
        active.ready()?;
        if active.layout == RedoLayout::Append || scratch.is_empty() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected fixed layout and nonempty scratch",
            ));
        }
        if self.worker.is_some() || active.end != 0 || !active.pending.is_empty() {
            return Err(io::Error::new(
                io::ErrorKind::WouldBlock,
                "expected idle empty segment",
            ));
        }
        if logical_bytes > active.limits.bytes {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "prefix exceeds redo limit",
            ));
        }
        if logical_bytes == 0 {
            return Ok(());
        }
        let target = active.layout.physical(logical_bytes)?;
        let capacity = active.layout.physical(active.limits.bytes)?;
        active.stopped = true;
        if active.log.metadata()?.len() != capacity {
            return Err(invalid("unexpected fixed segment length"));
        }
        Self::zero_prefix(&active.log, target, scratch)?;
        active.log.sync_all()?;
        active.stopped = false;
        Ok(())
    }

    // Caller establishes an empty fixed segment and a non-empty buffer.
    fn zero_prefix(file: &File, target: u64, scratch: &mut [u8]) -> io::Result<()> {
        scratch.fill(0);
        Self::write_zeros(file, target, scratch)
    }

    fn write_zeros(file: &File, target: u64, scratch: &[u8]) -> io::Result<()> {
        use std::os::unix::fs::FileExt;
        let mut offset = 0;
        while offset < target {
            let count = (target - offset).min(scratch.len() as u64);
            file.write_all_at(&scratch[..count as usize], offset)?;
            offset += count;
        }
        Ok(())
    }

    /// Request a single positioned zero write before syncing each future
    /// freshly prepared fixed-size successor. This may move some allocation
    /// work off the writer path. Append logs and existing spares are unchanged.
    /// Combine with start_preparation or with_preparation.
    pub fn with_fixed_priming(mut self) -> Self {
        self.prime_fixed = true;
        self
    }

    /// Configure every automatic rotation to prepare a fresh Fixed
    /// successor after durable retirement. Reuses one zeroed buffer.
    /// Call start_preparation separately to cover the first rotation.
    /// Explicit one-shot prefixes take precedence. Existing workers,
    /// spares, put barriers and the two-segment bound are unchanged.
    pub fn repeat_fixed_preparation(
        &mut self,
        logical_bytes: u64,
        mut scratch: Vec<u8>,
    ) -> io::Result<()> {
        self.validate_fixed_preparation(logical_bytes, &scratch)?;
        if logical_bytes == 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "empty repeated prefix",
            ));
        }
        self.active.layout.physical(logical_bytes)?;
        scratch.fill(0);
        self.scale_spare = false;
        self.spare_storage = Some(SpareStorage::Zero(logical_bytes, Arc::new(scratch)));
        self.prepare = true;
        Ok(())
    }

    /// For Escaped, project the latest automatically sealed segment's
    /// physical/logical ratio onto a full segment. Applies to the spare
    /// after the next active log. The initial hint uses two-byte units.
    /// No persisted estimate. Failed sampling retains the initial hint.
    /// Explicit preparations override the forecast for that spare only.
    pub fn predict_escaped_spares(&mut self, initial: u64, scratch: Vec<u8>) -> io::Result<()> {
        if self.active.layout != RedoLayout::Escaped {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected escaped redo",
            ));
        }
        self.repeat_fixed_preparation(initial, scratch)?;
        self.scale_spare = true;
        Ok(())
    }

    /// Reserve space for each new Fixed spare via Linux fallocate
    /// (KEEP_SIZE). Replaces repeated zero writes. Explicit one-shot
    /// prefixes take precedence. Start the first spare separately with
    /// start_preparation. Unsupported filesystems and space errors surface
    /// on worker join and require reopening. No silent fallback.
    pub fn reserve_fixed_spares(&mut self) -> io::Result<()> {
        self.active.ready()?;
        if self.active.layout == RedoLayout::Append || self.active.limits.bytes == 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected nonempty fixed log",
            ));
        }
        self.active.layout.physical(self.active.limits.bytes)?;
        self.scale_spare = false;
        self.spare_storage = Some(SpareStorage::Reserve);
        self.prepare = true;
        Ok(())
    }

    /// Start preparing the first empty successor now. Call after seeding,
    /// before the first rotation. Further rotations use the same worker
    /// policy as [Self::with_preparation]. Preparation failures surface on
    /// join (rotation, checkpoint or [Self::wait_for_preparation]).
    /// An unused successor replays as an empty log after the active one.
    pub fn start_preparation(&mut self) -> io::Result<()> {
        self.start_worker(None)
    }

    /// As [Self::start_preparation], but zero a prefix of this one fresh
    /// Fixed successor before syncing its file and directory. The current
    /// segment remains writable. The worker takes ownership of scratch.
    /// Join errors stop the writer until reopen. Subsequent automatically
    /// prepared segments use the existing preparation policy.
    pub fn start_fixed_preparation(
        &mut self,
        logical_bytes: u64,
        scratch: Vec<u8>,
    ) -> io::Result<()> {
        self.validate_fixed_preparation(logical_bytes, &scratch)?;
        self.start_worker(Some((logical_bytes, scratch)))
    }

    fn validate_fixed_preparation(&self, logical_bytes: u64, scratch: &[u8]) -> io::Result<()> {
        self.active.ready()?;
        if self.active.layout == RedoLayout::Append
            || logical_bytes > self.active.limits.bytes
            || scratch.is_empty()
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "invalid fixed successor prefix or buffer",
            ));
        }
        Ok(())
    }

    fn start_worker(&mut self, prefix: Option<(u64, Vec<u8>)>) -> io::Result<()> {
        self.active.ready()?;
        if self.worker.is_some() || self.spare.is_some() {
            return Err(io::Error::new(
                io::ErrorKind::WouldBlock,
                "segment worker or spare already present",
            ));
        }
        let epoch = self
            .epoch
            .checked_add(1)
            .ok_or_else(|| invalid("redo epoch exhausted"))?;
        let dir = self.dir.clone();
        let layout = self.active.layout;
        let sync = self.active.sync;
        let capacity = self.active.limits.bytes;
        let prefix = prefix
            .map(|(logical, mut buf)| {
                buf.fill(0);
                SpareStorage::Zero(logical, Arc::new(buf))
            })
            .or_else(|| self.spare_storage.clone());
        let prime = self.prime_fixed;
        self.worker = Some(std::thread::Builder::new().spawn(move || {
            Self::prepare_file(&dir, epoch, layout, sync, capacity, prime, prefix).map(Some)
        })?);
        self.prepare = true;
        Ok(())
    }

    /// Join any pending publication and preparation without checkpointing
    /// the active segment. Use to account for startup work separately.
    pub fn wait_for_preparation(&mut self) -> io::Result<()> {
        self.active.ready()?;
        self.finish().map(drop)
    }

    fn prepare_file(
        dir: &Path,
        epoch: u64,
        layout: RedoLayout,
        sync: RedoSync,
        capacity: u64,
        prime: bool,
        prefix: Option<SpareStorage>,
    ) -> io::Result<File> {
        let file = sync.open_log(layout.path(dir, epoch), true, true)?;
        layout.size_empty(&file, capacity)?;
        match prefix {
            Some(SpareStorage::Zero(logical, scratch)) => {
                Self::write_zeros(&file, layout.physical(logical)?, &scratch)?
            }
            Some(SpareStorage::Reserve) => {
                // Only a newly created, zero-extended file is eligible.
                rustix::fs::fallocate(
                    &file,
                    rustix::fs::FallocateFlags::KEEP_SIZE,
                    0,
                    layout.physical(capacity)?,
                )?;
            }
            None if prime && layout != RedoLayout::Append && capacity != 0 => {
                // Exclusive creation and zero extension guarantee byte zero is
                // already zero. Do not advance the first frame's write cursor.
                use std::os::unix::fs::FileExt;
                file.write_all_at(&[0], 0)?;
            }
            None => {}
        }
        file.sync_all()?;
        sync_directory(dir)?;
        Ok(file)
    }

    /// Seed a fresh store.
    pub fn load_sorted(&mut self, rows: impl IntoIterator<Item = (K, V)>) -> io::Result<()> {
        if self.worker.is_some() {
            return Err(invalid("checkpoint in flight"));
        }
        self.active.load_sorted(rows)
    }

    fn finish(&mut self) -> io::Result<Option<ReadSession<K, V, F>>> {
        let mut previous = None;
        if let Some(job) = self.worker.take() {
            self.active.stopped = true;
            self.spare = job
                .join()
                .map_err(|_| io::Error::other("checkpoint panicked"))??;
            if self.frozen.is_some() {
                self.active.tree.refresh()?;
                previous = self.frozen.take().map(|(_, pin, _)| pin);
            }
            self.active.stopped = false;
        }
        Ok(previous)
    }

    /// Seal the active segment and publish it on the worker while new
    /// puts use the successor. Joins earlier work first. False means the
    /// active log was empty. Success reports scheduling, not publication.
    /// Call wait_for_preparation to join, or checkpoint to also drain new puts.
    /// Reopen after worker failure. No further spare is requested by this call.
    pub fn start_checkpoint(&mut self) -> io::Result<bool> {
        self.start_publication(None)
    }

    /// Like start_checkpoint, but after durable retirement also prepare a
    /// fresh Fixed spare for the following rotation. The prefix is in
    /// logical bytes. Seed the first spare with start_fixed_preparation.
    pub fn start_checkpoint_preparing_fixed(
        &mut self,
        logical_bytes: u64,
        scratch: Vec<u8>,
    ) -> io::Result<bool> {
        self.validate_fixed_preparation(logical_bytes, &scratch)?;
        self.start_publication(Some((logical_bytes, scratch)))
    }

    fn start_publication(&mut self, prefix: Option<(u64, Vec<u8>)>) -> io::Result<bool> {
        self.active.ready()?;
        if self.active.end == 0 {
            self.finish()?;
            return Ok(false);
        }
        self.rotate_with(prefix.is_some(), prefix, u64::MAX)?;
        Ok(true)
    }

    fn rotate(&mut self) -> io::Result<()> {
        self.rotate_with(self.prepare, None, u64::MAX)
    }

    fn rotate_with(
        &mut self,
        prepare: bool,
        prefix: Option<(u64, Vec<u8>)>,
        spare_demand: u64,
    ) -> io::Result<()> {
        let previous = self.finish()?;
        let next = self
            .epoch
            .checked_add(1)
            .ok_or_else(|| invalid("redo epoch exhausted"))?;
        // This exclusive pipeline never installs a mapping on its private
        // active tree. Move only a session from that same owner's generation.
        let mut view = match self.active.retained.take() {
            Some(pin)
                if self.handoff
                    && pin.0 == self.frozen_policy
                    && pin.1.generation() == self.active.tree.generation() =>
            {
                pin.1
            }
            _ => self.active.tree.read_session(self.frozen_policy)?,
        };
        if let Some(old) = previous
            && self.inherit_pages
        {
            view.inherit_pinned_pages(old);
        }
        #[cfg(feature = "mmap")]
        if let Some(pattern) = self.frozen_mapping {
            // SAFETY: builder contract excludes outside changes. This view
            // owns the shared arena pin through unmap. Only this pipeline
            // publishes, appending beyond the committed page prefix; anchor
            // and redo writes target separate files. No mapping is copied.
            unsafe {
                view.map_committed(pattern)?;
            }
        }
        #[cfg(feature = "mmap")]
        let prefault = view.prefault_job(self.prefault);
        self.active.stopped = true;
        let sync = self.active.sync;
        let layout = self.active.layout;
        let capacity = self.active.limits.bytes;
        let prefix = prefix
            .map(|(logical, mut buf)| {
                buf.fill(0);
                SpareStorage::Zero(logical, Arc::new(buf))
            })
            .or_else(|| {
                let mut config = self.spare_storage.clone();
                if prepare
                    && self.scale_spare
                    && self.active.end != 0
                    && let Some(SpareStorage::Zero(units, _)) = &mut config
                    && let Ok(physical) = self.active.log.stream_position()
                {
                    *units = scaled_prefix(capacity.min(spare_demand), self.active.end, physical);
                }
                if let Some(SpareStorage::Zero(units, _)) = &mut config {
                    *units = (*units).min(spare_demand);
                }
                config
            });
        let prime = self.prime_fixed;
        let newer = if let Some(log) = self.spare.take() {
            // The current tree can have advanced via an explicit checkpoint
            // since the worker prepared the file. Capture its current root.
            RedoTree {
                tree: DurableBPlusTree::open(self.dir.join("base"), self.active.tree.schema)?,
                log,
                sync,
                layout,
                checkpoint_buffer: None,
                retained: None,
                pending: BTreeMap::new(),
                stopped: false,
                limits: self.active.limits,
                end: 0,
            }
        } else {
            RedoTree::segment(
                &self.dir,
                self.active.tree.schema,
                self.active.limits,
                sync,
                (layout, RedoRecovery::Serial),
                layout.path(&self.dir, next),
                true,
            )?
        };
        let dir = self.dir.clone();
        let sealed = layout.path(&dir, self.epoch);
        let mut old = std::mem::replace(&mut self.active, newer);
        self.active.stopped = true;
        old.stopped = false;
        self.frozen = Some((old.pending.clone(), view, Arc::new(())));
        self.worker = Some(std::thread::Builder::new().spawn(move || {
            #[cfg(feature = "mmap")]
            if let Some(job) = prefault {
                job.run();
            }
            old.publish_pending()?;
            fs::remove_file(sealed)?;
            // A third epoch must never survive a crash, even if the
            // filesystem reorders unrelated directory updates.
            sync_directory(&dir)?;
            if prepare && let Some(epoch) = next.checked_add(1) {
                return Self::prepare_file(&dir, epoch, layout, sync, capacity, prime, prefix)
                    .map(Some);
            }
            Ok(None)
        })?);
        self.epoch = next;
        self.active.stopped = false;
        Ok(())
    }

    /// Success acknowledges the synced active log. It does not wait for
    /// publication of the previous segment unless rotation needs its slot.
    pub fn put(&mut self, key: K, value: V) -> io::Result<()> {
        self.active.ready()?;
        let frame = self.active.encode(&key, &value)?;
        if self.active.full(&key, &frame) {
            self.rotate()?;
        }
        self.active.append(key, value, frame)
    }

    /// Sync independent puts in input order, rotating before the group if
    /// needed. At most one older publication can overlap. As with
    /// [RedoTree::put_group], a crash can expose a prefix, not atomicity.
    /// Success covers the active log; call checkpoint to await publication.
    pub fn put_group(&mut self, rows: Vec<(K, V)>) -> io::Result<()> {
        self.active.ready()?;
        if rows.is_empty() {
            return Ok(());
        }
        let (rotate, buffer) = self.active.prepare_group(&rows)?;
        if rotate {
            self.rotate()?;
        }
        self.active.append_group(rows, &buffer)
    }

    /// Sync one atomic PCR2 batch as in [RedoTree::put_atomic]. Rotate
    /// before the complete frame if necessary, never within it.
    pub fn put_atomic(&mut self, rows: Vec<(K, V)>) -> io::Result<()> {
        self.put_atomic_estimated(rows, None)
    }

    /// As put_atomic, with a hint counting batches *after* this one.
    /// On rollover only, estimate the following spare's demand assuming
    /// similarly sized batches. A short estimate may force a later inline
    /// rotation. It never limits writes or discards a prepared successor.
    /// Positive hints cap zero initialization, not filesystem reservations.
    pub fn put_atomic_with_remaining(
        &mut self,
        rows: Vec<(K, V)>,
        remaining: u64,
    ) -> io::Result<()> {
        self.put_atomic_estimated(rows, Some(remaining))
    }

    fn put_atomic_estimated(
        &mut self,
        rows: Vec<(K, V)>,
        remaining: Option<u64>,
    ) -> io::Result<()> {
        self.active.ready()?;
        if rows.is_empty() {
            return Ok(());
        }
        let (rotate, bytes) = self.active.prepare_atomic(&rows)?;
        if rotate {
            if let Some(after) = remaining {
                let demand = spare_demand(self.active.limits.bytes, bytes.len() as u64, after);
                self.rotate_with(self.prepare && demand > 0, None, demand)?;
            } else {
                self.rotate()?;
            }
        }
        self.active.append_group(rows, &bytes)
    }

    // Never open a session on a changing root. The frozen view is pinned
    // until finish refreshes the active tree. Rotation may transfer the
    // same pin into the frozen view, never across a base publication.
    pub(super) fn update_value(&mut self, policy: CachePolicy, key: &K) -> io::Result<Option<V>> {
        self.active.ready()?;
        if let Some((map, view, _)) = &mut self.frozen {
            if let Some(v) = self.active.pending.get(key).or_else(|| map.get(key)) {
                return Ok(Some(v.clone()));
            }
            return view.get(key);
        }
        self.active.lookup_reused(policy)?(key)
    }

    /// Encoded extent of the owner's current base, excluding redo and
    /// including obsolete pages. A sizing hint, not a resident memory bound.
    /// During publication this is the pre-publication base.
    pub fn lookup_base_extent(&self) -> u64 {
        self.active.tree.state.end
    }

    /// Counters of the base consulted by lookup_reused, including the
    /// frozen pin during publication. Compare deltas only within one
    /// session, with no intervening cache policy change or rotation.
    pub fn lookup_stats(&self) -> Option<CacheStats> {
        match &self.frozen {
            Some((_, view, _)) => Some(view.stats()),
            None => self.retained_stats(),
        }
    }

    /// Traverse the current committed root once, admitting reachable
    /// pages only. Returns exact encoded charges on success. None means
    /// the live base exceeded a caller cap; the old cache is unchanged.
    /// Obsolete pages and pending writes are excluded. Both pools and
    /// traversal scratch can coexist. Reuse with the same All policy.
    pub fn try_warm_live_base(
        &mut self,
        pages: usize,
        bytes: usize,
    ) -> io::Result<Option<CacheStats>> {
        self.active.ready()?;
        if self.frozen.is_some() {
            return Err(invalid("checkpoint in flight"));
        }
        let policy = CachePolicy::All { pages, bytes };
        let mut view = self.active.tree.read_session(policy)?;
        if !view.fill_live_base()? {
            return Ok(None);
        }
        let stats = view.stats();
        self.active.retained = Some(Box::new((policy, view)));
        Ok(Some(stats))
    }

    /// Replace the retained base cache with paths for caller-selected keys.
    /// Reads only the committed base, never seeds values from uncommitted
    /// inputs. Pending writes still take precedence. Refuses a frozen base.
    /// Until success, the prior pool may coexist with the new one.
    pub fn warm_lookup_paths(
        &mut self,
        policy: CachePolicy,
        keys: impl IntoIterator<Item = K>,
    ) -> io::Result<CacheStats> {
        self.active.ready()?;
        if self.frozen.is_some() {
            return Err(invalid("checkpoint in flight"));
        }
        let mut view = self.active.tree.read_session(policy)?;
        for key in keys {
            view.warm_path(&key)?;
        }
        let stats = view.stats();
        self.active.retained = Some(Box::new((policy, view)));
        Ok(stats)
    }

    /// Retain the owner's base session across lookup batches until a
    /// policy change, release, publication or rotation. While a frozen
    /// view exists, [Self::with_frozen_cache] controls that view instead.
    ///
    /// ```compile_fail,E0499
    /// use persist_collections::{CachePolicy, Postcard, PipelinedRedo};
    /// fn exclusive(db:&mut PipelinedRedo<u64,u64,Postcard>) -> std::io::Result<()> {
    ///     let mut get = db.lookup_reused(CachePolicy::Disabled)?;
    ///     db.checkpoint()?;
    ///     let _ = get(&1)?;
    ///     Ok(())
    /// }
    /// ```
    pub fn lookup_reused(
        &mut self,
        policy: CachePolicy,
    ) -> io::Result<impl FnMut(&K) -> io::Result<Option<V>> + '_> {
        self.active.ready()?;
        Ok(move |key: &K| self.update_value(policy, key))
    }

    /// Drop the temporary active cache. The frozen view remains pinned
    /// until the background publication is joined.
    pub fn release_lookup(&mut self) {
        self.active.release_lookup();
    }

    /// Probe counters for the retained active base, excluding frozen views.
    pub fn retained_stats(&self) -> Option<CacheStats> {
        self.active.retained_stats()
    }

    /// Capture an owned view without waiting for background publication.
    /// While a checkpoint runs, fork the pre-publication base and copy the
    /// sealed and active changes in that order. Each live view can retain
    /// two segments worth of cloned payloads plus its base cache.
    pub fn read_session(&self, policy: CachePolicy) -> io::Result<RedoReadSession<K, V, F>> {
        self.active.ready()?;
        let Some((sealed, pin, _)) = &self.frozen else {
            return self.active.read_session(policy);
        };
        let base = self.active.tree.fork_redo_pin(pin, policy)?;
        let mut pending = sealed.clone();
        for (k, v) in &self.active.pending {
            pending.insert(k.clone(), v.clone());
        }
        Ok(RedoReadSession { base, pending })
    }

    /// Like [Self::read_session], but copy the sealed segment only once
    /// per cache and rotation. Active puts are cloned on every capture.
    /// Without a sealed layer the cache retains the current generation’s
    /// page file and shared guard. Each view has its own decoded page cache.
    /// Prefer this for many simultaneous views of large immutable values.
    pub fn shared_read_session(
        &self,
        policy: CachePolicy,
        cache: &mut RedoLayerCache<K, V>,
    ) -> io::Result<SharedRedoReadSession<K, V, F>> {
        self.active.ready()?;
        let (base, sealed) = if let Some((map, pin, id)) = &self.frozen {
            cache.base = None;
            let base = DurableBPlusTree::share_redo_pin(pin, policy);
            let layer = match &cache.entry {
                Some((tag, layer)) if Arc::ptr_eq(tag, id) => Arc::clone(layer),
                _ => {
                    let layer = Arc::new(map.clone());
                    cache.entry = Some((Arc::clone(id), Arc::clone(&layer)));
                    layer
                }
            };
            (base, Some(layer))
        } else {
            cache.entry = None;
            (
                self.active
                    .tree
                    .share_current_base(&self.owner, &mut cache.base, policy)?,
                None,
            )
        };
        Ok(SharedRedoReadSession {
            base,
            sealed,
            active: self.active.pending.clone(),
        })
    }

    /// Newest write wins even while the underlying root is changing.
    /// The argument controls the temporary view when no rotation is pending.
    /// The pinned view uses [Self::with_frozen_cache] across calls.
    pub fn lookup(
        &mut self,
        policy: CachePolicy,
    ) -> io::Result<impl FnMut(&K) -> io::Result<Option<V>> + '_> {
        self.active.ready()?;
        let mut direct = if self.frozen.is_none() {
            Some(self.active.tree.read_session(policy)?)
        } else {
            None
        };
        Ok(move |key: &K| {
            if let Some(v) = self.active.pending.get(key) {
                return Ok(Some(v.clone()));
            }
            if let Some((map, view, _)) = &mut self.frozen {
                if let Some(v) = map.get(key) {
                    return Ok(Some(v.clone()));
                }
                return view.get(key);
            }
            direct.as_mut().expect("unsealed session").get(key)
        })
    }

    /// Offer a soft checkpoint opportunity. The predicate receives the
    /// active segment's distinct key count and encoded logical byte count.
    /// False defers publication without joining an earlier worker. True
    /// means the active changes were checkpointed, consuming a prepared
    /// spare if available. This never changes put acknowledgement or
    /// per-segment limits. A sealed segment can coexist with the active
    /// segment. Call [Self::checkpoint] for an unconditional final barrier.
    pub fn checkpoint_if(&mut self, due: impl FnOnce(usize, u64) -> bool) -> io::Result<bool> {
        let (keys, bytes) = self.active.pending_usage()?;
        if bytes == 0 || !due(keys, bytes) {
            return Ok(false);
        }
        self.checkpoint_prepared()?;
        Ok(true)
    }

    /// Checkpoint using a prepared, durable empty successor when available.
    /// Returns true if the successor was consumed. Otherwise this performs
    /// a normal checkpoint. The next rotation may create its log inline
    /// unless [Self::start_preparation] is called again after consumption.
    pub fn checkpoint_prepared(&mut self) -> io::Result<bool> {
        self.active.ready()?;
        self.finish()?;
        if self.active.end == 0 || self.spare.is_none() {
            self.active.checkpoint()?;
            return Ok(false);
        }
        let next = self
            .epoch
            .checked_add(1)
            .ok_or_else(|| invalid("redo epoch exhausted"))?;
        // Only prepare_file can supply the spare. It creates a new file,
        // syncs the file and its name, then leaves its write cursor at offset 0.
        self.active.publish_pending()?;
        self.active.stopped = true;
        fs::remove_file(self.active.layout.path(&self.dir, self.epoch))?;
        sync_directory(&self.dir)?;
        self.active.log = self.spare.take().expect("checked before publication");
        self.active.end = 0;
        self.epoch = next;
        self.active.stopped = false;
        Ok(true)
    }

    /// Close after joining all workers, leaving at most this many logical
    /// encoded bytes in the synced active log for replay. Returns the
    /// retained byte count. Zero requests a full checkpoint. The budget
    /// excludes fixed padding and does not bound open latency or file size.
    /// Keep the whole directory, including logs, for recovery. On any error
    /// reopen to resolve the outcome. This never changes put barriers.
    pub fn close_with_replay_budget(mut self, budget: u64) -> io::Result<u64> {
        self.active.ready()?;
        self.finish()?;
        let (_, bytes) = self.active.pending_usage()?;
        if bytes > budget {
            self.active.checkpoint()?;
            return Ok(0);
        }
        Ok(bytes)
    }

    /// Join the previous publication and publish all remaining writes.
    pub fn checkpoint(&mut self) -> io::Result<()> {
        self.active.ready()?;
        self.finish()?;
        self.active.checkpoint()
    }
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn pipeline_preserves_log_flags_across_spares_and_reopen() -> io::Result<()> {
    isolated_reopens(
        "pipeline_preserves_log_flags_across_spares_and_reopen",
        check_pipeline_preserves_log_flags_across_spares_and_reopen,
    )
}

#[cfg(all(test, feature = "postcard"))]
fn check_pipeline_preserves_log_flags_across_spares_and_reopen() -> io::Result<()> {
    use rustix::fs::{OFlags, fcntl_getfl};
    for prepare in [false, true] {
        let dir = tempfile::tempdir()?;
        for (round, sync) in [RedoSync::FileOnWrite, RedoSync::Data, RedoSync::FileOnWrite]
            .into_iter()
            .enumerate()
        {
            let mut db = PipelinedRedo::<u64, u64, crate::Postcard>::open_with_sync(
                dir.path(),
                17,
                RedoLimits {
                    keys: 1,
                    bytes: 4096,
                },
                sync,
            )?;
            if prepare {
                db = db.with_preparation();
            }
            for i in 0..4 {
                let k = round as u64 * 4 + i;
                db.put(k, k)?;
                db.finish()?;
                assert_eq!(db.active.sync, sync);
                for file in std::iter::once(&db.active.log).chain(db.spare.iter()) {
                    assert_eq!(
                        fcntl_getfl(file)?.contains(OFlags::SYNC),
                        sync == RedoSync::FileOnWrite
                    );
                }
                assert_eq!(db.lookup(CachePolicy::Disabled)?(&0)?, Some(0));
            }
        }
    }
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
fn isolated_reopens(name: &str, check: fn() -> io::Result<()>) -> io::Result<()> {
    isolated_test(&format!("durable_bplus_tree::redo::{name}"), check)
}

#[cfg(all(test, feature = "postcard"))]
pub(super) fn isolated_test(name: &str, check: fn() -> io::Result<()>) -> io::Result<()> {
    // Parallel crash tests can transiently inherit locked descriptors
    // between fork and exec. Keep these loops free of sibling spawners.
    // The completion marker also detects a stale --exact filter.
    const CHILD: &str = "PC_REOPEN_TEST_CHILD";
    if std::env::var(CHILD).as_deref() == Ok(name) {
        check()?;
        println!("completed {name}");
        return Ok(());
    }
    let child = std::process::Command::new(std::env::current_exe()?)
        .arg("--exact")
        .arg(name)
        .arg("--nocapture")
        .env(CHILD, name)
        .output()?;
    assert!(
        child.status.success()
            && String::from_utf8_lossy(&child.stdout).contains(&format!("completed {name}")),
        "{child:?}"
    );
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn fixed_reopens_every_prefix_and_rejects_interior_damage() -> io::Result<()> {
    isolated_reopens(
        "fixed_reopens_every_prefix_and_rejects_interior_damage",
        check_fixed_reopens_every_prefix_and_rejects_interior_damage,
    )
}

#[cfg(all(test, feature = "postcard"))]
fn check_fixed_reopens_every_prefix_and_rejects_interior_damage() -> io::Result<()> {
    let all: Vec<_> = (0..=255).collect();
    assert_eq!(fixed_prefix(fixed_encode(&all).as_slice())?.0, all);
    let dir = tempfile::tempdir()?;
    let limits = RedoLimits {
        keys: 4,
        bytes: 256,
    };
    type Db = PipelinedRedo<u64, u64, crate::Postcard>;
    let open = || Db::open_with_layout(dir.path(), 17, limits, RedoSync::Data, RedoLayout::Fixed);
    let mut db = open()?;
    db.put(1, 11)?;
    let first = db.active.end as usize * 2;
    db.put(2, 22)?;
    let end = db.active.end as usize * 2;
    drop(db);
    assert!(Db::open(dir.path(), 17, limits).is_err());
    let path = RedoLayout::Fixed.path(dir.path(), 0);
    let image = fs::read(&path)?;
    assert_eq!(image.len(), 512);
    for cut in first..=end {
        let mut damaged = image.clone();
        damaged[cut..].fill(0);
        fs::write(&path, damaged)?;
        let mut db = open()?;
        assert_eq!(db.lookup(CachePolicy::Disabled)?(&1)?, Some(11));
        assert_eq!(
            db.lookup(CachePolicy::Disabled)?(&2)?,
            (cut == end).then_some(22)
        );
        db.put(3, 33)?;
        drop(db);
        let mut db = open()?;
        assert_eq!(db.lookup(CachePolicy::Disabled)?(&3)?, Some(33));
    }
    for digit in [0, 17, if image[first - 1] == 1 { 2 } else { 1 }] {
        let mut damaged = image.clone();
        damaged[first - 1] = digit;
        fs::write(&path, &damaged)?;
        assert!(open().is_err());
        assert_eq!(fs::read(&path)?, damaged);
    }
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn prepared_checkpoint_recovery_cuts() -> io::Result<()> {
    isolated_reopens(
        "prepared_checkpoint_recovery_cuts",
        check_prepared_checkpoint_recovery_cuts,
    )
}

#[cfg(all(test, feature = "postcard"))]
fn check_prepared_checkpoint_recovery_cuts() -> io::Result<()> {
    for layout in [RedoLayout::Fixed, RedoLayout::Append] {
        for cut in 0..=4 {
            let dir = tempfile::tempdir()?;
            let open = || {
                PipelinedRedo::<u64, u64, crate::Postcard>::open_with_layout(
                    dir.path(),
                    17,
                    RedoLimits {
                        keys: 4,
                        bytes: 512,
                    },
                    RedoSync::Data,
                    layout,
                )
            };
            let mut db = open()?;
            db.put(1, 10)?;
            assert!(!db.checkpoint_prepared()?);
            db.start_preparation()?;
            assert!(!db.checkpoint_prepared()?);
            db.put_group(vec![(1, 15), (1, 20), (2, 30)])?;
            if cut == 4 {
                // Force unlink failure after publication. Restore the name
                // before reopening to exercise the two-epoch replay path.
                let path = layout.path(dir.path(), db.epoch);
                let hidden = dir.path().join("hidden");
                fs::rename(&path, &hidden)?;
                assert!(db.checkpoint_prepared().is_err());
                assert!(db.put(3, 40).is_err());
                fs::rename(hidden, path)?;
            } else {
                if cut >= 1 {
                    db.active.publish_pending()?;
                }
                if cut >= 2 {
                    fs::remove_file(layout.path(dir.path(), db.epoch))?;
                }
                if cut >= 3 {
                    sync_directory(dir.path())?;
                }
            }
            drop(db);
            let mut after = open()?;
            assert_eq!(after.lookup(CachePolicy::Disabled)?(&1)?, Some(20));
            assert_eq!(after.lookup(CachePolicy::Disabled)?(&2)?, Some(30));
            assert_eq!(after.lookup(CachePolicy::Disabled)?(&3)?, None);
        }
    }
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn dense_fixed_empty_only_and_reopen() -> io::Result<()> {
    isolated_reopens(
        "dense_fixed_empty_only_and_reopen",
        check_dense_fixed_empty_only_and_reopen,
    )
}

#[cfg(all(test, feature = "postcard"))]
fn check_dense_fixed_empty_only_and_reopen() -> io::Result<()> {
    use std::os::unix::fs::FileExt;
    let dir = tempfile::tempdir()?;
    let limits = RedoLimits {
        keys: 4,
        bytes: 256,
    };
    type Db = PipelinedRedo<u64, u64, crate::Postcard>;
    let open = || Db::open_with_layout(dir.path(), 17, limits, RedoSync::Data, RedoLayout::Fixed);
    let mut scratch = [255; 37];
    let mut db = open()?;
    assert!(db.prime_empty_fixed(&mut []).is_err());
    db.prime_empty_fixed(&mut scratch)?;
    assert_eq!(scratch, [0; 37]);
    assert_eq!(db.active.log.stream_position()?, 0);
    assert_eq!(
        fs::read(RedoLayout::Fixed.path(dir.path(), 0))?,
        vec![0; 512]
    );
    db.put(1, 11)?;
    assert_eq!(
        db.prime_empty_fixed(&mut scratch).unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
    drop(db);
    let mut db = open()?;
    assert!(db.prime_empty_fixed(&mut scratch).is_err());
    db.checkpoint()?;
    db.prime_empty_fixed(&mut scratch)?;
    db.put(2, 22)?;
    db.checkpoint()?;
    // Stop after a non-block-aligned prefix before sync.
    db.active.log.write_all_at(&scratch, 0)?;
    drop(db);
    let mut db = open()?;
    assert_eq!(db.lookup(CachePolicy::Disabled)?(&1)?, Some(11));
    assert_eq!(db.lookup(CachePolicy::Disabled)?(&2)?, Some(22));
    let path = RedoLayout::Fixed.path(dir.path(), db.epoch);
    let original = db.active.replace_log_for_test(File::open(path)?);
    assert!(db.prime_empty_fixed(&mut scratch).is_err());
    assert!(db.put(3, 33).is_err());
    drop(original);
    drop(db);
    let mut db = open()?;
    db.put(3, 33)?;
    drop(db);
    let other = tempfile::tempdir()?;
    let mut append = Db::open(other.path(), 17, limits)?;
    assert!(append.prime_empty_fixed(&mut scratch).is_err());
    append.put(1, 11)
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn fixed_prefix_prediction_is_not_a_write_limit() -> io::Result<()> {
    isolated_reopens(
        "fixed_prefix_prediction_is_not_a_write_limit",
        check_fixed_prefix_prediction_is_not_a_write_limit,
    )
}

#[cfg(all(test, feature = "postcard"))]
fn check_fixed_prefix_prediction_is_not_a_write_limit() -> io::Result<()> {
    let limits = RedoLimits {
        keys: 4,
        bytes: 256,
    };
    type Db = PipelinedRedo<u64, u64, crate::Postcard>;
    for predicted in [0, 1, 17, 18, 255, 256] {
        let dir = tempfile::tempdir()?;
        let open =
            || Db::open_with_layout(dir.path(), 17, limits, RedoSync::Data, RedoLayout::Fixed);
        let mut db = open()?;
        let mut scratch = [255; 17];
        assert_eq!(
            db.prime_fixed_prefix(257, &mut scratch).unwrap_err().kind(),
            io::ErrorKind::InvalidInput
        );
        db.prime_fixed_prefix(predicted, &mut scratch)?;
        assert_eq!(db.active.log.stream_position()?, 0);
        assert_eq!(db.active.log.metadata()?.len(), 512);
        assert_eq!(scratch, if predicted == 0 { [255; 17] } else { [0; 17] });
        db.put(1, 11)?;
        assert_eq!(
            db.prime_fixed_prefix(1, &mut scratch).unwrap_err().kind(),
            io::ErrorKind::WouldBlock
        );
        db.put(2, 22)?;
        drop(db);
        let mut db = open()?;
        assert_eq!(db.lookup(CachePolicy::Disabled)?(&1)?, Some(11));
        assert_eq!(db.lookup(CachePolicy::Disabled)?(&2)?, Some(22));
        db.checkpoint()?;
        db.start_preparation()?;
        assert_eq!(
            db.prime_fixed_prefix(predicted, &mut scratch)
                .unwrap_err()
                .kind(),
            io::ErrorKind::WouldBlock
        );
        db.wait_for_preparation()?;
        db.prime_fixed_prefix(predicted, &mut scratch)?;
    }
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn forecast_tracks_only_checkpointed_segment() -> io::Result<()> {
    isolated_reopens(
        "forecast_tracks_only_checkpointed_segment",
        check_forecast_tracks_only_checkpointed_segment,
    )
}

#[cfg(all(test, feature = "postcard"))]
fn check_forecast_tracks_only_checkpointed_segment() -> io::Result<()> {
    use crate::adaptive::ByteForecast;
    let dir = tempfile::tempdir()?;
    let limits = RedoLimits {
        keys: 4,
        bytes: 256,
    };
    let open = || {
        PipelinedRedo::<u64, u64, crate::Postcard>::open_with_layout(
            dir.path(),
            17,
            limits,
            RedoSync::Data,
            RedoLayout::Fixed,
        )
    };
    let mut db = open()?;
    let mut forecast = ByteForecast::new(u64::MAX, u64::MAX, std::num::NonZeroU64::MIN);
    let mut scratch = [0; 19];
    assert_eq!(db.prime_predicted(&forecast, &mut scratch)?, 256);
    db.put(1, 10)?;
    db.put(1, 20)?;
    let expected = db.active.end;
    assert_eq!(db.checkpoint_observed(&mut forecast)?, expected);
    assert_eq!(db.prime_predicted(&forecast, &mut scratch)?, expected);
    db.put(2, 22)?;
    let previous = forecast;
    let original = db
        .active
        .replace_log_for_test(File::open(RedoLayout::Fixed.path(dir.path(), db.epoch))?);
    assert!(db.checkpoint_observed(&mut forecast).is_err());
    assert_eq!(forecast, previous);
    drop(original);
    drop(db);
    let mut db = open()?;
    assert_eq!(db.lookup(CachePolicy::Disabled)?(&1)?, Some(20));
    assert_eq!(db.lookup(CachePolicy::Disabled)?(&2)?, Some(22));
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn group_encoding_matches_reference() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = RedoTree::<u64, crate::BinaryValue, crate::Postcard>::open(dir.path(), 1)?;
    db.put(0, crate::BinaryValue(vec![11]))?;
    for count in [1, 2, 8, 32] {
        let rows: Vec<_> = (0..count)
            .map(|i| (i % 5, crate::BinaryValue(vec![i as u8; i as usize * 23])))
            .collect();
        for keys in [1, 5, 6] {
            for bytes in [db.end, db.end + 1, 256, 4096, 65536] {
                db.limits = RedoLimits { keys, bytes };
                match (db.prepare_group_reference(&rows), db.prepare_group(&rows)) {
                    (Ok(x), Ok(y)) => assert_eq!(x, y),
                    (Err(x), Err(y)) => {
                        assert_eq!((x.kind(), x.to_string()), (y.kind(), y.to_string()))
                    }
                    _ => panic!("group acceptance mismatch"),
                }
            }
        }
    }
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
#[ignore = "paired release measurement, no file I/O in timed loop"]
fn group_encoding_cpu() -> io::Result<()> {
    use std::{hint::black_box, time::Instant};
    let dir = tempfile::tempdir()?;
    let db = RedoTree::<u64, crate::BinaryValue, crate::Postcard>::open(dir.path(), 1)?;
    for size in [16, 4096] {
        for count in [4, 8, 64] {
            let rows: Vec<_> = (0..count)
                .map(|i| (i, crate::BinaryValue(vec![i as u8; size])))
                .collect();
            assert_eq!(db.prepare_group(&rows)?, db.prepare_group_reference(&rows)?);
            let reps = if size == 16 {
                65536 / count
            } else {
                8192 / count
            };
            for run in 0..13 {
                for phase in 0..2 {
                    let reference = (phase + run) % 2 == 0;
                    let t = Instant::now();
                    for _ in 0..reps {
                        black_box(if reference {
                            db.prepare_group_reference(black_box(&rows))?
                        } else {
                            db.prepare_group(black_box(&rows))?
                        });
                    }
                    println!(
                        "cpu,{size},{count},{run},{reference},{reps},{}",
                        t.elapsed().as_nanos()
                    );
                }
            }
        }
    }
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn atomic_preflight_and_corrupt_lengths() -> io::Result<()> {
    isolated_reopens(
        "atomic_preflight_and_corrupt_lengths",
        check_atomic_preflight_and_corrupt_lengths,
    )
}

#[cfg(all(test, feature = "postcard"))]
fn check_atomic_preflight_and_corrupt_lengths() -> io::Result<()> {
    type Db = RedoTree<u64, u64, crate::Postcard>;
    let dir = tempfile::tempdir()?;
    let open = || {
        Db::open_bounded(
            dir.path(),
            11,
            RedoLimits {
                keys: 2,
                bytes: 512,
            },
        )
    };
    let mut db = open()?;
    let rows = vec![(1, 10), (2, 20)];
    db.put_atomic(vec![])?;
    let (_, frame) = db.prepare_atomic(&rows)?;
    let bound = frame.len() as u64;
    db.limits.bytes = bound - 1;
    assert!(db.put_atomic(rows.clone()).is_err());
    assert_eq!(db.pending_usage()?, (0, 0));
    db.limits.bytes = bound;
    db.put_atomic(rows.clone())?;
    assert_eq!(db.pending_usage()?, (2, bound));
    assert!(db.put_atomic(vec![(1, 1), (2, 2), (3, 3)]).is_err());
    assert_eq!(db.pending_usage()?, (2, bound));
    db.put_atomic(rows)?;
    assert_eq!(db.pending_usage()?, (2, bound));
    drop(db);
    let path = dir.path().join("puts.redo");
    for (at, n) in [
        (HEADER, 0),
        (HEADER, 1),
        (HEADER, u32::MAX),
        (HEADER + 4, u32::MAX),
    ] {
        let mut bad = frame.clone();
        bad[at..at + 4].copy_from_slice(&n.to_le_bytes());
        let end = bad.len() - 4;
        let crc = crc32(&bad[HEADER..end]);
        bad[end..].copy_from_slice(&crc.to_le_bytes());
        fs::write(&path, &bad)?;
        assert!(open().is_err());
        assert_eq!(fs::read(&path)?, bad);
    }
    fs::write(&path, &frame)?;
    let mut db = open()?;
    let _original = db.replace_log_for_test(File::open(&path)?);
    let err = db.put_atomic(vec![(1, 99)]).unwrap_err();
    assert!(err.get_ref().unwrap().is::<crate::SaveOutcomeUnknown>());
    assert!(db.put(2, 0).is_err());
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn failed_successor_worker_stops_publication() -> io::Result<()> {
    isolated_reopens(
        "failed_successor_worker_stops_publication",
        check_failed_successor_worker_stops_publication,
    )
}

#[cfg(all(test, feature = "postcard"))]
fn check_failed_successor_worker_stops_publication() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let open = || {
        PipelinedRedo::<u64, u64, crate::Postcard>::open_with_layout(
            dir.path(),
            17,
            RedoLimits {
                keys: 4,
                bytes: 512,
            },
            RedoSync::Data,
            RedoLayout::Fixed,
        )
    };
    let mut db = open()?;
    db.put_atomic(vec![(1, 10), (2, 20)])?;
    assert!(
        db.start_checkpoint_preparing_fixed(513, vec![0; 32])
            .is_err()
    );
    // Simulate a conflicting exclusive creation after the old log retires.
    let obstruction = RedoLayout::Fixed.path(dir.path(), 2);
    File::create_new(&obstruction)?;
    assert!(db.start_checkpoint_preparing_fixed(512, vec![0; 32])?);
    assert!(db.wait_for_preparation().is_err());
    assert!(db.put(1, 0).is_err());
    assert!(db.start_checkpoint().is_err());
    drop(db);
    fs::remove_file(obstruction)?;
    let db = open()?;
    assert_eq!(
        db.read_session(CachePolicy::Disabled)?.range(&1, &2)?,
        vec![(1, 10), (2, 20)]
    );
    Ok(())
}

#[test]
fn fixed_reader_boundaries() -> io::Result<()> {
    struct Short<'a>(&'a [u8], usize, bool, bool);
    impl Read for Short<'_> {
        fn read(&mut self, dst: &mut [u8]) -> io::Result<usize> {
            if std::mem::take(&mut self.2) {
                return Err(io::ErrorKind::Interrupted.into());
            }
            if self.0.is_empty() && self.3 {
                return Err(io::ErrorKind::Other.into());
            }
            let n = self.1.min(dst.len());
            self.0.read(&mut dst[..n])
        }
    }
    let bytes: Vec<_> = (0..=255).collect();
    let encoded = fixed_encode(&bytes);
    for size in [1, 2, 3, 17, 512] {
        for cut in 0..=encoded.len() {
            let mut file = encoded[..cut].to_vec();
            file.resize(cut + 19, 0);
            let (got, used) = fixed_prefix(Short(&file, size, true, false))?;
            assert_eq!(got, bytes[..cut / 2]);
            assert_eq!(used, cut as u64);
            file.push(1);
            assert!(fixed_prefix(Short(&file, size, false, false)).is_err());
        }
        assert!(fixed_prefix(Short(&[1, 17], size, false, false)).is_err());
        assert_eq!(
            fixed_prefix(Short(&[0; 33], size, false, true))
                .unwrap_err()
                .kind(),
            io::ErrorKind::Other
        );
    }
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn bounded_close_replays_after_publication() -> io::Result<()> {
    isolated_reopens(
        "bounded_close_replays_after_publication",
        check_bounded_close_replays_after_publication,
    )
}

#[cfg(all(test, feature = "postcard"))]
fn check_bounded_close_replays_after_publication() -> io::Result<()> {
    for layout in [RedoLayout::Fixed, RedoLayout::Append] {
        for keep in [false, true] {
            let dir = tempfile::tempdir()?;
            let open = || {
                PipelinedRedo::<u64, u64, crate::Postcard>::open_with_layout(
                    dir.path(),
                    17,
                    RedoLimits {
                        keys: 4,
                        bytes: 512,
                    },
                    RedoSync::Data,
                    layout,
                )
            };
            let mut db = open()?;
            db.put(1, 10)?;
            assert!(db.start_checkpoint()?);
            db.put_atomic(vec![(1, 11), (2, 22)])?;
            let bytes = db.active.end;
            let retained = db.close_with_replay_budget(if keep { bytes } else { bytes - 1 })?;
            assert_eq!(retained, if keep { bytes } else { 0 });
            let db = open()?;
            assert_eq!(db.active.end, retained);
            assert_eq!(
                db.read_session(CachePolicy::Disabled)?.range(&1, &2)?,
                vec![(1, 11), (2, 22)]
            );
            assert_eq!(db.close_with_replay_budget(0)?, 0);
            assert_eq!(open()?.active.end, 0);
        }
    }
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn warmed_paths_respect_pending_and_frozen() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = PipelinedRedo::<u64, u64, crate::Postcard>::open_with_layout(
        dir.path(),
        17,
        RedoLimits {
            keys: 4,
            bytes: 512,
        },
        RedoSync::Data,
        RedoLayout::Fixed,
    )?;
    let policy = CachePolicy::All {
        pages: 8,
        bytes: 4096,
    };
    db.warm_lookup_paths(policy, [0])?;
    db.load_sorted([(1, 10), (3, 30)])?;
    db.put(1, 11)?;
    let initial = db.warm_lookup_paths(policy, 0..5)?;
    assert!(initial.bytes as u64 <= db.lookup_base_extent());
    assert_eq!(db.lookup_stats(), Some(initial));
    assert_eq!(db.lookup_reused(policy)?(&1)?, Some(11));
    assert_eq!(db.lookup_reused(policy)?(&2)?, None);
    assert!(db.start_checkpoint()?);
    assert!(db.warm_lookup_paths(policy, [1]).is_err());
    let frozen = db.lookup_stats().unwrap();
    assert_eq!(db.lookup_reused(policy)?(&1)?, Some(11));
    assert_eq!(db.lookup_stats(), Some(frozen));
    db.put(1, 12)?;
    assert_eq!(db.lookup_reused(policy)?(&1)?, Some(12));
    db.checkpoint()?;
    db.warm_lookup_paths(policy, [1, 3])?;
    assert_eq!(db.lookup_reused(policy)?(&1)?, Some(12));
    assert_eq!(db.lookup_reused(policy)?(&3)?, Some(30));
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn live_base_ignores_retired_pages_and_preserves_old_pool() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = PipelinedRedo::<u64, u64, crate::Postcard>::open_with_layout(
        dir.path(),
        17,
        RedoLimits {
            keys: 4,
            bytes: 512,
        },
        RedoSync::Data,
        RedoLayout::Fixed,
    )?;
    assert_eq!(db.try_warm_live_base(0, 0)?, Some(CacheStats::default()));
    db.load_sorted((0..512).map(|i| (i, i)))?;
    let policy = CachePolicy::All {
        pages: 512,
        bytes: 1 << 20,
    };
    for i in 0..4 {
        db.put(i, 1000 + i)?;
        db.checkpoint()?;
        let stats = db.try_warm_live_base(512, 1 << 20)?.unwrap();
        assert!(stats.pages > 1 && (stats.bytes as u64) < db.lookup_base_extent());
        assert_eq!(stats.evictions, 0);
        assert!(
            db.try_warm_live_base(stats.pages - 1, stats.bytes)?
                .is_none()
        );
        assert!(
            db.try_warm_live_base(stats.pages, stats.bytes - 1)?
                .is_none()
        );
        assert_eq!(db.lookup_stats(), Some(stats));
        for k in 0..512 {
            assert_eq!(
                db.lookup_reused(policy)?(&k)?,
                Some(if k <= i { 1000 + k } else { k })
            );
        }
        assert_eq!(db.lookup_stats().unwrap().misses, 0);
        assert_eq!(
            db.try_warm_live_base(stats.pages, stats.bytes)?,
            Some(stats)
        );
    }
    db.put(0, 999)?;
    db.try_warm_live_base(512, 1 << 20)?;
    assert_eq!(db.lookup_reused(policy)?(&0)?, Some(999));
    db.start_checkpoint()?;
    assert!(db.try_warm_live_base(512, 1 << 20).is_err());
    db.checkpoint()
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn repeated_spares_preserve_latest_acknowledgement() -> io::Result<()> {
    isolated_reopens(
        "repeated_spares_preserve_latest_acknowledgement",
        check_repeated_spares_preserve_latest_acknowledgement,
    )
}

#[cfg(all(test, feature = "postcard"))]
fn check_repeated_spares_preserve_latest_acknowledgement() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let open = || {
        PipelinedRedo::<u64, u64, crate::Postcard>::open_with_layout(
            dir.path(),
            17,
            RedoLimits {
                keys: 1,
                bytes: 512,
            },
            RedoSync::Data,
            RedoLayout::Fixed,
        )
    };
    let mut db = open()?;
    db.repeat_fixed_preparation(512, vec![77; 17])?;
    for (n, buf) in [(0, vec![1]), (513, vec![1]), (512, vec![])] {
        assert_eq!(
            db.repeat_fixed_preparation(n, buf).unwrap_err().kind(),
            io::ErrorKind::InvalidInput
        );
    }
    assert!(matches!(&db.spare_storage,Some(SpareStorage::Zero(512,b)) if b.as_slice()==[0;17]));
    db.start_fixed_preparation(31, vec![45; 7])?;
    for k in 0..8 {
        db.put(k, 100 + k)?;
        db.wait_for_preparation()?;
        assert_eq!(db.epoch, k);
        let spare = RedoLayout::Fixed.path(dir.path(), k + 1);
        assert_eq!(fs::read(spare)?, vec![0; 1024]);
    }
    drop(db);
    let mut db = open()?;
    for k in 0..8 {
        assert_eq!(db.lookup_reused(CachePolicy::Disabled)?(&k)?, Some(100 + k));
    }
    db.checkpoint()
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn reserved_spare_is_empty_and_recovers() -> io::Result<()> {
    isolated_reopens(
        "reserved_spare_is_empty_and_recovers",
        check_reserved_spare_is_empty_and_recovers,
    )
}

#[cfg(all(test, feature = "postcard"))]
fn check_reserved_spare_is_empty_and_recovers() -> io::Result<()> {
    for layout in [RedoLayout::Append, RedoLayout::Fixed] {
        let dir = tempfile::tempdir()?;
        let open = || {
            PipelinedRedo::<u64, u64, crate::Postcard>::open_with_layout(
                dir.path(),
                17,
                RedoLimits {
                    keys: 1,
                    bytes: 512,
                },
                RedoSync::Data,
                layout,
            )
        };
        let mut db = open()?;
        if layout == RedoLayout::Append {
            assert_eq!(
                db.reserve_fixed_spares().unwrap_err().kind(),
                io::ErrorKind::InvalidInput
            );
            continue;
        }
        db.put(0, 10)?;
        db.reserve_fixed_spares()?;
        db.start_preparation()?;
        if let Err(e) = db.wait_for_preparation() {
            if e.kind() != io::ErrorKind::Unsupported {
                return Err(e);
            }
            assert!(db.put(1, 11).is_err());
            drop(db);
            assert_eq!(open()?.lookup_reused(CachePolicy::Disabled)?(&0)?, Some(10));
            continue;
        }
        for k in 1..4 {
            assert_eq!(fs::read(layout.path(dir.path(), k))?, vec![0; 1024]);
            db.put(k, k + 10)?;
            db.wait_for_preparation()?;
        }
        drop(db);
        let mut db = open()?;
        for k in 0..4 {
            assert_eq!(db.lookup_reused(CachePolicy::Disabled)?(&k)?, Some(k + 10));
        }
        db.checkpoint()?;
    }
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn escaped_prefix_repair_and_atomic_append() -> io::Result<()> {
    isolated_reopens(
        "escaped_prefix_repair_and_atomic_append",
        check_escaped_prefix_repair_and_atomic_append,
    )
}

#[cfg(all(test, feature = "postcard"))]
fn check_escaped_prefix_repair_and_atomic_append() -> io::Result<()> {
    let all: Vec<u8> = (0..=255).collect();
    let encoded = escaped_encode(&all);
    assert!(!encoded.contains(&0));
    for cut in 0..=encoded.len() {
        let (got, n) = scan_prefix::<true>(&encoded[..cut])?;
        assert_eq!(n, cut as u64);
        assert_eq!(got, all[..got.len()]);
        let len = escaped_encode(&got).len();
        assert!(len == cut || (len + 1 == cut && encoded[len] == 255));
    }
    assert!(scan_prefix::<true>(&[255, 3][..]).is_err());
    assert!(scan_prefix::<true>(&[1, 0, 255, 2][..]).is_err());
    assert_eq!(scan_prefix::<true>((&[255][..]).chain(&[2][..]))?.0, [255]);
    let dir = tempfile::tempdir()?;
    let open = |layout| {
        PipelinedRedo::<u64, Vec<u8>, crate::Postcard>::open_with_layout(
            dir.path(),
            17,
            RedoLimits {
                keys: 4,
                bytes: 256,
            },
            RedoSync::Data,
            layout,
        )
    };
    let mut db = open(RedoLayout::Escaped)?;
    db.put(1, vec![0, 255])?;
    let first = db.active.log.stream_position()? as usize;
    db.put_atomic(vec![(1, vec![255, 0]), (2, vec![0; 8])])?;
    let last = db.active.log.stream_position()? as usize;
    drop(db);
    assert!(open(RedoLayout::Fixed).is_err());
    assert!(open(RedoLayout::Append).is_err());
    let path = RedoLayout::Escaped.path(dir.path(), 0);
    let image = fs::read(&path)?;
    for cut in first..=last {
        let mut partial = image.clone();
        partial[cut..].fill(0);
        fs::write(&path, partial)?;
        let mut db = open(RedoLayout::Escaped)?;
        assert_eq!(
            db.active.log.stream_position()? as usize,
            if cut == last { last } else { first }
        );
        db.put(3, vec![255])?;
        drop(db);
        let mut db = open(RedoLayout::Escaped)?;
        let mut get = db.lookup_reused(CachePolicy::Disabled)?;
        assert_eq!(
            get(&1)?,
            Some(if cut == last {
                vec![255, 0]
            } else {
                vec![0, 255]
            })
        );
        assert_eq!(get(&2)?, (cut == last).then(|| vec![0; 8]));
        assert_eq!(get(&3)?, Some(vec![255]));
    }
    fs::write(path, [1u8; 512])?;
    assert!(open(RedoLayout::Escaped).is_err());
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn escaped_prediction_preserves_variable_segments() -> io::Result<()> {
    isolated_reopens(
        "escaped_prediction_preserves_variable_segments",
        check_escaped_prediction_preserves_variable_segments,
    )
}

#[cfg(all(test, feature = "postcard"))]
fn check_escaped_prediction_preserves_variable_segments() -> io::Result<()> {
    assert_eq!(scaled_prefix(7, 0, 0), 7);
    assert_eq!(scaled_prefix(7, 3, 3), 4);
    assert_eq!(scaled_prefix(7, 3, 4), 5);
    assert_eq!(scaled_prefix(7, 3, 7), 7);
    assert_eq!(scaled_prefix(u64::MAX, u64::MAX, u64::MAX), 1 << 63);
    let dir = tempfile::tempdir()?;
    {
        let layout = RedoLayout::Escaped;
        let open = || {
            PipelinedRedo::<u64, Vec<u8>, crate::Postcard>::open_with_layout(
                dir.path(),
                17,
                RedoLimits {
                    keys: 1,
                    bytes: 256,
                },
                RedoSync::Data,
                layout,
            )
        };
        let mut db = open()?;
        db.predict_escaped_spares(128, vec![1; 13])?;
        db.start_preparation()?;
        for k in 0..8 {
            db.put(k, vec![[0, 255, 32, 1][k as usize % 4]; 180])?;
        }
        db.close_with_replay_budget(256)?;
        let mut db = open()?;
        for k in 0..8 {
            assert_eq!(
                db.lookup_reused(CachePolicy::Disabled)?(&k)?,
                Some(vec![[0, 255, 32, 1][k as usize % 4]; 180])
            );
        }
        db.repeat_fixed_preparation(64, vec![0; 16])?;
        assert!(!db.scale_spare);
        db.checkpoint()?;
    }
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn remaining_hint_never_limits_atomic_writes() -> io::Result<()> {
    isolated_reopens(
        "remaining_hint_never_limits_atomic_writes",
        check_remaining_hint_never_limits_atomic_writes,
    )
}

#[cfg(all(test, feature = "postcard"))]
fn check_remaining_hint_never_limits_atomic_writes() -> io::Result<()> {
    assert_eq!(spare_demand(100, 32, 2), 0);
    assert_eq!(spare_demand(100, 32, 3), 32);
    assert_eq!(spare_demand(100, 32, u64::MAX), 100);
    let dir = tempfile::tempdir()?;
    let open = || {
        PipelinedRedo::<u64, Vec<u8>, crate::Postcard>::open_with_layout(
            dir.path(),
            17,
            RedoLimits {
                keys: 2,
                bytes: 256,
            },
            RedoSync::Data,
            RedoLayout::Escaped,
        )
    };
    let mut db = open()?;
    db.predict_escaped_spares(128, vec![0; 13])?;
    db.start_preparation()?;
    for (i, hint) in [0, 0, 0, u64::MAX, 0].into_iter().enumerate() {
        db.put_atomic_with_remaining(vec![(i as u64, vec![255; 160])], hint)?;
        db.wait_for_preparation()?;
        if i > 0 {
            assert_eq!(db.spare.is_some(), hint > 0);
        }
    }
    drop(db);
    let mut db = open()?;
    for k in 0..5 {
        assert_eq!(
            db.lookup_reused(CachePolicy::Disabled)?(&k)?,
            Some(vec![255; 160])
        );
    }
    db.checkpoint()
}

#[cfg(feature = "postcard")]
impl<K: Clone + Ord + Serialize + DeserializeOwned>
    RedoTree<K, crate::BinaryValue, crate::Postcard>
{
    /// Like [Self::lookup_reused], with borrowed decoding of binary base
    /// leaves. Pending values always take precedence. The returned value
    /// is owned. Supply the host page size as the prefix boundary hint.
    /// All-page caching falls back to ordinary owned decoding.
    pub fn lookup_binary_reused(
        &mut self,
        policy: CachePolicy,
        unit: std::num::NonZeroU64,
    ) -> io::Result<impl FnMut(&K) -> io::Result<Option<crate::BinaryValue>> + '_> {
        self.lookup_with(policy, move |session, key| session.get_binary(key, unit))
    }
}

#[test]
fn overlap_requires_both_results() {
    for sync_ok in [false, true] {
        for replay_ok in [false, true] {
            let result = join_recovery(
                || {
                    sync_ok
                        .then_some(())
                        .ok_or_else(|| io::Error::other("sync failed"))
                },
                || {
                    replay_ok
                        .then_some(42)
                        .ok_or_else(|| io::Error::other("decode failed"))
                },
            );
            match result {
                Ok(v) => assert!(sync_ok && replay_ok && v == 42),
                Err(e) => {
                    assert_eq!(e.to_string().contains("sync failed"), !sync_ok);
                    assert_eq!(e.to_string().contains("decode failed"), !replay_ok);
                }
            }
        }
    }
    assert!(join_recovery(|| panic!("worker"), || Ok(())).is_err());
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn preencoded_atomic_rotation_and_bounds() -> io::Result<()> {
    isolated_reopens(
        "preencoded_atomic_rotation_and_bounds",
        check_preencoded_atomic_rotation_and_bounds,
    )
}

#[cfg(all(test, feature = "postcard"))]
fn check_preencoded_atomic_rotation_and_bounds() -> io::Result<()> {
    type Db = RedoTree<u64, u64, crate::Postcard>;
    let dir = tempfile::tempdir()?;
    let limits = RedoLimits {
        keys: 1,
        bytes: 512,
    };
    let open = || Db::open_bounded(dir.path(), 11, limits);
    let mut db = open()?;
    assert!(Db::encode_atomic(vec![], limits).is_err());
    let second = Db::encode_atomic(vec![(1, 20)], limits)?;
    let third = Db::encode_atomic(vec![(2, 30)], limits)?;
    let over = Db::encode_atomic(vec![(1, 0), (2, 0)], RedoLimits { keys: 2, ..limits })?;
    db.put_atomic(vec![(1, 10)])?;
    db.put_encoded(second)?;
    assert!(db.put_encoded(over).is_err());
    db.put_encoded(third)?;
    drop(db);
    let db = open()?;
    let mut get = db.lookup(CachePolicy::Disabled)?;
    assert_eq!(get(&1)?, Some(20));
    assert_eq!(get(&2)?, Some(30));
    Ok(())
}
