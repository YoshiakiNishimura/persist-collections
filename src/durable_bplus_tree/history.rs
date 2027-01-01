//! Ephemeral demand, durable data. A live transaction pins its starting arena
//! and signals writers to publish an indexed sidecar with each manifest.
//! A compacted root bridges to the pinned arena with an empty delta.
use super::*;
mod adaptive;
pub use adaptive::{AdaptiveHistoryGc, HistoryDecision, HistorySample};
use std::collections::{BTreeMap, BTreeSet};

/// Placement of a whole publication's history when readers are pinned.
/// Inline entries require PCDELTA2 support from every reader. Larger or
/// multi-block changes fall back to sidecars. This is not a disk quota.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum HistoryPlacement {
    /// Keep PCDELTA1 compatibility.
    #[default]
    Sidecar,
    /// Bound encoded payload plus index by `limit` and the absolute end
    /// including the footer by `ceiling` in bytes within the current arena.
    Inline {
        limit: std::num::NonZeroUsize,
        ceiling: u64,
    },
}

impl From<Option<std::num::NonZeroUsize>> for HistoryPlacement {
    fn from(value: Option<std::num::NonZeroUsize>) -> Self {
        match value {
            Some(limit) => Self::Inline {
                limit,
                ceiling: u64::MAX,
            },
            None => Self::Sidecar,
        }
    }
}

impl HistoryPlacement {
    pub(super) fn bounds(self) -> Option<(std::num::NonZeroUsize, u64)> {
        match self {
            Self::Sidecar => None,
            Self::Inline { limit, ceiling } => Some((limit, ceiling)),
        }
    }
}

const MAGIC: &[u8; 8] = b"PCDELTA1";
const INLINE_MAGIC: &[u8; 8] = b"PCDELTA2";
const FOOTER: usize = 52;
const BLOCK_KEYS: usize = 32;

#[derive(Debug, PartialEq, Eq)]
enum HistoryFile {
    Pin,
    Delta,
}

impl HistoryFile {
    fn parse(name: &[u8]) -> Option<(Self, u64)> {
        // Match the common suffix first. The decimal parser rejects
        // extra separators, so no forward search for the first dot is needed.
        if let Some(id) = name.strip_suffix(b".delta") {
            return Some((Self::Delta, history_id(id)?));
        }
        Some((Self::Pin, history_id(name.strip_suffix(b".pin")?)?))
    }

    // At most 20 decimal digits, followed by the longer of the two suffixes.
    fn name(self, mut generation: u64, buf: &mut [u8; 26]) -> &str {
        let suffix: &[u8] = match self {
            Self::Pin => b".pin",
            Self::Delta => b".delta",
        };
        let mut start = buf.len() - suffix.len();
        buf[start..].copy_from_slice(suffix);
        loop {
            let (q, digit) =
                persist_collections_proof_kernel::replica::generation_digit(generation);
            start -= 1;
            buf[start] = digit;
            if q == 0 {
                break;
            }
            generation = q;
        }
        std::str::from_utf8(&buf[start..]).expect("ASCII digits and history suffix")
    }
}

// Pin creation and pin-file removal are mutually exclusive under anchor.lock.
// The caller holds the shared anchor from generation validation through capture.
pub(super) fn subscribe_locked(
    dir: &Path,
    generation: u64,
    _anchor: &File,
) -> io::Result<(File, File)> {
    let path = dir.join("history");
    fs::create_dir_all(&path)?;
    let pin = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(path.join(HistoryFile::Pin.name(generation, &mut [0; 26])))?;
    pin.lock_shared()?;
    let f = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(dir.join("history.lock"))?;
    f.lock_shared()?;
    Ok((f, pin))
}

#[derive(Serialize, Deserialize)]
struct Block<K> {
    lo: K,
    hi: K,
    offset: u64,
    len: u64,
    crc: u32,
}

// Own the reader so a cached position cannot be invalidated between blocks.
struct BlockReader<R> {
    side: R,
    position: Option<u64>,
    buf: Vec<u8>,
}

impl<R: Read + Seek> BlockReader<R> {
    // Read nearby selected blocks together. Never retry a checksum failure.
    fn grouped<'a, K: 'a>(
        &mut self,
        blocks: impl Iterator<Item = &'a Block<K>>,
        mut visit: impl FnMut(&Block<K>, &[u8]) -> io::Result<()>,
    ) -> io::Result<()> {
        let mut blocks = blocks.peekable();
        let mut run = Vec::new();
        while let Some(first) = blocks.next() {
            run.clear();
            run.push(first);
            let mut size = first.len;
            while let Some(next) = blocks.next_if(|b| {
                // Charge each skipped gap to the following selected block:
                // at most 2x the requested bytes, and 16 KiB total.
                let Some(offset) = b.offset.checked_sub(first.offset) else {
                    return false;
                };
                offset
                    .checked_sub(size)
                    .is_some_and(|gap| gap <= b.len.min(4096))
                    && offset.checked_add(b.len).is_some_and(|n| n <= 16384)
            }) {
                run.push(next);
                size = (next.offset - first.offset) + next.len;
            }
            if run.len() == 1 {
                visit(first, self.payload(first)?)?;
                continue;
            }
            self.buf.resize(size as usize, 0);
            if self.position.take() != Some(first.offset) {
                self.side.seek(SeekFrom::Start(first.offset))?;
            }
            if self.side.read_exact(&mut self.buf).is_err() {
                for b in &run {
                    visit(b, self.payload(b)?)?;
                }
                continue;
            }
            for b in &run {
                let start = (b.offset - first.offset) as usize;
                let part = &self.buf[start..start + b.len as usize];
                if crc32(part) != b.crc {
                    return Err(invalid("history block checksum"));
                }
                visit(b, part)?;
            }
            self.position = first.offset.checked_add(size);
        }
        Ok(())
    }

    fn payload<K>(&mut self, block: &Block<K>) -> io::Result<&[u8]> {
        // Invalidate before fallible I/O. A retry must seek after any failure.
        if self.position.take() != Some(block.offset) {
            self.side.seek(SeekFrom::Start(block.offset))?;
        }
        self.buf.clear();
        (&mut self.side)
            .take(block.len)
            .read_to_end(&mut self.buf)?;
        if self.buf.len() as u64 != block.len || crc32(&self.buf) != block.crc {
            return Err(invalid("history block checksum"));
        }
        self.position = block.offset.checked_add(block.len);
        Ok(&self.buf)
    }
}

#[test]
fn history_block_reader_seeks_once_per_run_and_retries_after_error() -> io::Result<()> {
    struct Counted(io::Cursor<Vec<u8>>, usize);
    impl Read for Counted {
        fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
            self.0.read(out)
        }
    }
    impl Seek for Counted {
        fn seek(&mut self, pos: SeekFrom) -> io::Result<u64> {
            self.1 += 1;
            self.0.seek(pos)
        }
    }
    let data: Vec<_> = (0u8..96).collect();
    let mut reader = BlockReader {
        side: Counted(io::Cursor::new(data.clone()), 0),
        position: None,
        buf: vec![255; 128],
    };
    let block = |a: usize, b: usize| Block {
        lo: (),
        hi: (),
        offset: a as u64,
        len: (b - a) as u64,
        crc: crc32(&data[a..b]),
    };
    for (a, b) in [(0, 32), (32, 40), (64, 72), (72, 88)] {
        assert_eq!(reader.payload(&block(a, b))?, &data[a..b]);
    }
    assert_eq!(reader.side.1, 2);
    let mut bad = block(88, 96);
    bad.crc ^= 1;
    assert!(reader.payload(&bad).is_err());
    assert_eq!(reader.position, None);
    assert_eq!(reader.payload(&block(88, 96))?, &data[88..]);
    assert_eq!(reader.side.1, 3);
    assert!(reader.payload(&Block { offset: 96, ..bad }).is_err());
    assert_eq!(reader.position, None);
    Ok(())
}

// Check the entire directory before skipping any payloads. Every key
// contributes at least one length-prefixed record to its block.
fn validate_directory<K: Ord>(blocks: &[Block<K>], index_at: u64) -> io::Result<()> {
    let mut end = 0u64;
    let mut previous = None;
    for block in blocks {
        if block.offset != end
            || block.len < 8
            || block.lo > block.hi
            || previous.is_some_and(|hi| hi >= &block.lo)
        {
            return Err(invalid("invalid history block"));
        }
        end = end
            .checked_add(block.len)
            .ok_or_else(|| invalid("history offset overflow"))?;
        previous = Some(&block.hi);
    }
    if end != index_at {
        return Err(invalid("history directory does not cover payload"));
    }
    Ok(())
}

#[test]
fn history_directory_rejects_gaps_overlaps_and_bad_fences() {
    let block = |lo: u64, hi, offset, len| Block {
        lo,
        hi,
        offset,
        len,
        crc: 0,
    };
    assert!(validate_directory::<u64>(&[], 0).is_ok());
    assert!(validate_directory::<u64>(&[], 1).is_err());
    assert!(validate_directory(&[block(1, 3, 0, 8), block(4, 4, 8, 12)], 20).is_ok());
    for bad in [
        block(3, 4, 8, 12),
        block(4, 3, 8, 12),
        block(4, 5, 9, 11),
        block(4, 5, 7, 13),
        block(4, 5, 8, 11),
        block(4, 5, 8, 13),
        block(4, 5, 8, u64::MAX),
    ] {
        assert!(validate_directory(&[block(1, 3, 0, 8), bad], 20).is_err());
    }
    for len in 0..8 {
        assert!(validate_directory(&[block(1, 1, 0, len)], len).is_err());
    }
}

struct Pending<K> {
    inline: Option<(std::num::NonZeroUsize, u64)>,
    header: Vec<u8>,
    rows: BTreeMap<K, Vec<u8>>,
    path: PathBuf,
    base: u64,
}
pub(super) struct Journal<K>(Option<Pending<K>>);
impl<K: Ord + Clone + Serialize> Journal<K> {
    pub(super) fn start(dir: &Path, base: &State<K>) -> io::Result<Self> {
        let f = match OpenOptions::new()
            .read(true)
            .write(true)
            .open(dir.join("history.lock"))
        {
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Self(None)),
            x => x?,
        };
        match f.try_lock() {
            Ok(()) => Ok(Self(None)),
            Err(fs::TryLockError::Error(e)) => Err(e),
            Err(fs::TryLockError::WouldBlock) => {
                let mut b = Vec::new();
                b.extend(base.generation.to_le_bytes());
                b.extend(base.arena.to_le_bytes());
                b.extend(base.manifest.to_le_bytes());
                Ok(Self(Some(Pending {
                    inline: None,
                    header: b,
                    rows: BTreeMap::new(),
                    path: dir.join("history"),
                    base: base.generation,
                })))
            }
        }
    }
    pub(super) fn record<V: Serialize, F: SnapshotFormat>(
        &mut self,
        key: &K,
        old: Option<&V>,
        new: Option<&V>,
    ) -> io::Result<()> {
        if let Some(pending) = &mut self.0 {
            let b = pending.rows.entry(key.clone()).or_default();
            let at = b.len();
            b.extend([0; 8]);
            F::encode(&mut *b, &(key, old, new))?;
            let n = (b.len() - at - 8) as u64;
            b[at..at + 8].copy_from_slice(&n.to_le_bytes());
        }
        Ok(())
    }
    pub(super) fn lookup<V, F>(
        &mut self,
        pages: &PageWriter<F>,
        root: &Option<Link<K>>,
        key: &K,
        new: Option<&V>,
    ) -> io::Result<()>
    where
        K: Clone + Ord + Serialize + DeserializeOwned,
        V: Serialize + DeserializeOwned,
        F: SnapshotFormat,
    {
        if self.0.is_some() {
            let old: Option<V> = tree_get(&mut pages.reader()?, root.clone(), key)?;
            self.record::<V, F>(key, old.as_ref(), new)?;
        }
        Ok(())
    }
    pub(super) fn inline_limit(&mut self, limit: Option<(std::num::NonZeroUsize, u64)>) {
        if let Some(p) = &mut self.0 {
            p.inline = limit;
        }
    }

    // Keep the existing block and index codec. Only small single-block
    // changes can share the arena barrier. Bridges always use a sidecar.
    fn inline_bytes<F: SnapshotFormat>(p: &Pending<K>, tail: u64) -> io::Result<Option<Vec<u8>>> {
        let Some((limit, ceiling)) = p.inline else {
            return Ok(None);
        };
        let Some(room) = ceiling
            .checked_sub(tail)
            .and_then(|n| n.checked_sub(FOOTER as u64))
        else {
            return Ok(None);
        };
        let limit = limit.get().min(usize::try_from(room).unwrap_or(usize::MAX));
        let Some((lo, _)) = p.rows.first_key_value() else {
            return Ok(None);
        };
        if p.rows.len() > BLOCK_KEYS {
            return Ok(None);
        }
        let hi = p.rows.last_key_value().unwrap().0;
        let mut payload = Vec::new();
        for bytes in p.rows.values() {
            if bytes.len() > limit - payload.len() {
                return Ok(None);
            }
            payload.extend_from_slice(bytes);
        }
        let block = Block {
            lo,
            hi,
            offset: 0,
            len: payload.len() as u64,
            crc: crc32(&payload),
        };
        let mut index = Vec::new();
        F::encode(&mut index, &(p.base, vec![block]))?;
        if index.len() > limit - payload.len() {
            return Ok(None);
        }
        payload.extend_from_slice(&index);
        let mut header = p.header.clone();
        header.extend((index.len() as u64).to_le_bytes());
        header.extend(crc32(&index).to_le_bytes());
        let total = (payload.len() as u64)
            .checked_add(FOOTER as u64)
            .ok_or_else(|| invalid("inline size"))?;
        header.extend(total.to_le_bytes());
        header.extend(crc32(&header).to_le_bytes());
        header.extend(INLINE_MAGIC);
        payload.extend(header);
        Ok(Some(payload))
    }

    pub(super) fn finish<F: SnapshotFormat>(self, pages: &mut PageWriter<F>) -> io::Result<()> {
        if let Some(p) = self.0 {
            if let Some(bytes) = Self::inline_bytes::<F>(&p, pages.tail)? {
                let end = pages
                    .tail
                    .checked_add(bytes.len() as u64)
                    .ok_or_else(|| invalid("inline tail overflow"))?;
                pages.file.seek(SeekFrom::Start(pages.tail))?;
                pages.file.write_all(&bytes)?;
                pages.tail = end;
                return Ok(());
            }
            let mut b = p.header;
            // This file becomes reachable only after the root is synced. An
            // unsuccessful attempt can be replaced at the same base generation.
            let mut tmp = tempfile::Builder::new()
                .prefix("stage-")
                .suffix(".delta.tmp")
                .tempfile_in(&p.path)?;
            let mut blocks = Vec::new();
            let mut rows = p.rows.into_iter().peekable();
            let mut offset = 0u64;
            while let Some((first, _)) = rows.peek() {
                let lo = first.clone();
                let mut hi = lo.clone();
                let mut buf = Vec::new();
                for (key, bytes) in rows.by_ref().take(BLOCK_KEYS) {
                    hi = key;
                    buf.extend(bytes);
                }
                let len = buf.len() as u64;
                blocks.push(Block {
                    lo,
                    hi,
                    offset,
                    len,
                    crc: crc32(&buf),
                });
                tmp.write_all(&buf)?;
                offset = offset
                    .checked_add(len)
                    .ok_or_else(|| invalid("history offset overflow"))?;
            }
            let mut index = Vec::new();
            F::encode(&mut index, &(p.base, blocks))?;
            tmp.write_all(&index)?;
            tmp.as_file().sync_all()?;
            tmp.persist(p.path.join(HistoryFile::Delta.name(p.base, &mut [0; 26])))
                .map_err(|e| e.error)?;
            sync_directory(&p.path)?;
            if let Some(parent) = p.path.parent() {
                sync_directory(parent)?;
            }
            b.extend((index.len() as u64).to_le_bytes());
            b.extend(crc32(&index).to_le_bytes());
            let size = b.len() as u64 + 20;
            b.extend(size.to_le_bytes());
            b.extend(crc32(&b).to_le_bytes());
            b.extend(MAGIC);
            pages.file.seek(SeekFrom::Start(pages.tail))?;
            pages.file.write_all(&b)?;
            pages.tail = pages
                .tail
                .checked_add(size)
                .ok_or_else(|| invalid("history offset overflow"))?;
        }
        Ok(())
    }
}

// Size is fixed by PCDELTA1. Fetch the contiguous footer in one pass
// instead of seeking back after reading the overlapping trailer.
#[cfg(test)]
fn read_delta(file: &mut (impl Read + Seek), end: u64) -> io::Result<[u8; 32]> {
    read_footer(file, end).map(|(header, _)| header)
}

fn read_footer(file: &mut (impl Read + Seek), end: u64) -> io::Result<([u8; 32], Option<u64>)> {
    let err = || invalid("missing or corrupt change history");
    let start = end.checked_sub(FOOTER as u64).ok_or_else(err)?;
    file.seek(SeekFrom::Start(start))?;
    let mut bytes = [0; FOOTER];
    file.read_exact(&mut bytes)?;
    let span = read_u64(&bytes[32..40]);
    let inline = if &bytes[44..] == INLINE_MAGIC && span > FOOTER as u64 {
        let first = end.checked_sub(span).ok_or_else(err)?;
        if first <= read_u64(&bytes[12..20]) || read_u64(&bytes[20..28]) >= start - first {
            return Err(err());
        }
        Some(first)
    } else if &bytes[44..] == MAGIC && span == FOOTER as u64 {
        None
    } else {
        return Err(err());
    };
    if crc32(&bytes[..40]) != read_u32(&bytes[40..44]) {
        return Err(err());
    }
    Ok((
        bytes[..32].try_into().expect("fixed-size history header"),
        inline,
    ))
}

#[test]
fn history_footer_checks_boundaries_and_each_bit() -> io::Result<()> {
    use std::io::Cursor;
    let header = std::array::from_fn::<_, 32, _>(|i| i as u8);
    let mut footer = header.to_vec();
    footer.extend((FOOTER as u64).to_le_bytes());
    footer.extend(crc32(&footer).to_le_bytes());
    footer.extend(MAGIC);
    let mut arena = vec![7; 13];
    arena.extend_from_slice(&footer);
    let end = arena.len() as u64;
    arena.extend([8; 17]);
    assert_eq!(read_delta(&mut Cursor::new(arena), end)?, header);
    for n in 0..FOOTER {
        assert_eq!(
            read_delta(&mut Cursor::new(&footer), n as u64)
                .unwrap_err()
                .kind(),
            io::ErrorKind::InvalidData
        );
        assert_eq!(
            read_delta(&mut Cursor::new(&footer[..n]), FOOTER as u64)
                .unwrap_err()
                .kind(),
            io::ErrorKind::UnexpectedEof
        );
    }
    for bit in 0..FOOTER * 8 {
        let mut damaged = footer.clone();
        damaged[bit / 8] ^= 1 << (bit % 8);
        assert_eq!(
            read_delta(&mut Cursor::new(damaged), FOOTER as u64)
                .unwrap_err()
                .kind(),
            io::ErrorKind::InvalidData
        );
    }
    Ok(())
}

// The validator and tracer follow exactly the same checksummed chain.
// No payload decoding is needed to mark a segment.
fn walk<K>(
    dir: &Path,
    state: &State<K>,
    stop: u64,
    mut visit: impl FnMut(u64, bool, &[u8], Option<(&File, u64, u64)>) -> io::Result<()>,
) -> io::Result<(u32, u64)> {
    if stop > state.generation {
        return Err(invalid("history generation regressed"));
    }
    if stop == state.generation {
        return Ok((state.arena, state.manifest));
    }
    let mut arena = state.arena;
    let mut end = state.manifest;
    let mut generation = state.generation;
    let mut file = File::open(page_path(dir, arena))?;
    while generation > stop {
        let (bytes, inline) = read_footer(&mut file, end)?;
        let prev = read_u64(&bytes[..8]);
        let source = read_u32(&bytes[8..12]);
        let address = read_u64(&bytes[12..20]);
        let bridge = source != arena;
        if !persist_collections_proof_kernel::history_gc::link_valid(
            generation, stop, prev, source, arena, address, end,
        ) {
            return Err(invalid("invalid history link"));
        }
        if bridge && inline.is_some() {
            return Err(invalid("inline history bridge"));
        }
        visit(
            prev,
            bridge,
            &bytes,
            inline.map(|start| (&file, start, end - FOOTER as u64)),
        )?;
        generation = prev;
        arena = source;
        end = address;
        if bridge && generation > stop {
            file = File::open(page_path(dir, arena))?;
        }
    }
    Ok((arena, end))
}

fn split_record(data: &[u8]) -> io::Result<(&[u8], &[u8])> {
    let bad = || invalid("invalid delta length");
    let (header, body) = data.split_at_checked(8).ok_or_else(bad)?;
    let n = usize::try_from(read_u64(header)).map_err(|_| bad())?;
    body.split_at_checked(n).ok_or_else(bad)
}

#[test]
fn history_record_framing_rejects_short_lengths_and_makes_progress() -> io::Result<()> {
    for len in [0usize, 1, 7, 8, 255, 256, 65536] {
        let mut bytes = (len as u64).to_le_bytes().to_vec();
        bytes.resize(8 + len, 42);
        for cut in [0, 1, 7, bytes.len() - 1] {
            assert_eq!(
                split_record(&bytes[..cut]).unwrap_err().kind(),
                io::ErrorKind::InvalidData
            );
        }
        bytes.extend(0u64.to_le_bytes());
        let (payload, rest) = split_record(&bytes)?;
        assert_eq!(payload, &bytes[8..8 + len]);
        assert_eq!(rest.len(), 8);
        assert_eq!(split_record(rest)?, (&[][..], &[][..]));
    }
    assert_eq!(
        split_record(&u64::MAX.to_le_bytes()).unwrap_err().kind(),
        io::ErrorKind::InvalidData
    );
    Ok(())
}

// Directory validation guarantees strictly disjoint blocks. Within a
// selected block the writer emits all changes for one key together.
fn fold_block<K, V, F>(
    block: &Block<K>,
    mut data: &[u8],
    mut emit: impl FnMut(K, Option<V>, Option<V>),
) -> io::Result<()>
where
    K: Ord + DeserializeOwned,
    V: DeserializeOwned,
    F: SnapshotFormat,
{
    let mut pending: Option<(K, Option<V>, Option<V>)> = None;
    while !data.is_empty() {
        let (record, rest) = split_record(data)?;
        data = rest;
        let (key, old, new): (K, Option<V>, Option<V>) = F::decode_slice(record)?;
        if let Some((prior, first, last)) = pending.take() {
            match key.cmp(&prior) {
                std::cmp::Ordering::Less => return Err(invalid("unordered history records")),
                std::cmp::Ordering::Equal => {
                    pending = Some((prior, first, new));
                    continue;
                }
                std::cmp::Ordering::Greater => emit(prior, first, last),
            }
        } else if key != block.lo {
            return Err(invalid("history lower fence mismatch"));
        }
        if key > block.hi {
            return Err(invalid("history record above upper fence"));
        }
        pending = Some((key, old, new));
    }
    let (key, first, last) = pending.ok_or_else(|| invalid("empty history block"))?;
    if key != block.hi {
        return Err(invalid("history upper fence mismatch"));
    }
    emit(key, first, last);
    Ok(())
}

// Merge by lower bound without copying keys. Ties and overlaps are safe:
// the directory cursor consumes each selected block exactly once.
fn mixed_ranges<'a, K: Ord>(
    points: &'a BTreeSet<K>,
    intervals: &'a [(&'a K, &'a K)],
) -> impl Iterator<Item = (&'a K, &'a K)> {
    let mut keys = points.iter().peekable();
    let mut ranges = intervals.iter().copied().peekable();
    std::iter::from_fn(move || match (keys.peek(), ranges.peek()) {
        (Some(k), Some((lo, _))) if k > lo => ranges.next(),
        (Some(_), _) => keys.next().map(|k| (k, k)),
        (None, _) => ranges.next(),
    })
}

// Keys arrive in nondecreasing order within a validated generation.
// A point is a closed singleton. Nested ranges need only sorted starts.
fn mixed_probe<'a, K: Ord>(
    points: &'a BTreeSet<K>,
    intervals: &'a [(&'a K, &'a K)],
) -> impl FnMut(&K) -> bool + 'a {
    let mut ranges = mixed_ranges(points, intervals);
    let mut current = ranges.next();
    move |key| {
        while current.is_some_and(|(_, hi)| hi < key) {
            current = ranges.next();
        }
        current.is_some_and(|(lo, _)| lo <= key)
    }
}

// Dense probes share one forward pass through the validated directory.
// Only lower bounds must be ordered: a long range can hide expired points
// until it expires itself, but it already covers each intervening block.
fn dense_blocks<'a, K: Ord>(
    blocks: &'a [Block<K>],
    ranges: impl Iterator<Item = (&'a K, &'a K)> + 'a,
) -> impl Iterator<Item = &'a Block<K>> {
    let mut rest = ranges.peekable();
    blocks.iter().filter(move |block| {
        while rest.next_if(|(_, hi)| *hi < &block.lo).is_some() {}
        rest.peek().is_some_and(|(lo, _)| *lo <= &block.hi)
    })
}

// Only called after validating strict separation of block fences.
fn range_blocks<'a, K: Ord>(
    mut rest: &'a [Block<K>],
    intervals: impl Iterator<Item = (&'a K, &'a K)>,
) -> impl Iterator<Item = &'a Block<K>> {
    intervals.flat_map(move |(lo, hi)| {
        let tail = &rest[rest.partition_point(|b| &b.hi < lo)..];
        let (matches, remaining) = tail.split_at(tail.partition_point(|b| &b.lo <= hi));
        // visit checks all intervals, including later ones in the same block.
        rest = remaining;
        matches
    })
}

fn sparse_blocks<'a, K: Ord>(
    mut rest: &'a [Block<K>],
    points: &'a BTreeSet<K>,
) -> impl Iterator<Item = &'a Block<K>> {
    points.iter().filter_map(move |key| {
        let start = rest.partition_point(|b| &b.hi < key);
        rest = &rest[start..];
        let (block, tail) = rest.split_first()?;
        if key < &block.lo {
            // A later key can still fall inside this block.
            return None;
        }
        // fold_block checks all queried keys in the block in one pass.
        rest = tail;
        Some(block)
    })
}

pub(super) fn validate<K, V, F>(
    tree: &DurableBPlusTree<K, V, F>,
    base: &State<K>,
    points: &BTreeSet<K>,
    ranges: &[(K, K)],
) -> io::Result<()>
where
    K: Ord + DeserializeOwned,
    V: Eq + DeserializeOwned,
    F: SnapshotFormat,
{
    // Union overlapping scan intervals once. Membership then needs one
    // predecessor lookup even for a transaction with many range reads.
    let mut sorted: Vec<_> = ranges.iter().collect();
    sorted.sort_unstable();
    let mut intervals: Vec<(&K, &K)> = Vec::new();
    for (lo, hi) in sorted {
        if let Some((_, last)) = intervals.last_mut()
            && lo <= *last
        {
            *last = (*last).max(hi);
        } else {
            intervals.push((lo, hi));
        }
    }
    // Reuse storage only within one validation. Avoid the extra directory
    // descriptor when the snapshot is at most one generation behind.
    let mut scratch = Vec::new();
    let history = tree.directory.join("history");
    #[cfg(target_os = "linux")]
    let directory = if tree.state.generation.saturating_sub(base.generation) > 1 {
        File::open(&history).ok()
    } else {
        None
    };
    let mut direct_conflict = false;
    let mut net = BTreeMap::<K, (Option<V>, Option<V>)>::new();
    let (arena, end) = walk(
        &tree.directory,
        &tree.state,
        base.generation,
        |prev, bridge, bytes, inline| {
            let (mut side, offset, limit) = if let Some((file, start, end)) = inline {
                (file.try_clone()?, start, end)
            } else {
                let mut buf = [0; 26];
                let name = HistoryFile::Delta.name(prev, &mut buf);
                #[cfg(target_os = "linux")]
                let side = if let Some(dir) = &directory {
                    use rustix::fs::{Mode, OFlags, openat};
                    File::from(openat(
                        dir,
                        name,
                        OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW,
                        Mode::empty(),
                    )?)
                } else {
                    File::open(history.join(name))?
                };
                #[cfg(not(target_os = "linux"))]
                let side = File::open(history.join(name))?;
                let len = side.metadata()?.len();
                (side, 0, len)
            };
            let index_len = read_u64(&bytes[20..28]);
            let index_at = limit
                .checked_sub(index_len)
                .ok_or_else(|| invalid("short history index"))?;
            // The exclusive anchor keeps this sidecar immutable. Avoid the
            // EOF probe for small indexes, but never allocate an arbitrary
            // footer-supplied length up front. BlockReader starts unpositioned.
            let mut index = std::mem::take(&mut scratch);
            index.clear();
            if index_len <= 64 * 1024 {
                index.resize(index_len as usize, 0);
                #[cfg(unix)]
                std::os::unix::fs::FileExt::read_exact_at(&side, &mut index, index_at)?;
                #[cfg(not(unix))]
                {
                    side.seek(SeekFrom::Start(index_at))?;
                    side.read_exact(&mut index)?;
                }
            } else {
                side.seek(SeekFrom::Start(index_at))?;
                (&mut side).take(index_len).read_to_end(&mut index)?;
                if index.len() as u64 != index_len {
                    return Err(invalid("short history index"));
                }
            }
            if crc32(&index) != read_u32(&bytes[28..32]) {
                return Err(invalid("history index checksum"));
            }
            let (id, mut blocks): (u64, Vec<Block<K>>) = F::decode_slice(index.as_slice())?;
            if id != prev || (bridge && !blocks.is_empty()) {
                return Err(invalid("history index generation"));
            }

            validate_directory(
                &blocks,
                index_at
                    .checked_sub(offset)
                    .ok_or_else(|| invalid("inline history bounds"))?,
            )?;
            if inline.is_some() {
                if blocks.len() != 1 {
                    return Err(invalid("inline history block count"));
                }
                blocks[0].offset = offset;
            }
            let mut reader = BlockReader {
                side,
                position: None,
                buf: index,
            };

            // Traverse generations backwards but replay repeated writes within
            // each generation forwards to retain the first before and last after.
            // Every plan visits disjoint blocks in increasing order, and
            // fold_block rejects descending keys. Drop only points strictly
            // below the current key. Restart at each generation; for large
            // read sets against tiny deltas keep logarithmic probes.
            let mut mixed = (!points.is_empty()
                && !intervals.is_empty()
                && points.len().saturating_add(intervals.len()) <= blocks.len())
            .then(|| mixed_probe(points, &intervals));
            let mut cursor = (points.len() > 1 && points.len() <= blocks.len())
                .then(|| points.iter().peekable());
            // Merged intervals are ordered and disjoint. Retain the first
            // interval whose inclusive upper bound can still match.
            let mut remaining = (intervals.len() > 1 && intervals.len() <= blocks.len())
                .then_some(intervals.as_slice());
            let mut visit = |block: &Block<K>, bytes: &[u8]| -> io::Result<()> {
                fold_block::<K, V, F>(block, bytes, |k, old, new| {
                    let selected = if let Some(probe) = &mut mixed {
                        probe(&k)
                    } else {
                        let covered = if let Some(rest) = &mut remaining {
                            while rest.first().is_some_and(|(_, hi)| *hi < &k) {
                                *rest = &rest[1..];
                            }
                            rest.first().is_some_and(|(lo, _)| *lo <= &k)
                        } else {
                            let n = intervals.partition_point(|(lo, _)| *lo <= &k);
                            n > 0 && &k <= intervals[n - 1].1
                        };
                        let point = if let Some(iter) = &mut cursor {
                            while iter.next_if(|p| *p < &k).is_some() {}
                            iter.peek().is_some_and(|p| *p == &k)
                        } else {
                            points.contains(&k)
                        };
                        point || covered
                    };
                    if selected {
                        // fold_block emits each key once across disjoint blocks.
                        // At the pinned base no older change can cancel a
                        // first-seen key. Still validate all remaining bytes.
                        if prev == base.generation {
                            if let Some(entry) = net.get_mut(&k) {
                                entry.0 = old;
                            } else {
                                direct_conflict |= old != new;
                            }
                        } else {
                            net.entry(k).or_insert((None, new)).0 = old;
                        }
                    }
                })
            };
            // The directory is validated before either plan. For sparse
            // points or ranges, search the remaining suffix in ascending order.
            let probes = blocks.len().checked_ilog2().map_or(1, |n| n as usize + 1);
            if intervals.is_empty() && (points.len() == 1 || points.len() <= blocks.len() / probes)
            {
                for block in sparse_blocks(&blocks, points) {
                    visit(block, reader.payload(block)?)?;
                }
            } else if points.is_empty()
                && (intervals.len() == 1 || intervals.len() <= blocks.len() / (2 * probes))
            {
                for block in range_blocks(&blocks, intervals.iter().copied()) {
                    visit(block, reader.payload(block)?)?;
                }
            } else if !intervals.is_empty()
                && points.len().saturating_add(intervals.len()) <= blocks.len() / (2 * probes)
            {
                for block in range_blocks(&blocks, mixed_ranges(points, &intervals)) {
                    visit(block, reader.payload(block)?)?;
                }
            } else if points.len().saturating_add(intervals.len()) <= blocks.len() {
                reader.grouped(
                    dense_blocks(&blocks, mixed_ranges(points, &intervals)),
                    visit,
                )?;
            } else {
                for block in &blocks {
                    let n = intervals.partition_point(|(lo, _)| *lo <= &block.hi);
                    if n > 0 && *intervals[n - 1].1 >= block.lo
                        || points.range(&block.lo..=&block.hi).next().is_some()
                    {
                        visit(block, reader.payload(block)?)?;
                    }
                }
            }
            // Never carry a file cursor or a large transient payload forward.
            if reader.buf.capacity() <= 64 * 1024 {
                scratch = reader.buf;
            }
            Ok(())
        },
    )?;
    if arena != base.arena || end != base.manifest {
        return Err(invalid("history does not reach snapshot"));
    }
    if direct_conflict || net.values().any(|(a, b)| a != b) {
        return Err(io::Error::new(
            io::ErrorKind::WouldBlock,
            "history conflict",
        ));
    }
    Ok(())
}

/// A policy can retain extra files, never override an active snapshot.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub enum HistoryGcPolicy {
    /// Remove every eligible segment in one sweep.
    #[default]
    Eager,
    /// Also retain segments based in the most recent N generations.
    KeepRecent(u64),
    /// Oldest first. Bounds deletions, not directory traversal or lock duration.
    Incremental { max_files: u64 },
}

impl HistoryGcPolicy {
    fn retention(self) -> persist_collections_proof_kernel::history_gc::Retention {
        use persist_collections_proof_kernel::history_gc::Retention;
        match self {
            Self::Eager => Retention::Eager,
            Self::KeepRecent(n) => Retention::KeepRecent(n),
            Self::Incremental { max_files } => Retention::Incremental(max_files),
        }
    }

    fn from_retention(policy: &persist_collections_proof_kernel::history_gc::Retention) -> Self {
        use persist_collections_proof_kernel::history_gc::Retention;
        match *policy {
            Retention::Eager => Self::Eager,
            Retention::KeepRecent(n) => Self::KeepRecent(n),
            Retention::Incremental(max_files) => Self::Incremental { max_files },
        }
    }
}

/// How to determine which history files are live, independently of retention.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub enum HistoryGcStrategy {
    #[default]
    Watermark,
    /// Recompute where reference counts become positive and cross-check
    /// the scan minimum. No sorted index is required for zero tests.
    ReferenceCounting,
    /// Follow published links backwards before sweeping unmarked files.
    MarkAndSweep,
}

fn record_link(
    gaps: &mut Vec<u64>,
    upper: u64,
    lower: u64,
    reserve: impl FnOnce(&mut Vec<u64>) -> bool,
) -> io::Result<()> {
    use persist_collections_proof_kernel::history_gc as kernel;
    let ready = kernel::mark_gap(upper, lower).is_none() || reserve(gaps);
    if kernel::try_record_gap(gaps, upper, lower, ready) {
        Ok(())
    } else {
        Err(io::ErrorKind::OutOfMemory.into())
    }
}

// Only construct from a completed checked walk. Each link skips at most
// one generation, so contiguous histories need no mark vector allocation.
struct TraceMarks {
    stop: u64,
    current: u64,
    // Ascending gap_key values, never raw generation IDs.
    gaps: Vec<u64>,
}

impl TraceMarks {
    fn contains(&self, generation: u64) -> bool {
        persist_collections_proof_kernel::history_gc::trace_contains(
            self.stop,
            self.current,
            &self.gaps,
            generation,
        )
    }
}

enum Protection {
    Boundary(Option<u64>),
    Marks(TraceMarks),
}
impl Protection {
    fn removable(&self, generation: Option<u64>, cutoff: u64, current: u64, no_pins: bool) -> bool {
        use persist_collections_proof_kernel::history_gc as kernel;
        let live = match self {
            Self::Boundary(oldest) => generation.is_some_and(|g| oldest.is_some_and(|b| g >= b)),
            Self::Marks(marks) => generation.is_some_and(|g| marks.contains(g)),
        };
        kernel::removable(generation, live, cutoff, current, no_pins)
    }
}

// The anchor excludes cooperating directory mutations until the sweep
// finishes. Borrow names only until the next directory read.
#[cfg(target_os = "linux")]
fn history_names(dir: &File, mut visit: impl FnMut(&[u8]) -> io::Result<()>) -> io::Result<()> {
    use rustix::fs::{AtFlags, FileType, RawDir, statat};
    let mut buf = Vec::new();
    buf.try_reserve_exact(32768)?;
    let mut entries = RawDir::new(dir, buf.spare_capacity_mut());
    while let Some(result) = entries.next() {
        let entry = match result {
            Err(rustix::io::Errno::INTR) => continue,
            other => other?,
        };
        let name = entry.file_name();
        let kind = match entry.file_type() {
            FileType::Unknown => {
                FileType::from_raw_mode(statat(dir, name, AtFlags::SYMLINK_NOFOLLOW)?.st_mode)
            }
            kind => kind,
        };
        if kind == FileType::RegularFile {
            visit(name.to_bytes())?;
        }
    }
    Ok(())
}

#[cfg(not(target_os = "linux"))]
fn history_names(path: &Path, mut visit: impl FnMut(&[u8]) -> io::Result<()>) -> io::Result<()> {
    for entry in fs::read_dir(path)? {
        let entry = entry?;
        if entry.file_type()?.is_file()
            && let Some(name) = entry.file_name().to_str()
        {
            visit(name.as_bytes())?;
        }
    }
    Ok(())
}

fn push_entry<T>(out: &mut Vec<T>, entry: T) -> io::Result<()> {
    push_with_reserve(out, entry, |v| v.try_reserve(1))
}

fn push_with_reserve<T>(
    out: &mut Vec<T>,
    entry: T,
    reserve: impl FnOnce(&mut Vec<T>) -> Result<(), std::collections::TryReserveError>,
) -> io::Result<()> {
    let ready = out.len() < out.capacity() || reserve(out).is_ok();
    if persist_collections_proof_kernel::history_gc::push_if_ready(out, entry, ready) {
        Ok(())
    } else {
        Err(io::ErrorKind::OutOfMemory.into())
    }
}

// link_valid permits only predecessors in [stop, current). Do not
// index old garbage or speculative files, or scan at all for an empty span.
fn mark_candidates(
    stop: u64,
    current: u64,
    ids: impl Iterator<Item = u64>,
) -> io::Result<Vec<u64>> {
    pack_candidates(stop, current, ids, |v| v.try_reserve(1))
}

fn pack_candidates(
    stop: u64,
    current: u64,
    ids: impl Iterator<Item = u64>,
    mut reserve: impl FnMut(&mut Vec<u64>) -> Result<(), std::collections::TryReserveError>,
) -> io::Result<Vec<u64>> {
    let mut index = Vec::new();
    if stop >= current {
        return Ok(index);
    }
    for g in ids.filter(|g| (stop..current).contains(g)) {
        push_with_reserve(&mut index, g, &mut reserve)?;
    }
    index.sort_unstable();
    index.dedup();
    Ok(index)
}

use persist_collections_proof_kernel::history_gc::probe_descending;

impl HistoryGcStrategy {
    fn protect<K>(
        self,
        dir: &Path,
        state: &State<K>,
        pins: &[u64],
        oldest: Option<u64>,
        deltas: &[(u64, ())],
    ) -> io::Result<Protection> {
        if self == Self::MarkAndSweep {
            debug_assert_eq!(oldest, pins.iter().copied().min());
        }
        Ok(match self {
            Self::Watermark => Protection::Boundary(oldest),
            Self::ReferenceCounting => {
                // A delta has a positive count iff at least one pin is at
                // or before its base. Compute this threshold once per pass.
                let first = pins.iter().copied().min();
                if first != oldest {
                    return Err(invalid("reference index disagrees with oldest pin"));
                }
                Protection::Boundary(first)
            }
            Self::MarkAndSweep => {
                let stop = oldest.unwrap_or(state.generation);
                let mut gaps = Vec::new();
                if oldest.is_some() {
                    let available =
                        mark_candidates(stop, state.generation, deltas.iter().map(|(g, ())| *g))?;
                    let mut end = available.len();
                    let mut upper = state.generation;
                    walk(dir, state, stop, |g, _, _, inline| {
                        let (found, next) = probe_descending(&available, end, g);
                        end = next;
                        if !found && inline.is_none() {
                            return Err(invalid("missing reachable history segment"));
                        }
                        record_link(&mut gaps, upper, g, |v| v.try_reserve(1).is_ok())?;
                        upper = g;
                        Ok(())
                    })?;
                    debug_assert_eq!(upper, stop);
                    debug_assert!(gaps.windows(2).all(|w| w[0] < w[1]));
                }
                let marks = TraceMarks {
                    stop,
                    current: state.generation,
                    gaps,
                };
                if !persist_collections_proof_kernel::history_gc::trace_accepts(
                    marks.stop,
                    marks.current,
                    &marks.gaps,
                    pins,
                ) {
                    return Err(invalid("pinned generation outside published chain"));
                }
                Protection::Marks(marks)
            }
        })
    }
}

// Only directory-entry basenames or canonical delta names are passed here.
fn sample_size(
    #[cfg(target_os = "linux")] directory: Option<&File>,
    path: &mut PathBuf,
    name: &std::ffi::OsStr,
) -> io::Result<u64> {
    #[cfg(target_os = "linux")]
    if let Some(dir) = directory {
        return relative_size(dir, name);
    }
    path.push(name);
    let result = fs::symlink_metadata(&*path);
    path.pop();
    let meta = result?;
    if !meta.is_file() {
        return Err(invalid("history candidate is not a regular file"));
    }
    Ok(meta.len())
}

#[cfg(target_os = "linux")]
fn relative_size(dir: &File, name: &std::ffi::OsStr) -> io::Result<u64> {
    use rustix::fs::{AtFlags, FileType, statat};
    let stat = statat(dir, name, AtFlags::SYMLINK_NOFOLLOW)?;
    if FileType::from_raw_mode(stat.st_mode) != FileType::RegularFile {
        return Err(invalid("history candidate is not a regular file"));
    }
    u64::try_from(stat.st_size).map_err(|_| invalid("negative history size"))
}

#[cfg(target_os = "linux")]
type HistoryDirectory = File;
#[cfg(not(target_os = "linux"))]
type HistoryDirectory = Path;

// Both variants carry basenames from the same locked directory. Stage
// names are owned and need not fit the decimal generation buffer.
enum UnlinkCandidate<'a> {
    Delta(&'a HistoryDirectory, u64),
    Stage(&'a HistoryDirectory, String),
}

impl UnlinkCandidate<'_> {
    fn relative<'a>(&'a self, buf: &'a mut [u8; 26]) -> (&'a HistoryDirectory, &'a str) {
        match self {
            Self::Delta(dir, g) => (dir, HistoryFile::Delta.name(*g, buf)),
            Self::Stage(dir, name) => (dir, name),
        }
    }
}

impl persist_collections_proof_kernel::history_gc::Candidate for UnlinkCandidate<'_> {
    type Error = io::Error;

    fn size(&self) -> io::Result<u64> {
        let mut buf = [0; 26];
        let (dir, name) = self.relative(&mut buf);
        #[cfg(target_os = "linux")]
        {
            relative_size(dir, name.as_ref())
        }
        #[cfg(not(target_os = "linux"))]
        {
            sample_size(&mut dir.to_path_buf(), name.as_ref())
        }
    }

    fn remove(self) -> io::Result<()> {
        let mut buf = [0; 26];
        let (dir, name) = self.relative(&mut buf);
        #[cfg(target_os = "linux")]
        {
            rustix::fs::unlinkat(dir, name, rustix::fs::AtFlags::empty()).map_err(Into::into)
        }
        #[cfg(not(target_os = "linux"))]
        {
            fs::remove_file(dir.join(name))
        }
    }
}

struct DirectoryBarrier<'a>(&'a Path);

impl persist_collections_proof_kernel::history_gc::SweepBarrier<io::Error>
    for DirectoryBarrier<'_>
{
    fn sync(&mut self) -> io::Result<()> {
        sync_directory(self.0)
    }
}

struct SweepCursor<I> {
    candidates: I,
    start: std::time::Instant,
    adaptive: bool,
    protected: Protection,
    cutoff: u64,
    current: u64,
    no_pins: bool,
}

impl<'a, I: Iterator<Item = (Option<u64>, UnlinkCandidate<'a>)>>
    persist_collections_proof_kernel::history_gc::SweepSource<UnlinkCandidate<'a>>
    for SweepCursor<I>
{
    fn next(&mut self, removed: u64) -> Option<(Option<u64>, UnlinkCandidate<'a>, u128)> {
        let (generation, entry) = self.candidates.next()?;
        let elapsed = if self.adaptive && removed > 0 {
            self.start.elapsed().as_nanos()
        } else {
            0
        };
        Some((generation, entry, elapsed))
    }

    fn eligible(&self, generation: Option<u64>) -> bool {
        self.protected
            .removable(generation, self.cutoff, self.current, self.no_pins)
    }
}

/// Per-store scheduling for optional history collection. A release or
/// pressure notification makes the next tick due. Otherwise a partial sweep
/// permits at most max_skips deferred calls. This is not a wall-clock limit:
/// keep ticking after writes stop. Never delay a mandatory durability barrier.
///
/// Use the same positive batch size as the minimum and ceiling of HistoryRamp
/// for full-sized sweeps. Only the collector decides whether a file is safe.
#[derive(Debug)]
pub struct HistoryReleaseGate {
    batch: std::num::NonZeroU64,
    max_skips: u64,
    remaining: u64,
}

impl HistoryReleaseGate {
    /// The first tick is always due. A zero skip limit runs every tick.
    pub fn new(batch: std::num::NonZeroU64, max_skips: u64) -> Self {
        Self {
            batch,
            max_skips,
            remaining: 0,
        }
    }

    /// Choose the largest skip limit that leaves enough sweep opportunities
    /// even if every wake notification is lost. Returns None if sweeping on
    /// every tick could not cover the specified burst.
    ///
    /// Start with no backlog. At most `max_release` files become eligible at
    /// once, with at least `min_ticks` calls to tick before the next release.
    /// Each due sweep must succeed and remove min(batch, eligible) files.
    /// Include other work consuming this budget in the burst estimate.
    /// These are workload assumptions, not a wall-clock or storage guarantee.
    /// Keep ticking while idle. This never changes which files can be deleted.
    pub fn for_release_interval(
        batch: std::num::NonZeroU64,
        max_release: std::num::NonZeroU64,
        min_ticks: std::num::NonZeroU64,
    ) -> Option<Self> {
        // Round up without overflowing even when max_release == u64::MAX.
        let required = (max_release.get() - 1) / batch + 1;
        Some(Self::new(batch, min_ticks.get().checked_sub(required)?))
    }

    /// Maximum consecutive ticks that can skip an optional sweep.
    pub fn max_skips(&self) -> u64 {
        self.max_skips
    }

    /// Coalesce notifications. Call after a reader releases its pin, when
    /// storage pressure rises or after changing the retention policy.
    pub fn wake(&mut self) {
        self.remaining = 0;
    }

    /// Run a fresh sweep when due. A full batch or an error leaves the next
    /// tick due. Missing notifications cannot extend the pending countdown.
    pub fn tick(
        &mut self,
        sweep: impl FnOnce() -> io::Result<HistoryGc>,
    ) -> io::Result<Option<HistoryGc>> {
        if self.remaining > 0 {
            self.remaining -= 1;
            return Ok(None);
        }
        let stats = sweep()?;
        if stats.files_removed < self.batch.get() {
            self.remaining = self.max_skips;
        }
        Ok(Some(stats))
    }
}

#[test]
fn release_interval_handles_lost_wakes_and_integer_limits() {
    use std::num::NonZeroU64 as Nz;
    let make = |batch, burst, ticks| {
        HistoryReleaseGate::for_release_interval(
            Nz::new(batch).unwrap(),
            Nz::new(burst).unwrap(),
            Nz::new(ticks).unwrap(),
        )
    };
    assert!(make(8, 25, 3).is_none());
    assert_eq!(make(8, 24, 3).unwrap().max_skips(), 0);
    assert_eq!(make(1, u64::MAX, u64::MAX).unwrap().max_skips(), 0);
    assert_eq!(
        make(u64::MAX, u64::MAX, u64::MAX).unwrap().max_skips(),
        u64::MAX - 1
    );
    for burst in 1..=24 {
        let mut gate = make(8, burst, 8).unwrap();
        gate.tick(|| Ok(HistoryGc::default())).unwrap();
        let skips = gate.max_skips();
        assert!(8 * (8 - skips) >= burst && 8 * (7 - skips) < burst);
        let mut debt = burst;
        for _ in 0..8 {
            gate.tick(|| {
                let files_removed = debt.min(8);
                debt -= files_removed;
                Ok(HistoryGc {
                    files_removed,
                    ..Default::default()
                })
            })
            .unwrap();
        }
        assert_eq!(debt, 0);
    }
}

#[test]
fn release_gate_wakes_and_bounds_unannounced_idle() {
    let mut gate = HistoryReleaseGate::new(std::num::NonZeroU64::new(4).unwrap(), 2);
    let sweep = |n| {
        Ok(HistoryGc {
            files_removed: n,
            ..Default::default()
        })
    };
    assert!(gate.tick(|| sweep(0)).unwrap().is_some());
    for _ in 0..2 {
        assert!(gate.tick(|| panic!()).unwrap().is_none());
    }
    assert!(gate.tick(|| sweep(4)).unwrap().is_some());
    assert!(gate.tick(|| sweep(3)).unwrap().is_some());
    gate.wake();
    gate.wake();
    assert!(gate.tick(|| Err(io::Error::other("injected"))).is_err());
    assert!(gate.tick(|| sweep(0)).unwrap().is_some());
    assert!(gate.tick(|| panic!()).unwrap().is_none());
    gate.wake();
    assert!(gate.tick(|| sweep(1)).unwrap().is_some());
    let mut eager = HistoryReleaseGate::new(std::num::NonZeroU64::MIN, 0);
    for _ in 0..3 {
        assert!(eager.tick(|| sweep(0)).unwrap().is_some());
    }
}

/// Per-store scheduling for optional maintenance. After two empty sweeps
/// observing the same live watermark, skip 1, 2, 4, ... calls up to the
/// caller's limit. This bounds calls, not wall time or retained bytes.
/// A skipped call does no I/O and cannot discover a pin release or an error.
/// Use reset on release, policy change or storage pressure, and continue
/// scheduling ticks even when writes stop. Never gate a mandatory barrier.
#[derive(Debug, Default)]
pub struct HistoryThrottle {
    limit: u64,
    pin: Option<u64>,
    delay: u64,
    remaining: u64,
}

impl HistoryThrottle {
    /// Zero runs every sweep.
    pub fn new(max_skips: u64) -> Self {
        Self {
            limit: max_skips,
            ..Self::default()
        }
    }

    /// Force the next tick and forget all idle observations.
    pub fn reset(&mut self) {
        *self = Self::new(self.limit);
    }

    /// None denotes a deferred sweep. Supply a fresh collection operation,
    /// e.g. a paced sweep, HistoryRamp, or an adaptive tick's result.
    pub fn tick(
        &mut self,
        sweep: impl FnOnce() -> io::Result<HistoryGc>,
    ) -> io::Result<Option<HistoryGc>> {
        if self.remaining > 0 {
            self.remaining -= 1;
            return Ok(None);
        }
        let previous = (self.pin, self.delay);
        self.reset();
        let stats = sweep()?;
        if stats.files_removed == 0 && stats.oldest_active.is_some() {
            self.pin = stats.oldest_active;
            if previous.0 == self.pin {
                self.delay = previous.1.saturating_mul(2).max(1).min(self.limit);
                self.remaining = self.delay;
            }
        }
        Ok(Some(stats))
    }
}

/// Caller-owned, per-store ramp for paced collection. By default a successful sweep
/// permits growth by a quarter of the number of history files removed
/// (at least one), with an immediate reset to the floor after an idle sweep.
/// Stale pins have a separate allowance and do not drive the ramp.
/// This limits file counts, not time spent scanning or synchronizing.
#[derive(Clone, Debug)]
pub struct HistoryRamp {
    floor: u64,
    ceiling: u64,
    minimum: u64,
    step: Option<u64>,
    next: u64,
}

impl HistoryRamp {
    /// Clamp the initial allowance to 1..=ceiling. Zero ceiling disables removals.
    pub fn new(initial: u64, ceiling: u64) -> Self {
        let floor = initial.max(1).min(ceiling);
        Self {
            floor,
            ceiling,
            next: floor,
            minimum: 0,
            step: None,
        }
    }

    /// Raise the quarter-backlog target to at least this many eligible files,
    /// bounded by the current ramp allowance and available work. Does not
    /// affect pin cleanup or eligibility. Zero preserves the default.
    pub fn with_minimum_batch(mut self, files: u64) -> Self {
        self.minimum = files;
        self
    }

    /// Grow by a fixed step after a full sweep. After a partial sweep
    /// keep at least half the allowance and at least the observed removal
    /// count. Idle sweeps reset to the floor. A zero step disables growth.
    pub fn with_additive_step(mut self, step: u64) -> Self {
        self.step = Some(step);
        self
    }

    fn observe(&mut self, n: u64) {
        self.next = match self.step {
            None => n.saturating_add((n / 4).max(1)),
            Some(_) if n == 0 => self.floor,
            Some(step) if n == self.next => n.saturating_add(step),
            Some(_) => n.max(self.next / 2),
        }
        .clamp(self.floor, self.ceiling);
    }

    /// Per-queue limit for the next call.
    pub fn next_limit(&self) -> u64 {
        self.next
    }

    /// Retain the previous allowance on error. The next call scans afresh
    /// because some files may already have been unlinked.
    pub fn collect<K, V, F>(
        &mut self,
        tree: &DurableBPlusTree<K, V, F>,
        strategy: HistoryGcStrategy,
        keep_recent: u64,
    ) -> io::Result<HistoryGc>
    where
        K: Clone + Ord + Serialize + DeserializeOwned,
        V: Serialize + DeserializeOwned,
        F: SnapshotFormat,
    {
        let stats = tree.paced_minimum(strategy, keep_recent, self.next, self.minimum)?;
        self.observe(stats.files_removed);
        Ok(stats)
    }
}

/// Result of one manual collection.

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct HistoryGc {
    pub oldest_active: Option<u64>,
    pub files_removed: u64,
    pub bytes_reclaimed: u64,
}

impl<K, V, F> DurableBPlusTree<K, V, F>
where
    K: Clone + Ord + Serialize + DeserializeOwned,
    V: Serialize + DeserializeOwned,
    F: SnapshotFormat,
{
    /// Remove obsolete version files without rewriting tree pages. A delta
    /// named g.delta describes edits after g, so retain g at the watermark.
    pub fn collect_history(&self, policy: HistoryGcPolicy) -> io::Result<HistoryGc> {
        self.collect_history_with(HistoryGcStrategy::Watermark, policy)
    }
    /// Establish the live set before applying any retention or deletion budget.
    pub fn collect_history_with(
        &self,
        strategy: HistoryGcStrategy,
        policy: HistoryGcPolicy,
    ) -> io::Result<HistoryGc> {
        let anchor = open_lock(&self.directory)?;
        anchor.lock()?;
        self.sweep_locked::<false>(anchor, Some((strategy, policy)), None, None)
    }

    /// Attempt manual collection without queuing behind an anchor holder.
    /// Returns None on contention, before scanning or deleting anything.
    /// A successful acquisition still holds the lock through directory sync.
    /// Schedule retries or a blocking pass to avoid indefinite deferral.
    pub fn try_collect_history_with(
        &self,
        strategy: HistoryGcStrategy,
        policy: HistoryGcPolicy,
    ) -> io::Result<Option<HistoryGc>> {
        let anchor = open_lock(&self.directory)?;
        match anchor.try_lock() {
            Ok(()) => self
                .sweep_locked::<false>(anchor, Some((strategy, policy)), None, None)
                .map(Some),
            Err(fs::TryLockError::WouldBlock) => Ok(None),
            Err(fs::TryLockError::Error(e)) => Err(e),
        }
    }

    /// Recompute a deletion budget at each call: one quarter of eligible
    /// deltas and stages rounded up, capped at max_files. Retain recent
    /// generations and all live history. A separate allowance of max_files
    /// stale pins prevents either queue from starving the other (at most
    /// twice max_files unlinks overall). Pin cleanup is excluded from
    /// files_removed. Every pin is probed; scan time remains unbounded.
    pub fn collect_history_paced(
        &self,
        strategy: HistoryGcStrategy,
        keep_recent: u64,
        max_files: u64,
    ) -> io::Result<HistoryGc> {
        self.paced_minimum(strategy, keep_recent, max_files, 0)
    }

    fn paced_minimum(
        &self,
        strategy: HistoryGcStrategy,
        keep_recent: u64,
        max_files: u64,
        minimum: u64,
    ) -> io::Result<HistoryGc> {
        let anchor = open_lock(&self.directory)?;
        anchor.lock()?;
        self.sweep_locked::<false>(
            anchor,
            Some((strategy, HistoryGcPolicy::KeepRecent(keep_recent))),
            None,
            Some((max_files, minimum)),
        )
    }
    /// Paced watermark collection with selective pin probing. After the
    /// stale-pin allowance fills, skip pins that cannot lower the observed
    /// watermark. Future generations are always checked. I/O errors on
    /// skipped pins are not observed. Use collect_history_paced for a full audit.
    pub fn collect_watermark_selective(
        &self,
        keep_recent: u64,
        max_files: u64,
    ) -> io::Result<HistoryGc> {
        let anchor = open_lock(&self.directory)?;
        anchor.lock()?;
        self.sweep_locked::<true>(
            anchor,
            Some((
                HistoryGcStrategy::Watermark,
                HistoryGcPolicy::KeepRecent(keep_recent),
            )),
            None,
            Some((max_files, 0)),
        )
    }

    fn sweep_locked<const SELECTIVE: bool>(
        &self,
        _anchor: File,
        manual: Option<(HistoryGcStrategy, HistoryGcPolicy)>,
        mut auto: Option<&mut AdaptiveHistoryGc>,
        pacing: Option<(u64, u64)>,
    ) -> io::Result<HistoryGc> {
        let (pace, minimum) = pacing.map_or((None, 0), |(cap, min)| (Some(cap), min));
        let start = std::time::Instant::now();
        let state = read_state::<K, V, F>(&self.directory, self.schema)?;
        let current = state.generation;
        // Adaptive planning and tracing need the full list. Manual
        // reference counting only needs an independent zero-test summary.
        let mut reference_min: Option<u64> = None;
        let mut pins = Vec::new();
        let path = self.directory.join("history");
        let mut stats = HistoryGc::default();
        if !path.try_exists()? {
            if let Some(gc) = auto {
                gc.plan(HistorySample::default())?;
            }
            return Ok(stats);
        }
        let mut deltas = Vec::new();
        let mut stages = Vec::new();
        let mut stage_count = 0usize;
        let stage_limit = pace
            .and_then(|n| usize::try_from(n).ok())
            .unwrap_or(usize::MAX);
        let mut stale_pins = Vec::new();
        let mut pin_path = path.clone();
        #[cfg(target_os = "linux")]
        let handle = {
            use rustix::fs::{Mode, OFlags, open};
            let fd = open(
                &path,
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
                Mode::empty(),
            )?;
            File::from(fd)
        };
        #[cfg(target_os = "linux")]
        let source = &handle;
        #[cfg(not(target_os = "linux"))]
        let source = path.as_path();
        history_names(source, |name| {
            // The writer lock excludes any staging file still being filled.
            if name.starts_with(b"stage-")
                && name.ends_with(b".delta.tmp")
                && let Ok(name) = std::str::from_utf8(name)
            {
                // All stages are eligible and follow deltas. A paced sweep
                // can consume at most cap names, but needs the full count
                // to compute its budget. Adaptive sampling keeps all names.
                stage_count = stage_count.saturating_add(1);
                if stages.len() < stage_limit {
                    push_entry(&mut stages, name.to_owned())?;
                }
                return Ok(());
            }
            let Some((kind, g)) = HistoryFile::parse(name) else {
                return Ok(());
            };
            match kind {
                HistoryFile::Pin => {
                    // A full cleanup queue cannot admit another stale pin.
                    // A live one here cannot lower the watermark. Always
                    // probe future generations to detect invalid live pins.
                    if SELECTIVE
                        && matches!(manual, Some((HistoryGcStrategy::Watermark, _)))
                        && pace.is_some_and(|cap| stale_pins.len() as u64 >= cap)
                        && g <= current
                        && stats.oldest_active.is_some_and(|oldest| oldest <= g)
                    {
                        return Ok(());
                    }
                    let name =
                        std::str::from_utf8(name).map_err(|_| invalid("invalid pin name"))?;
                    #[cfg(target_os = "linux")]
                    let f = {
                        use rustix::fs::{Mode, OFlags, openat};
                        let flags = OFlags::RDWR | OFlags::CLOEXEC | OFlags::NOFOLLOW;
                        File::from(openat(source, name, flags, Mode::empty())?)
                    };
                    #[cfg(not(target_os = "linux"))]
                    let f = {
                        pin_path.push(name);
                        let file = OpenOptions::new().read(true).write(true).open(&pin_path)?;
                        pin_path.pop();
                        file
                    };
                    let exclusive = match f.try_lock() {
                        Ok(()) => Ok(true),
                        Err(fs::TryLockError::WouldBlock) => Ok(false),
                        Err(fs::TryLockError::Error(e)) => Err(e),
                    };
                    let (live, oldest) = persist_collections_proof_kernel::history_gc::pin_probe(
                        stats.oldest_active,
                        g,
                        exclusive,
                    )?;
                    if !persist_collections_proof_kernel::history_gc::valid_pin(live, g, current) {
                        return Err(invalid("pin newer than durable state"));
                    }
                    stats.oldest_active = oldest;
                    if !live {
                        // Re-probe deferred files next time: a new reader can
                        // subscribe to the same generation between passes.
                        if pace.is_none_or(|cap| (stale_pins.len() as u64) < cap) {
                            // Only canonical decimal names pass HistoryFile::parse.
                            // Keep the generation rather than a directory entry.
                            push_entry(&mut stale_pins, g)?;
                        }
                    } else {
                        match manual {
                            Some((HistoryGcStrategy::Watermark, _)) => {}
                            Some((HistoryGcStrategy::ReferenceCounting, _)) => {
                                reference_min = Some(reference_min.unwrap_or(g).min(g));
                            }
                            Some((HistoryGcStrategy::MarkAndSweep, _)) | None => {
                                push_entry(&mut pins, g)?;
                            }
                        }
                    }
                }
                // Canonical decimal names are recoverable from g. Keep only
                // the generation until a path is actually needed.
                HistoryFile::Delta => {
                    // First growth only: try one 16 KiB batch in paced scans.
                    // Fall back to normal fallible growth under memory pressure.
                    if deltas.is_empty() && pace.is_some() {
                        let _ = deltas.try_reserve_exact(2048);
                    }
                    push_entry(&mut deltas, (g, ()))?;
                }
            }
            Ok(())
        })?;
        // Keep the directory stable during enumeration. The exclusive anchor
        // still prevents any new subscription while stale files are unlinked.
        for stale in stale_pins {
            let mut buf = [0; 26];
            let name = HistoryFile::Pin.name(stale, &mut buf);
            #[cfg(target_os = "linux")]
            rustix::fs::unlinkat(source, name, rustix::fs::AtFlags::empty())?;
            #[cfg(not(target_os = "linux"))]
            {
                pin_path.push(name);
                fs::remove_file(&pin_path)?;
                pin_path.pop();
            }
        }
        let no_pins = stats.oldest_active.is_none();
        let (strategy, retention) = if let Some((strategy, policy)) = manual {
            (strategy, policy.retention())
        } else {
            use persist_collections_proof_kernel::history_gc as kernel;
            let oldest = stats.oldest_active.unwrap_or(current);
            let mut totals = (0, 0, 0, 0);
            // Resolve canonical names relative to one open directory.
            #[cfg(target_os = "linux")]
            let directory = Some(source);
            let mut sample = |generation, name: &std::ffi::OsStr| -> io::Result<()> {
                let size = sample_size(
                    #[cfg(target_os = "linux")]
                    directory,
                    &mut pin_path,
                    name,
                )?;
                totals = kernel::sample_file(totals, generation, size, oldest, current, no_pins);
                Ok(())
            };
            for &(g, ()) in &deltas {
                sample(Some(g), HistoryFile::Delta.name(g, &mut [0; 26]).as_ref())?;
            }
            for stage in &stages {
                sample(None, stage.as_ref())?;
            }
            let (files, bytes, eligible, covered) = totals;
            let sample = HistorySample {
                files,
                bytes,
                eligible,
                pins: pins.len() as u64,
                gaps: kernel::sample_gaps(current, oldest, covered),
            };
            let Some(pair) = auto.as_mut().expect("automatic sweep").plan(sample)? else {
                return Ok(stats);
            };
            pair
        };
        let roots = match manual {
            Some((HistoryGcStrategy::ReferenceCounting, _)) => reference_min.as_slice(),
            _ => pins.as_slice(),
        };
        let protected =
            strategy.protect(&self.directory, &state, roots, stats.oldest_active, &deltas)?;
        // Protection owns its summary. Release the root buffer before partitioning.
        drop(pins);
        use persist_collections_proof_kernel::history_gc as kernel;
        let (cutoff, budget, oldest_first) = kernel::limits(retention, current);
        let budget = if let Some(cap) = pace {
            // The quarter-backlog target saturates at 4 * cap. Count only
            // enough matches to fix the budget; keep duplicate checks and
            // per-file protection checks in the actual sweep unchanged.
            let limit = usize::try_from(cap.saturating_mul(4)).unwrap_or(usize::MAX);
            // With a live reader there are no orphan exceptions. A zero
            // cutoff then excludes every delta, as does a boundary at zero.
            // Stage candidates still contribute to the pacing budget.
            let eligible = if !no_pins
                && (cutoff == 0 || matches!(protected, Protection::Boundary(Some(0))))
            {
                0
            } else {
                deltas
                    .iter()
                    .filter(|(g, ())| protected.removable(Some(*g), cutoff, current, no_pins))
                    .take(limit.saturating_sub(stage_count))
                    .count()
            };
            let available = (eligible as u64).saturating_add(stage_count as u64);
            kernel::paced_budget(available, cap).max(minimum.min(cap).min(available))
        } else {
            budget
        };
        if oldest_first || pace.is_some() {
            incremental_front(&mut deltas, budget, |g| {
                protected.removable(Some(g), cutoff, current, no_pins)
            })?;
        }
        let candidates = deltas
            .into_iter()
            .map(|(g, ())| (Some(g), UnlinkCandidate::Delta(source, g)))
            .chain(
                stages
                    .into_iter()
                    .map(|name| (None, UnlinkCandidate::Stage(source, name))),
            );
        let adaptive = auto.is_some();
        let result = kernel::sweep(
            &mut SweepCursor {
                candidates,
                start,
                adaptive,
                protected,
                cutoff,
                current,
                no_pins,
            },
            budget,
            adaptive,
        );
        (stats.files_removed, stats.bytes_reclaimed) =
            kernel::finish_sweep(result, &mut DirectoryBarrier(&path))?;
        Ok(stats)
    }
}

// Check every ID before filtering. Sparse spans or allocation failure use
// the full in-place sort, whose strict-order check also rejects duplicates.
fn dense_unique<T>(deltas: &[(u64, T)]) -> io::Result<bool> {
    use persist_collections_proof_kernel::history_gc::{bitmap_position, mark_byte};
    let (min, max) = deltas
        .iter()
        .fold((u64::MAX, 0), |(lo, hi), &(g, _)| (lo.min(g), hi.max(g)));
    let last = bitmap_position(min, max).0;
    if last >= deltas.len() as u64 {
        return Ok(false);
    }
    let bytes = last as usize + 1;
    let mut seen = Vec::new();
    if seen.try_reserve_exact(bytes).is_err() {
        return Ok(false);
    }
    seen.resize(bytes, 0);
    for &(g, _) in deltas {
        let (index, bit) = bitmap_position(min, g);
        let byte = &mut seen[index as usize];
        let (marked, fresh) = mark_byte(*byte, bit);
        if !fresh {
            return Err(invalid("duplicate history generation"));
        }
        *byte = marked;
    }
    Ok(true)
}

// All candidate handles already exist for protection and sampling. Partition
// them in place. The ordinary sweep still checks every actual unlink.
fn incremental_front<T>(
    deltas: &mut Vec<(u64, T)>,
    budget: u64,
    eligible: impl Fn(u64) -> bool,
) -> io::Result<()> {
    let limit = usize::try_from(budget).unwrap_or(usize::MAX);
    if deltas.is_sorted_by(|a, b| a.0 < b.0) {
        return Ok(());
    }
    // With no deletion budget the sweep stops before its first eligibility
    // check. Still validate every generation; sparse IDs fall back to sorting.
    if (limit == 0 || deltas.len() >= 4096 && limit <= deltas.len() / 4) && dense_unique(deltas)? {
        if limit == 0 {
            return Ok(());
        }
        // For a single slot, move only the winner. The bitmap above must
        // still reject duplicate generations, even among ineligible files.
        if limit == 1 {
            let mut best: Option<(u64, usize)> = None;
            for (i, (g, _)) in deltas.iter().enumerate() {
                // Protection is read-only and can require a binary search.
                // A later generation cannot displace the current winner.
                if best.is_none_or(|(key, _)| *g < key) && eligible(*g) {
                    best = Some((*g, i));
                }
            }
            if let Some((_, i)) = best {
                deltas.swap(0, i);
                deltas.truncate(1);
            } else {
                deltas.clear();
            }
            return Ok(());
        }
        let mut best = std::collections::BinaryHeap::<(u64, usize)>::new();
        if limit <= 32 && best.try_reserve_exact(limit).is_ok() {
            for (i, &(g, _)) in deltas.iter().enumerate() {
                if best.len() < limit {
                    if eligible(g) {
                        best.push((g, i));
                    }
                } else if g < best.peek().unwrap().0 && eligible(g) {
                    *best.peek_mut().unwrap() = (g, i);
                }
            }
            // Increasing source indices ensure earlier swaps cannot
            // disturb any remaining source. Sort by generation below.
            let mut selected = best.into_vec();
            selected.sort_unstable_by_key(|e| e.1);
            for (dst, &(_, src)) in selected.iter().enumerate() {
                deltas.swap(dst, src);
            }
            deltas.truncate(selected.len());
        } else {
            deltas.retain(|(g, _)| eligible(*g));
            if limit < deltas.len() {
                let (front, pivot, tail) = deltas.select_nth_unstable_by_key(limit, |e| e.0);
                if front.iter().any(|e| e.0 >= pivot.0) || tail.iter().any(|e| e.0 <= pivot.0) {
                    return Err(invalid("unordered history partition"));
                }
                deltas.truncate(limit);
            }
        }
    }
    deltas.sort_unstable_by_key(|e| e.0);
    if !deltas.is_sorted_by(|a, b| a.0 < b.0) {
        return Err(invalid("duplicate or unordered history generation"));
    }
    Ok(())
}

fn history_id(id: &[u8]) -> Option<u64> {
    persist_collections_proof_kernel::history_gc::history_number(
        crate::folding::Input(id.iter().copied()),
        id.len(),
        id.first().copied().unwrap_or_default(),
    )
}

#[test]
fn history_id_matches_canonical_decimal() {
    let check = |id: &str| {
        let expected = id.parse::<u64>().ok().filter(|n| n.to_string() == id);
        assert_eq!(history_id(id.as_bytes()), expected, "{id:?}");
    };
    for id in [
        "",
        "+1",
        "00",
        "０",
        "-1",
        "1.delta",
        "1 ",
        "18446744073709551616",
        "100000000000000000000",
    ] {
        check(id);
    }
    for n in (0..1000).chain([u64::MAX, u64::MAX - 1, 10u64.pow(19)]) {
        check(&n.to_string());
        check(&format!("0{n}"));
        check(&format!("{n}x"));
    }
}

#[test]
fn history_names_match_standard_decimal_at_width_boundaries() {
    let boundaries = (0..20).flat_map(|k| {
        let n = 10u64.pow(k);
        [n - 1, n, n + 1]
    });
    let mut buf = [0xff; 26];
    for n in boundaries.chain([u64::MAX - 1, u64::MAX, 0]) {
        let pin = HistoryFile::Pin.name(n, &mut buf);
        assert_eq!(pin, format!("{n}.pin"));
        assert_eq!(
            HistoryFile::parse(pin.as_bytes()),
            Some((HistoryFile::Pin, n))
        );
        let delta = HistoryFile::Delta.name(n, &mut buf);
        assert_eq!(delta, format!("{n}.delta"));
        assert_eq!(
            HistoryFile::parse(delta.as_bytes()),
            Some((HistoryFile::Delta, n))
        );
    }
}

#[test]
fn history_names_reject_aliases_and_other_files() {
    for name in [
        "0",
        ".pin",
        "1.",
        "1..pin",
        "1.pin.delta",
        "1.delta.pin",
        "1.PIN",
        "1.pin ",
        "00.delta",
        "+4.pin",
        "３.delta",
        "18446744073709551616.pin",
        "stage-2.delta.tmp",
    ] {
        assert_eq!(HistoryFile::parse(name.as_bytes()), None, "{name}");
    }
}

#[test]
fn pin_counts_match_partition_point() {
    use persist_collections_proof_kernel::history_gc::pin_count;
    let mut pins = Vec::new();
    for i in 0..=256 {
        for g in [0, i / 3, i, u64::MAX - 1, u64::MAX] {
            assert_eq!(pin_count(&pins, g), pins.partition_point(|b| *b <= g));
        }
        pins.push(i / 3);
    }
    pins.push(u64::MAX);
    assert_eq!(pin_count(&pins, u64::MAX), pins.len());
}

#[test]
fn lazy_protection_matches_eager_counts() {
    for roots in [vec![], vec![u64::MAX, 8, 1, 4, 4], vec![u64::MAX, 0]] {
        let sorted = crate::sort(roots.clone());
        let live = Protection::Boundary(roots.iter().copied().min());
        for g in [0, 1, 2, 3, 4, 5, 8, u64::MAX - 1, u64::MAX] {
            for cut in [0, 4, u64::MAX] {
                let expected =
                    !roots.iter().any(|b| *b <= g) && (g < cut || (roots.is_empty() && g >= 8));
                assert_eq!(live.removable(Some(g), cut, 8, roots.is_empty()), expected);
                for generation in [Some(g), None] {
                    assert_eq!(
                        live.removable(generation, cut, 8, roots.is_empty()),
                        persist_collections_proof_kernel::history_gc::pin_removable(
                            generation, &sorted, cut, 8,
                        )
                    );
                }
                assert!(live.removable(None, cut, 8, roots.is_empty()));
            }
        }
    }
}

#[test]
fn streamed_sample_matches_directory_counts() {
    use persist_collections_proof_kernel::history_gc::{sample_file, sample_gaps};
    let entries = [None, Some(0), Some(1), Some(3), Some(4), Some(u64::MAX)];
    for current in [0, 2, 4, u64::MAX] {
        for oldest in [0, 1, 4, current] {
            for empty in [true, false] {
                let mut totals = (0, 0, 0, 0);
                let mut expected = (0, 0u64, 0, 0);
                for (i, generation) in entries.into_iter().enumerate() {
                    let size = if i == 3 { u64::MAX } else { 17 };
                    totals = sample_file(totals, generation, size, oldest, current, empty);
                    expected.0 += 1;
                    expected.1 = expected.1.saturating_add(size);
                    if empty || generation.is_none_or(|g| g < oldest) {
                        expected.2 += 1;
                    } else if generation.is_some_and(|g| g < current) {
                        expected.3 += 1;
                    }
                    assert_eq!(totals, expected);
                    assert_eq!(
                        sample_gaps(current, oldest, totals.3),
                        current.saturating_sub(oldest).saturating_sub(expected.3)
                    );
                }
            }
        }
    }
}

#[test]
fn typed_retention_preserves_policy_and_limits() {
    use HistoryGcPolicy::*;
    use persist_collections_proof_kernel::history_gc::{limits, retention};
    for n in [0, 1, 2, 256, u64::MAX] {
        for current in [0, 1, 9, u64::MAX] {
            for policy in [Eager, KeepRecent(n), Incremental { max_files: n }] {
                assert_eq!(HistoryGcPolicy::from_retention(&policy.retention()), policy);
            }
            assert_eq!(
                limits(KeepRecent(n).retention(), current),
                (current.saturating_sub(n), u64::MAX, false)
            );
            assert_eq!(
                limits(Incremental { max_files: n }.retention(), current),
                (current, n, true)
            );
            assert_eq!(
                limits(retention(n, 0, n, 4, 3), current),
                (current.saturating_sub(2), u64::MAX, false)
            );
            assert_eq!(
                limits(retention(n, 0, n, 3, 3), current),
                (current, u64::MAX, false)
            );
            assert_eq!(
                limits(retention(n, 67108864, n, 4, 3), current),
                (current, n, true)
            );
        }
    }
}

#[test]
fn incremental_front_matches_full_sort_and_filter() {
    for n in [0, 1, 4095, 4096, 4097, 8192] {
        for budget in [0, 1, 2, 16, 32, 33, 128, 1024, 1025, u64::MAX] {
            for stride in [1, 3, 777, 4096] {
                let eligible = |g| g % stride == 0;
                let mut entries: Vec<_> = (0..n).rev().map(|i| (i, i + 3)).collect();
                if n > 1 {
                    entries.rotate_left(n as usize / 3);
                }
                let mut expected = entries.clone();
                expected.sort_unstable();
                incremental_front(&mut entries, budget, eligible).unwrap();
                let project = |v: Vec<(u64, u64)>| {
                    v.into_iter()
                        .filter(|e| eligible(e.0))
                        .take(usize::try_from(budget).unwrap_or(usize::MAX))
                        .collect::<Vec<_>>()
                };
                assert_eq!(project(entries), project(expected));
            }
        }
    }
    let mut duplicate: Vec<_> = (0..4096).map(|i| (i, ())).collect();
    duplicate.push((999, ()));
    assert!(incremental_front(&mut duplicate, 1, |_| false).is_err());
}

#[test]
fn zero_budget_checks_duplicates_without_retesting_protection() {
    for n in [32, 4096] {
        let mut rows: Vec<_> = (0..n).rev().map(|g| (g, ())).collect();
        incremental_front(&mut rows, 0, |_| panic!("unexpected eligibility check")).unwrap();
        rows.push((0, ()));
        assert!(incremental_front(&mut rows, 0, |_| panic!()).is_err());
    }
    let mut sparse = vec![(u64::MAX, ()), (1, ()), (1, ())];
    assert!(incremental_front(&mut sparse, 0, |_| panic!()).is_err());
}

#[test]
fn single_slot_skips_protection_checks_for_noncontenders() -> io::Result<()> {
    let calls = std::cell::Cell::new(0);
    let mut rows: Vec<_> = [3, 1, 0, 2]
        .into_iter()
        .chain(4..4096)
        .map(|g| (g, g + 100))
        .collect();
    incremental_front(&mut rows, 1, |g| {
        calls.set(calls.get() + 1);
        g != 0
    })?;
    assert_eq!(rows, [(1, 101)]);
    assert_eq!(calls.get(), 3);
    Ok(())
}

#[test]
fn single_slot_keeps_the_oldest_eligible_handle_or_none() -> io::Result<()> {
    let rows: Vec<_> = (0..4096).map(|i| (u64::MAX - i, Box::new(i))).collect();
    let mut none = rows.clone();
    incremental_front(&mut none, 1, |_| false)?;
    assert!(none.is_empty());
    let mut one = rows.clone();
    incremental_front(&mut one, 1, |g| g == u64::MAX)?;
    assert_eq!(one, [rows[0].clone()]);
    let mut many = rows.clone();
    incremental_front(&mut many, 1, |g| g >= u64::MAX - 2048)?;
    assert_eq!(many, [rows[2048].clone()]);
    Ok(())
}

#[test]
fn bitmap_checks_all_generations_with_bounded_span() -> io::Result<()> {
    use persist_collections_proof_kernel::history_gc::mark_byte;
    for old in 0..=u8::MAX {
        for bit in 0..8 {
            let mask = 1u8 << bit;
            assert_eq!(mark_byte(old, bit), (old | mask, old & mask == 0));
        }
    }
    assert!(dense_unique(&[(u64::MAX, ()), (u64::MAX - 15, ())])?);
    assert!(!dense_unique(&[(16, ()), (0, ())])?);
    assert!(!dense_unique(&[(u64::MAX, ()), (0, ())])?);
    assert!(dense_unique(&[(u64::MAX, ()), (u64::MAX, ())]).is_err());
    let mut sparse: Vec<_> = (0..4096).rev().map(|i| (i * 64, ())).collect();
    sparse.push((u64::MAX, ()));
    incremental_front(&mut sparse, 1, |_| true)?;
    assert_eq!(sparse.len(), 4097);
    assert_eq!(sparse[0].0, 0);
    sparse.push((u64::MAX, ()));
    assert!(incremental_front(&mut sparse, 0, |_| false).is_err());
    Ok(())
}

#[test]
fn history_footer_little_endian_fixture() -> io::Result<()> {
    // Independently packed with <Q I Q Q I Q and zlib CRC32 over 40 bytes.
    let bytes = [
        1, 2, 3, 4, 5, 6, 7, 8, 1, 0, 0, 0, 0xff, 0xee, 0xdd, 0xcc, 0xbb, 0xaa, 0x99, 0x88, 0xff,
        0xde, 0xbc, 0x9a, 0x78, 0x56, 0x34, 0x12, 0x98, 0xba, 0xdc, 0xfe, 52, 0, 0, 0, 0, 0, 0, 0,
        0x6d, 0x1d, 0x51, 0x73, b'P', b'C', b'D', b'E', b'L', b'T', b'A', b'1',
    ];
    let header = read_delta(&mut io::Cursor::new(bytes), 52)?;
    assert_eq!(read_u64(&header[..8]), 0x0807_0605_0403_0201);
    assert_eq!(read_u32(&header[8..12]), 1);
    assert_eq!(read_u64(&header[12..20]), 0x8899_aabb_ccdd_eeff);
    assert_eq!(read_u64(&header[20..28]), 0x1234_5678_9abc_deff);
    assert_eq!(read_u32(&header[28..]), 0xfedc_ba98);
    Ok(())
}

#[cfg(feature = "postcard")]
#[test]
fn streamed_blocks_check_order_fences_and_repeated_keys() -> io::Result<()> {
    type Edits = Vec<(u64, Option<u64>, Option<u64>)>;
    fn check(keys: &[u64]) -> io::Result<Edits> {
        let mut bytes = Vec::new();
        for (i, key) in keys.iter().enumerate() {
            let mut record = Vec::new();
            crate::Postcard::encode(&mut record, &(key, Some(i as u64), Some(i as u64 + 1)))?;
            bytes.extend((record.len() as u64).to_le_bytes());
            bytes.extend(record);
        }
        let block = Block {
            lo: 1,
            hi: 3,
            offset: 0,
            len: bytes.len() as u64,
            crc: crc32(&bytes),
        };
        let mut out = Vec::new();
        fold_block::<u64, u64, crate::Postcard>(&block, &bytes, |k, a, b| out.push((k, a, b)))?;
        Ok(out)
    }
    assert_eq!(
        check(&[1, 1, 1, 3, 3])?,
        vec![(1, Some(0), Some(3)), (3, Some(3), Some(5))]
    );
    for keys in [&[][..], &[2, 3], &[1, 2], &[1, 3, 2, 3], &[1, 4]] {
        assert_eq!(check(keys).unwrap_err().kind(), io::ErrorKind::InvalidData);
    }
    Ok(())
}

#[test]
fn watermark_uses_scan_minimum_instead_of_directory_order() {
    let dir = tempfile::tempdir().unwrap();
    let state = State::<u64> {
        manifest: 0,
        arena: 0,
        generation: 10,
        end: 0,
        root: None,
        len: 0,
    };
    for pins in [vec![], vec![10], vec![9, 2, 8, 2, 10], vec![10, 3, 0]] {
        let boundary = HistoryGcStrategy::Watermark
            .protect(dir.path(), &state, &[], pins.iter().copied().min(), &[])
            .unwrap();
        let counts = HistoryGcStrategy::ReferenceCounting
            .protect(dir.path(), &state, &pins, pins.iter().copied().min(), &[])
            .unwrap();
        let wrong = if pins.is_empty() { Some(0) } else { None };
        assert!(matches!(
            HistoryGcStrategy::ReferenceCounting.protect(dir.path(), &state, &pins, wrong, &[]),
            Err(e) if e.kind() == io::ErrorKind::InvalidData
        ));
        for g in (0..=11).map(Some).chain([None]) {
            for cutoff in [0, 3, 10] {
                assert_eq!(
                    boundary.removable(g, cutoff, 10, pins.is_empty()),
                    counts.removable(g, cutoff, 10, pins.is_empty())
                );
            }
        }
    }
}

#[test]
fn mark_index_only_visits_the_pinned_window() -> io::Result<()> {
    let never = || std::iter::from_fn(|| panic!("empty span must not scan delta IDs"));
    assert!(mark_candidates(7, 7, never())?.is_empty());
    assert!(mark_candidates(8, 7, never())?.is_empty());
    let ids = [u64::MAX, 1, 0, 7, 5, 6, 8, 3, 6];
    assert_eq!(mark_candidates(5, 8, ids.into_iter())?, [5, 6, 7]);
    assert_eq!(
        mark_candidates(u64::MAX - 1, u64::MAX, [u64::MAX, u64::MAX - 1].into_iter())?,
        [u64::MAX - 1]
    );
    Ok(())
}

#[test]
fn packed_marks_match_set_across_gaps_and_extremes() {
    use persist_collections_proof_kernel::history_gc::marked;
    for mask in 0..256u64 {
        let set: BTreeSet<_> = [0, 1, 3, 4, 6, 7, u64::MAX - 1, u64::MAX]
            .into_iter()
            .enumerate()
            .filter_map(|(i, g)| (mask & (1 << i) != 0).then_some(g))
            .collect();
        let marks: Vec<_> = set.iter().copied().collect();
        for g in (0..=9).chain([u64::MAX - 2, u64::MAX - 1, u64::MAX]) {
            assert_eq!(marked(&marks, g), set.contains(&g));
        }
    }
}

#[test]
fn compressed_trace_matches_all_short_bridge_patterns() {
    use persist_collections_proof_kernel::history_gc::record_gap;
    for current in [16, u64::MAX] {
        for mask in 0..256u64 {
            let mut upper = current;
            let mut visited = BTreeSet::new();
            let mut gaps = Vec::new();
            for i in 0..8 {
                let lower = upper - 1 - ((mask >> i) & 1);
                visited.insert(lower);
                record_gap(&mut gaps, upper, lower);
                upper = lower;
            }
            let marks = TraceMarks {
                stop: upper,
                current,
                gaps,
            };
            assert_eq!(marks.gaps.len(), mask.count_ones() as usize);
            for g in current - 16..=current {
                assert_eq!(marks.contains(g), visited.contains(&g));
                assert_eq!(
                    persist_collections_proof_kernel::history_gc::trace_accepts(
                        upper,
                        current,
                        &marks.gaps,
                        &[current, upper, g, current],
                    ),
                    g == current || visited.contains(&g)
                );
            }
        }
    }
}

#[test]
fn gap_search_keys_reverse_order_without_reordering_the_buffer() {
    use persist_collections_proof_kernel::history_gc::{gap_key, record_gap};
    for generation in [0, 1, u64::MAX / 2, u64::MAX - 1, u64::MAX] {
        assert_eq!(gap_key(gap_key(generation)), generation);
    }
    let mut keys = Vec::new();
    for upper in (2..=2048).rev().step_by(2) {
        record_gap(&mut keys, upper, upper - 2);
    }
    assert!(keys.windows(2).all(|w| w[0] < w[1]));
    let marks = TraceMarks {
        stop: 0,
        current: 2048,
        gaps: keys,
    };
    for g in 0..2048 {
        assert_eq!(marks.contains(g), g % 2 == 0);
    }
}

#[test]
fn failed_gap_reservation_aborts_without_recording_a_partial_link() {
    let mut gaps = Vec::new();
    record_link(&mut gaps, 9, 8, |_| {
        panic!("contiguous links need no space")
    })
    .unwrap();
    assert_eq!(gaps.capacity(), 0);
    record_link(&mut gaps, 8, 6, |v| v.try_reserve(1).is_ok()).unwrap();
    let before = gaps.clone();
    let mut reached_end = false;
    let mut run = || -> io::Result<()> {
        record_link(&mut gaps, 6, 4, |v| v.try_reserve(usize::MAX).is_ok())?;
        reached_end = true;
        Ok(())
    };
    assert_eq!(run().unwrap_err().kind(), io::ErrorKind::OutOfMemory);
    assert!(!reached_end);
    assert_eq!(gaps, before);
    record_link(&mut gaps, 6, 4, |v| v.try_reserve(1).is_ok()).unwrap();
    assert_eq!(gaps.len(), 2);
}

#[test]
fn failed_availability_growth_does_not_return_a_partial_index() {
    let mut calls = 0;
    let error = pack_candidates(5, 500, 0..500, |v| {
        calls += 1;
        if calls == 1 {
            assert!(v.is_empty());
            v.try_reserve_exact(2)
        } else {
            assert_eq!(v[0], 5);
            v.try_reserve(usize::MAX)
        }
    })
    .unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::OutOfMemory);
    assert_eq!(calls, 2);
    assert!(
        pack_candidates(1, 4, [0, 4, 5].into_iter(), |_| panic!("outside window"))
            .unwrap()
            .is_empty()
    );
}

#[test]
fn scan_growth_failure_preserves_owned_entries() {
    let mut entries = Vec::with_capacity(1);
    push_with_reserve(&mut entries, String::from("first"), |_| {
        panic!("spare slot")
    })
    .unwrap();
    while entries.len() < entries.capacity() {
        entries.push(String::new());
    }
    let before = entries.clone();
    let err = push_with_reserve(&mut entries, String::from("rejected"), |v| {
        v.try_reserve(usize::MAX)
    })
    .unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::OutOfMemory);
    assert_eq!(entries, before);
    push_entry(&mut entries, String::from("retry")).unwrap();
    assert_eq!(entries.last().unwrap(), "retry");
}

#[test]
fn in_place_pin_order_matches_stable_reference_counts() {
    use persist_collections_proof_kernel::history_gc::pin_count;
    for len in [0, 1, 2, 15, 16, 17, 128, 4096] {
        let mut pins: Vec<u64> = (0..len)
            .map(|i| match i % 11 {
                0 => u64::MAX,
                1 => 0,
                _ => (len - i) % 37,
            })
            .collect();
        let reference = crate::sort(pins.clone());
        let allocation = pins.as_ptr();
        pins.sort_unstable();
        assert_eq!(pins.as_ptr(), allocation);
        assert_eq!(pins, reference);
        for g in (0..40).chain([u64::MAX - 1, u64::MAX]) {
            assert_eq!(pin_count(&pins, g), reference.partition_point(|x| *x <= g));
        }
    }
}

#[test]
fn checked_unlink_stops_at_the_first_error_and_only_counts_success() {
    use persist_collections_proof_kernel::history_gc::{Candidate, unlink};
    struct Fake<'a> {
        calls: &'a std::cell::Cell<u8>,
        size: Result<u64, u8>,
        result: Result<(), u8>,
    }
    impl Candidate for Fake<'_> {
        type Error = u8;
        fn size(&self) -> Result<u64, u8> {
            assert_eq!(self.calls.replace(1), 0);
            self.size
        }
        fn remove(self) -> Result<(), u8> {
            assert_eq!(self.calls.replace(2), 1);
            self.result
        }
    }
    for (size, result, expected, count) in [
        (Err(1), Err(2), Err(1), 1),
        (Ok(5), Err(2), Err(2), 2),
        (Ok(5), Ok(()), Ok((4, 12)), 2),
        (Ok(u64::MAX), Ok(()), Ok((4, u64::MAX)), 2),
    ] {
        let calls = std::cell::Cell::new(0);
        assert_eq!(
            unlink(
                Fake {
                    calls: &calls,
                    size,
                    result
                },
                3,
                7
            ),
            expected
        );
        assert_eq!(calls.get(), count);
    }
}

#[test]
fn extracted_sweep_stops_before_the_next_eligibility_check() {
    use persist_collections_proof_kernel::history_gc::{Candidate, SweepSource, sweep};
    struct Item(u64);
    impl Candidate for Item {
        type Error = u64;
        fn size(&self) -> Result<u64, u64> {
            assert_ne!(self.0, 0);
            Ok(5)
        }
        fn remove(self) -> Result<(), u64> {
            if self.0 == 2 { Err(2) } else { Ok(()) }
        }
    }
    struct Cursor {
        index: u64,
        elapsed: u128,
        gates: std::cell::Cell<u64>,
    }
    impl SweepSource<Item> for Cursor {
        fn next(&mut self, removed: u64) -> Option<(Option<u64>, Item, u128)> {
            let g = self.index;
            assert!(g <= 2);
            assert_eq!(removed, u64::from(g == 2));
            self.index += 1;
            Some((Some(g), Item(g), self.elapsed))
        }
        fn eligible(&self, g: Option<u64>) -> bool {
            self.gates.set(self.gates.get() + 1);
            g != Some(0)
        }
    }
    for (budget, ns, expected, gates) in [
        (0, 0, Ok((0, 0)), 0),
        (1, 0, Ok((1, 5)), 2),
        (2, 10_000_000, Ok((1, 5)), 2),
        (2, 9_999_999, Err(2), 3),
    ] {
        let mut cursor = Cursor {
            index: 0,
            elapsed: ns,
            gates: std::cell::Cell::new(0),
        };
        assert_eq!(sweep(&mut cursor, budget, true), expected);
        assert_eq!(cursor.gates.get(), gates);
    }
}

#[test]
fn sweep_preserves_candidate_order_and_stops_on_failed_observation() {
    use persist_collections_proof_kernel::history_gc::{Candidate, SweepSource, sweep};
    use std::cell::RefCell;
    struct Item<'a>(u64, &'a RefCell<Vec<u64>>, Option<u64>);
    impl Candidate for Item<'_> {
        type Error = u64;
        fn size(&self) -> Result<u64, u64> {
            if self.2 == Some(self.0) {
                Err(self.0)
            } else {
                Ok(self.0)
            }
        }
        fn remove(self) -> Result<(), u64> {
            self.1.borrow_mut().push(self.0);
            Ok(())
        }
    }
    struct Source<'a> {
        todo: std::array::IntoIter<u64, 5>,
        seen: &'a RefCell<Vec<u64>>,
        mask: u64,
        fail: Option<u64>,
    }
    impl<'a> SweepSource<Item<'a>> for Source<'a> {
        fn next(&mut self, removed: u64) -> Option<(Option<u64>, Item<'a>, u128)> {
            assert_eq!(removed as usize, self.seen.borrow().len());
            let g = self.todo.next()?;
            Some((Some(g), Item(g, self.seen, self.fail), 0))
        }
        fn eligible(&self, generation: Option<u64>) -> bool {
            self.mask & (1 << generation.unwrap()) != 0
        }
    }
    let order = [4, 0, 2, 1, 3];
    for mask in 0..32 {
        for budget in 0..=6 {
            for fail in order.into_iter().map(Some).chain([None]) {
                let seen = RefCell::new(Vec::new());
                let mut source = Source {
                    todo: order.into_iter(),
                    seen: &seen,
                    mask,
                    fail,
                };
                let result = sweep(&mut source, budget, false);
                let eligible = order
                    .into_iter()
                    .filter(|g| mask & (1u64 << g) != 0)
                    .take(budget as usize);
                let mut expected = Vec::new();
                let mut failure = None;
                for g in eligible {
                    if Some(g) == fail {
                        failure = fail;
                        break;
                    }
                    expected.push(g);
                }
                assert_eq!(seen.into_inner(), expected);
                assert_eq!(
                    result,
                    failure.map_or(Ok((expected.len() as u64, expected.iter().sum())), Err)
                );
            }
        }
    }
}

#[test]
fn sweep_barrier_runs_once_on_success_and_preserves_the_first_error() {
    use persist_collections_proof_kernel::history_gc::{SweepBarrier, finish_sweep, publish};
    struct Barrier(u8, Result<(), u8>);
    impl SweepBarrier<u8> for Barrier {
        fn sync(&mut self) -> Result<(), u8> {
            self.0 += 1;
            self.1
        }
    }
    for result in [Err(1), Ok((0, 0)), Ok((3, 42))] {
        for sync in [Err(2), Ok(())] {
            let mut barrier = Barrier(0, sync);
            let mut previous = (1, 9);
            let finished = finish_sweep(result, &mut barrier);
            let expected = result.and_then(|counts| sync.map(|()| counts));
            assert_eq!(finished, expected);
            assert_eq!(barrier.0, u8::from(result.is_ok()));
            assert_eq!(publish(&mut previous, finished), expected.map(|_| ()));
            assert_eq!(previous, expected.unwrap_or((1, 9)));
        }
    }
}

#[test]
fn descending_probes_match_membership_across_missing_links() {
    for mask in 0u64..256 {
        let keys: Vec<_> = (0..8).filter(|i| mask & (1 << i) != 0).collect();
        let mut end = keys.len();
        for g in [u64::MAX, 9, 7, 7, 6, 4, 2, 1, 0] {
            let (found, next) = probe_descending(&keys, end, g);
            assert_eq!(found, keys.contains(&g));
            assert!(next <= end);
            end = next;
            assert_eq!(end, keys.partition_point(|&k| k <= g));
        }
    }
}

#[test]
fn sparse_candidates_match_full_directory_without_duplicates() {
    let blocks: Vec<_> = (0..256u64)
        .map(|i| Block {
            lo: i * 10 + 2,
            hi: i * 10 + 8,
            offset: i,
            len: 8,
            crc: 0,
        })
        .collect();
    for stride in [1, 2, 5, 7, 8, 11, 100, 256, 257, 2048, 4096] {
        let points: BTreeSet<_> = (0..2570)
            .step_by(stride)
            .chain([1, 2, 3, 8, 9, 10, 11, 12, 18, u64::MAX])
            .collect();
        let expected: Vec<_> = blocks
            .iter()
            .filter(|b| points.range(b.lo..=b.hi).next().is_some())
            .map(|b| b.offset)
            .collect();
        let got: Vec<_> = sparse_blocks(&blocks, &points).map(|b| b.offset).collect();
        assert_eq!(got, expected);
    }
}

#[test]
fn range_candidates_match_full_directory() {
    let blocks: Vec<_> = (0..8u64)
        .map(|i| Block {
            lo: i * 10 + 2,
            hi: i * 10 + 8,
            offset: i,
            len: 8,
            crc: 0,
        })
        .collect();
    for step in 1..=82 {
        let starts: Vec<_> = (0..82).step_by(step).collect();
        let intervals: Vec<_> = starts.iter().map(|k| (k, k)).collect();
        let expected = blocks
            .iter()
            .filter(|b| starts.iter().any(|k| b.lo <= *k && *k <= b.hi));
        assert!(
            range_blocks(&blocks, intervals.iter().copied())
                .map(|b| b.offset)
                .eq(expected.map(|b| b.offset))
        );
    }
    let spanning = [(&0, &3), (&6, &31), (&32, &33), (&35, &80)];
    assert!(
        range_blocks(&blocks, spanning.into_iter())
            .map(|b| b.offset)
            .eq(0..8)
    );
    for stride in 1..=85 {
        let points: BTreeSet<_> = (0..85)
            .step_by(stride)
            .chain([2, 4, 14, 19, 39, 81])
            .collect();
        let ranges = [(&2, &3), (&12, &17), (&31, &44), (&48, &49)];
        let expected = blocks.iter().filter(|b| {
            points.range(b.lo..=b.hi).next().is_some()
                || ranges.iter().any(|&(lo, hi)| *lo <= b.hi && b.lo <= *hi)
        });
        assert!(
            range_blocks(&blocks, mixed_ranges(&points, &ranges))
                .map(|b| b.offset)
                .eq(expected.map(|b| b.offset))
        );
    }
    for lo in 0..82 {
        for hi in lo..82 {
            let expected = blocks.iter().filter(|b| b.hi >= lo && b.lo <= hi);
            let intervals = [(&lo, &hi)];
            let got = range_blocks(&blocks, intervals.iter().copied());
            assert!(got.map(|b| b.offset).eq(expected.map(|b| b.offset)));
        }
    }
}

#[cfg(unix)]
#[test]
fn reconstructed_delta_rejects_symlink_before_unlink() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let target = dir.path().join("keep");
    fs::write(&target, b"protected")?;
    let link = dir.path().join("18446744073709551615.delta");
    std::os::unix::fs::symlink(&target, &link)?;
    #[cfg(target_os = "linux")]
    let handle = File::open(dir.path())?;
    #[cfg(target_os = "linux")]
    let source = &handle;
    #[cfg(not(target_os = "linux"))]
    let source = dir.path();
    let candidate = UnlinkCandidate::Delta(source, u64::MAX);
    assert_eq!(
        persist_collections_proof_kernel::history_gc::unlink(candidate, 0, 0)
            .unwrap_err()
            .kind(),
        io::ErrorKind::InvalidData
    );
    assert!(link.is_symlink());
    assert_eq!(fs::read(target)?, b"protected");
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn relative_and_fallback_samples_match_without_following_links() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let fd = File::open(dir.path())?;
    let mut path = dir.path().to_owned();
    fs::write(path.join("7.delta"), b"payload")?;
    std::os::unix::fs::symlink("7.delta", path.join("8.delta"))?;
    for directory in [Some(&fd), None] {
        for (name, expected) in [
            ("8.delta", io::ErrorKind::InvalidData),
            ("9.delta", io::ErrorKind::NotFound),
        ] {
            assert_eq!(
                sample_size(directory, &mut path, name.as_ref())
                    .unwrap_err()
                    .kind(),
                expected
            );
            assert_eq!(path, dir.path());
        }
        assert_eq!(sample_size(directory, &mut path, "7.delta".as_ref())?, 7);
        assert_eq!(path, dir.path());
    }
    Ok(())
}

#[cfg(all(test, target_os = "linux"))]
#[test]
fn borrowed_history_names_match_regular_utf8_across_buffers() -> io::Result<()> {
    use std::os::unix::{ffi::OsStrExt, fs::symlink};
    let dir = tempfile::tempdir()?;
    let path = dir.path();
    // Probe before creating 1,300 files. Only classify ENOSYS from an empty
    // Linux directory walk as unsupported under the interpreter.
    #[cfg(miri)]
    {
        let file = File::open(path)?;
        history_names(&file, |_| Ok(())).map_err(|error| {
            if error.raw_os_error() == Some(rustix::io::Errno::NOSYS.raw_os_error()) {
                io::Error::new(
                    io::ErrorKind::Unsupported,
                    "unsupported operation: Linux RawDir directory enumeration (getdents64)",
                )
            } else {
                error
            }
        })?;
    }
    fs::create_dir(path.join("8.pin"))?;
    symlink("0.delta", path.join("9.pin"))?;
    File::create(path.join(std::ffi::OsStr::from_bytes(b"\xff.delta")))?;
    let mut want = BTreeSet::new();
    for i in 0..1300 {
        let name = format!("{i}.delta");
        File::create(path.join(&name))?;
        want.insert(name);
    }
    history_names(&File::open(path)?, |name| {
        if HistoryFile::parse(name).is_none() {
            return Ok(());
        }
        let name = std::str::from_utf8(name).unwrap();
        assert!(want.remove(name), "unexpected or repeated entry {name}");
        Ok(())
    })?;
    assert!(want.is_empty());
    Ok(())
}

#[test]
fn byte_names_match_utf8_decimal_reference() {
    for byte in 0..=255u8 {
        for suffix in [".delta", ".pin", ".delta.tmp", ".delta.delta"] {
            for prefix in ["", "0", "13", "1844674407370955161"] {
                let mut raw = prefix.as_bytes().to_vec();
                raw.push(byte);
                raw.extend_from_slice(suffix.as_bytes());
                let expected = std::str::from_utf8(&raw).ok().and_then(|name| {
                    let (stem, ext) = name.split_once('.')?;
                    let g = stem.parse::<u64>().ok()?;
                    if g.to_string() != stem {
                        return None;
                    }
                    match ext {
                        "delta" => Some((HistoryFile::Delta, g)),
                        "pin" => Some((HistoryFile::Pin, g)),
                        _ => None,
                    }
                });
                assert_eq!(HistoryFile::parse(&raw), expected, "{raw:?}");
            }
        }
    }
}

#[test]
fn dense_directory_matches_naive_mixed_intersections() {
    let blocks: Vec<_> = (0..64u64)
        .map(|i| Block {
            lo: i * 8,
            hi: i * 8 + 5,
            offset: i,
            len: 1,
            crc: 0,
        })
        .collect();
    let mut seed = 17u64;
    let mut draw = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        seed >> 55
    };
    for n in 0..256 {
        let points: BTreeSet<_> = (0..n % 61).map(|_| draw()).collect();
        let mut ranges: Vec<_> = (0..n % 29)
            .map(|_| {
                let lo = draw();
                (lo, lo + draw() % 53)
            })
            .collect();
        ranges.sort_unstable();
        let refs: Vec<_> = ranges.iter().map(|(a, b)| (a, b)).collect();
        let mut probe = mixed_probe(&points, &refs);
        for key in (0..570).chain([u64::MAX]) {
            let expected =
                points.contains(&key) || ranges.iter().any(|&(lo, hi)| lo <= key && key <= hi);
            assert_eq!(probe(&key), expected);
            assert_eq!(probe(&key), expected);
        }
        let want = blocks.iter().filter(|b| {
            points.iter().any(|&p| b.lo <= p && p <= b.hi)
                || ranges.iter().any(|&(l, h)| l <= b.hi && b.lo <= h)
        });
        assert!(
            dense_blocks(&blocks, mixed_ranges(&points, &refs))
                .map(|b| b.offset)
                .eq(want.map(|b| b.offset))
        );
    }
}

#[test]
fn grouped_validates_each_selected_block() {
    let blocks = [0u8, 1, 3].map(|k| Block {
        lo: k,
        hi: k,
        offset: k.into(),
        len: 1,
        crc: crc32(&[k]),
    });
    for (bytes, expected) in [
        (vec![0, 1, 99, 3], true),
        (vec![0, 9, 2, 3], false),
        (vec![0, 1, 2, 9], false),
        (vec![0, 1, 2], false),
        (vec![0], false),
    ] {
        let mut r = BlockReader {
            side: io::Cursor::new(bytes),
            position: None,
            buf: vec![],
        };
        let mut seen = vec![];
        assert_eq!(
            r.grouped(blocks.iter(), |_, data| {
                seen.extend_from_slice(data);
                Ok(())
            })
            .is_ok(),
            expected
        );
        if expected {
            assert_eq!(seen, [0, 1, 3]);
        } else {
            assert_eq!(r.position, None);
        }
    }
}

#[test]
fn small_front_skips_noncontenders_after_replacement() -> io::Result<()> {
    let mut rows: Vec<_> = (0..4096u64).map(|k| (k, k + 9)).collect();
    rows.swap(0, 2);
    let calls = std::cell::Cell::new(0);
    incremental_front(&mut rows, 2, |_| {
        calls.set(calls.get() + 1);
        true
    })?;
    assert_eq!(calls.get(), 3);
    assert_eq!(rows, [(0, 9), (1, 10)]);
    let mut duplicate: Vec<_> = (0..4096u64).map(|k| (k, ())).collect();
    duplicate.push((4095, ()));
    assert!(incremental_front(&mut duplicate, 2, |_| true).is_err());
    Ok(())
}

#[test]
fn additive_ramp_bounds_and_idle_reset() {
    let mut ramp = HistoryRamp::new(16, 256).with_additive_step(16);
    for (removed, expected) in [(16, 32), (32, 48), (1, 24), (23, 23), (0, 16)] {
        ramp.observe(removed);
        assert_eq!(ramp.next_limit(), expected);
    }
    let mut huge = HistoryRamp::new(16, 256).with_additive_step(u64::MAX);
    huge.observe(16);
    assert_eq!(huge.next_limit(), 256);
    let mut zero = HistoryRamp::new(16, 0).with_additive_step(16);
    zero.observe(0);
    assert_eq!(zero.next_limit(), 0);
}

#[test]
fn throttle_bounds_and_resets() -> io::Result<()> {
    let mut gate = HistoryThrottle::new(2);
    let idle = |pin| {
        Ok(HistoryGc {
            oldest_active: Some(pin),
            files_removed: 0,
            bytes_reclaimed: 0,
        })
    };
    for skip in [0, 1, 2, 2] {
        assert!(gate.tick(|| idle(1))?.is_some());
        for _ in 0..skip {
            assert!(gate.tick(|| panic!())?.is_none());
        }
    }
    assert!(gate.tick(|| idle(2))?.is_some());
    assert!(gate.tick(|| idle(2))?.is_some());
    gate.reset();
    assert!(gate.tick(|| idle(2))?.is_some());
    assert!(gate.tick(|| Err(io::Error::other("failed"))).is_err());
    assert!(gate.tick(|| idle(2))?.is_some());
    assert!(
        gate.tick(|| Ok(HistoryGc {
            files_removed: 1,
            ..idle(2)?
        }))?
        .is_some()
    );
    assert!(gate.tick(|| idle(2))?.is_some());
    assert!(gate.tick(|| idle(2))?.is_some());
    let mut disabled = HistoryThrottle::default();
    for _ in 0..5 {
        assert!(disabled.tick(|| idle(1))?.is_some());
    }
    Ok(())
}
