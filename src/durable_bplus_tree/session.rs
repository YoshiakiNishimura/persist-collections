//! Opt-in pinned reads and generation-checked, coalesced writes.
use super::*;
/// How a batch partitions rewritten leaves and branches by entry count.
/// The encoded leaf byte limit can further subdivide either layout.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub enum BatchSplit {
    /// Fill each page before starting the next. Useful for sorted appends.
    #[default]
    Packed,
    /// Divide the last two pages evenly to leave room for interior inserts.
    /// Does not rebalance untouched siblings after deletions.
    Balanced,
}

use persist_collections_proof_kernel::{cache_event, cache_probe, cache_release, cache_reserve};
use std::collections::{BTreeMap, HashMap, VecDeque};
mod borrowed;

// Static dispatch removes clocks and sizing work from ordinary scans.
trait ScanProbe<K: Ord + DeserializeOwned, V: DeserializeOwned> {
    fn decode<F: SnapshotFormat>(
        &mut self,
        link: &Link<K>,
        bytes: &[u8],
    ) -> io::Result<Page<K, V>> {
        PageReader::<F>::decode_page(link, bytes)
    }
    fn read<F: SnapshotFormat>(
        &mut self,
        reader: &PageReader<F>,
        link: &Link<K>,
    ) -> io::Result<(Page<K, V>, usize)> {
        reader.read_prefix::<SMALL_RECORD_WINDOW, K, _>(link, None, &mut [], |bytes| {
            self.decode::<F>(link, bytes)
        })
    }
    fn hit(&mut self, _page: &Page<K, V>) {}
    // A probe that times pool lookups and admissions returns the start of
    // one here and is told when it ends. Others pay nothing.
    fn clock(&self) -> Option<std::time::Instant> {
        None
    }
    fn looked(&mut self, _since: Option<std::time::Instant>) {}
    fn admitted(&mut self, _since: Option<std::time::Instant>) {}
}
impl<K: Ord + DeserializeOwned, V: DeserializeOwned> ScanProbe<K, V> for () {}

pub mod capacity;
mod group;
mod memo;
pub use group::{
    CertificationWindow, ConflictReply, CowPutInbox, CowPuts, CowRangeUpdateInbox, CowRangeUpdates,
    CowTransactionInbox, CowTransactions, CowUpdateInbox, CowUpdates, IntervalSummary, RangeFold,
    SummaryPlanner, SummaryStrategy, UpdateGathering,
};
#[cfg(target_os = "linux")]
pub use group::{RedoUpdateInbox, RedoUpdates};
pub use memo::ScanMemo;

/// Cache admission policy. Byte limits charge the encoded page including
/// its length field. Rust allocation overhead and the current read are extra.
#[derive(Debug, Clone, Copy, Default, Eq, PartialEq)]
pub enum CachePolicy {
    #[default]
    Disabled,
    Branches {
        pages: usize,
        bytes: usize,
    },
    All {
        pages: usize,
        bytes: usize,
    },
}

/// Replacement order within the configured page and encoded-byte limits.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum PageEviction {
    /// One admission queue for all pages.
    #[default]
    Fifo,
    /// Keep branches ahead of leaves. A leaf must fit in the residual
    /// budget. Incoming branches evict leaves first, then oldest branches.
    BranchPriority,
}

#[derive(Default)]
struct BranchQueue {
    addresses: VecDeque<u64>,
    bytes: usize,
}

/// Counters for one read session. Each point lookup counts each page probe
/// before reading or routing, including failed attempts. Decoded-cache
/// ranges also count probes. Root seeding, bypass scans and early returns
/// before probing add no hits or misses.
/// Hits, misses and evictions saturate at
/// `u64::MAX`. Pages and encoded bytes report current occupancy exactly.
#[derive(Debug, Clone, Copy, Default, Eq, PartialEq)]
pub struct CacheStats {
    pub hits: u64,
    pub misses: u64,
    pub evictions: u64,
    pub pages: usize,
    pub bytes: usize,
}

/// Completed branch probes on the initial descent of cached range scans.
/// Counts saturate independently. Leaves, bypasses and failed reads do not count.
#[derive(Debug, Clone, Copy, Default, Eq, PartialEq)]
pub struct ScanCacheStats {
    /// Branch pages reused after checking their fences.
    pub hits: u64,
    /// Branch pages decoded from storage, even if admission was refused.
    pub misses: u64,
}

/// Direct-mapped history of leaf misses, independent of page storage.
/// Reuse within one pinned session. Clear when changing snapshots to avoid
/// stale admission hints. Even a stale mark cannot supply a page or a row.
pub struct SecondTouchFilter {
    marks: Vec<Option<u64>>,
}

impl SecondTouchFilter {
    /// Each slot remembers one full page offset. Collisions forget a mark.
    pub fn new(slots: std::num::NonZeroUsize) -> Self {
        Self {
            marks: vec![None; slots.get()],
        }
    }

    /// Consume a matching mark, or replace the slot on the first miss.
    pub fn admit(&mut self, address: u64) -> bool {
        // Fibonacci hashing, scaled to the caller's chosen number of slots.
        let hash = address.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let slot = ((u128::from(hash) * self.marks.len() as u128) >> 64) as usize;
        let mark = &mut self.marks[slot];
        let seen = *mark == Some(address);
        *mark = (!seen).then_some(address);
        seen
    }

    /// Forget all previous touches without reallocating.
    pub fn clear(&mut self) {
        self.marks.fill(None);
    }
}

type DirectSlot<K, V> = Option<(Page<K, V>, usize)>;

// Fibonacci hashing: high 11 bits for large all-page pools, 7 for
// branch-only slots. Empty tables are probed with get, never indexed.
fn direct_slot(address: u64, slots: usize) -> usize {
    (address.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> if slots == 2048 { 53 } else { 57 }) as usize
}

struct Pool<K, V> {
    // Tag and payload use the same index. Only occupied slots have
    // meaningful tags, so every u64 address remains representable.
    tags: Vec<u64>,
    direct: Vec<DirectSlot<K, V>>,
    policy: CachePolicy,
    // The root has its own lookup slot but remains in the same FIFO.
    root_address: u64,
    root_entry: Option<(Page<K, V>, usize)>,
    entries: HashMap<u64, (Page<K, V>, usize)>,
    fifo: VecDeque<u64>,
    protected: Option<Box<BranchQueue>>,
    meter: Option<Box<capacity::Meter<K, V>>>,
    // Set once a dispatcher keeps pages across paths: a cached scan then
    // descends through the branches of an all-page pool as well.
    shared: bool,
    scan: ScanCacheStats,
    stats: CacheStats,
}

impl<K, V> Pool<K, V> {
    // Check the partner even when eviction has emptied the primary.
    #[inline]
    fn resident_slot(&self, address: u64) -> Option<usize> {
        let i = direct_slot(address, self.direct.len());
        let matches =
            |index: usize| self.tags.get(index) == Some(&address) && self.direct[index].is_some();
        if matches(i) {
            Some(i)
        } else if self.direct.len() == 2048 && matches(i ^ 1) {
            Some(i ^ 1)
        } else {
            None
        }
    }

    fn admit(&mut self, address: u64, page: Page<K, V>, charge: usize) {
        let (pages, bytes) = match self.policy {
            CachePolicy::Disabled => return,
            CachePolicy::Branches { .. } if matches!(page, Page::Leaf(_)) => return,
            CachePolicy::Branches { pages, bytes } | CachePolicy::All { pages, bytes } => {
                (pages, bytes)
            }
        };
        use persist_collections_proof_kernel::{CacheAction, cache_action};
        // Only called for a miss or when seeding a new session.
        debug_assert!(if address == self.root_address {
            self.root_entry.is_none()
        } else {
            !self.entries.contains_key(&address) && self.resident_slot(address).is_none()
        });
        let branch = matches!(page, Page::Branch(_));
        let resident = if let Some(m) = &self.meter {
            let Some(size) = m.measure(&page, branch) else {
                return;
            };
            size
        } else {
            0
        };
        if let Some(q) = &self.protected
            && !branch
            && (q.addresses.len() >= pages || charge > bytes - q.bytes)
        {
            return;
        }
        loop {
            match cache_action(pages, bytes, self.stats.pages, self.stats.bytes, charge) {
                CacheAction::Bypass => return,
                CacheAction::Admit if self.meter.as_ref().is_none_or(|m| m.fits(resident)) => break,
                CacheAction::Admit | CacheAction::Evict => {}
            }
            let victim_branch = self.fifo.is_empty();
            let oldest = self
                .fifo
                .pop_front()
                .or_else(|| self.protected.as_mut()?.addresses.pop_front())
                .expect("resident eviction candidate");
            let (_, size) = if oldest == self.root_address {
                self.root_entry.take()
            } else if let Some(index) = self.resident_slot(oldest) {
                self.direct[index].take()
            } else {
                self.entries.remove(&oldest)
            }
            .expect("resident page");
            if victim_branch {
                self.protected.as_mut().expect("branch queue").bytes -= size;
            }
            if let Some(m) = &mut self.meter {
                m.release(victim_branch);
            }
            self.stats.pages -= 1;
            self.stats.bytes = cache_release(self.stats.bytes, size);
            self.stats.evictions = cache_event(self.stats.evictions);
        }
        if let Some(m) = &mut self.meter {
            m.reserve(resident, branch && self.protected.is_some());
        }
        if branch && let Some(q) = &mut self.protected {
            q.addresses.push_back(address);
            q.bytes += charge;
        } else {
            self.fifo.push_back(address);
        }
        if address == self.root_address {
            self.root_entry = Some((page, charge));
        } else {
            // Direct slots share FIFO and accounting with the overflow map.
            // A collision never displaces an existing resident.
            let wide =
                matches!(self.policy, CachePolicy::All { .. }) && pages >= 2048 && bytes >= 1 << 20;
            if self.meter.is_none() && (wide || pages >= 128 && matches!(page, Page::Branch(_))) {
                if self.direct.is_empty() {
                    self.direct
                        .resize_with(if wide { 2048 } else { 128 }, || None);
                    self.tags.resize(self.direct.len(), 0);
                }
                let index = direct_slot(address, self.direct.len());
                let index = if wide && self.direct[index].is_some() {
                    index ^ 1
                } else {
                    index
                };
                let slot = &mut self.direct[index];
                if slot.is_none() {
                    self.tags[index] = address;
                    *slot = Some((page, charge));
                } else {
                    self.entries.insert(address, (page, charge));
                }
            } else {
                self.entries.insert(address, (page, charge));
            }
        }
        self.stats.pages += 1;
        self.stats.bytes = cache_reserve(self.stats.bytes, charge);
    }
}

// Stack budget for the existing const-generic read path, independent of
// the host VM page size. Always attempt to fetch the full length field.
const MAX_READ_PREFIX: usize = 4 * 1024;

#[cfg(any(unix, test))]
fn prefix_len(
    offset: u64,
    end: u64,
    capacity: usize,
    boundary: Option<std::num::NonZeroU64>,
) -> usize {
    let limit = (capacity as u64).min(end.saturating_sub(offset));
    boundary.map_or(limit, |unit| {
        let remaining = unit.get() - offset % unit;
        limit.min(remaining.max(size_of::<u32>() as u64))
    }) as usize
}

#[cfg(all(feature = "mmap", target_os = "linux"))]
fn mapped_payload(map: &[u8], end: u64, address: u64) -> io::Result<&[u8]> {
    let offset = usize::try_from(address).map_err(|_| invalid("page offset"))?;
    let bytes = map.get(offset..).ok_or_else(|| invalid("page offset"))?;
    resident_payload(bytes, end, address)
}

fn resident_payload(bytes: &[u8], end: u64, address: u64) -> io::Result<&[u8]> {
    let header = bytes
        .first_chunk::<4>()
        .ok_or_else(|| invalid("short page header"))?;
    let len = u32::from_le_bytes(*header);
    validate_record_length(address, end, len)?;
    bytes
        .get(4..4 + len as usize)
        .ok_or_else(|| invalid("short mapped record"))
}

// Existing small-record read window shared by session and checkpoint reads.
pub(super) const SMALL_RECORD_WINDOW: usize = 512;
impl<F: SnapshotFormat> PageReader<F> {
    // Fetch small records in one positional read. Never decode past the
    // declared record, even if the buffer includes part of the next page.
    pub(super) fn read_sized<K: DeserializeOwned + Ord, V: DeserializeOwned>(
        &self,
        link: &Link<K>,
    ) -> io::Result<(Page<K, V>, usize)> {
        self.read_prefix::<SMALL_RECORD_WINDOW, K, _>(link, None, &mut [], |bytes| {
            Self::decode_page(link, bytes)
        })
    }

    fn read_prefix<const N: usize, K, R>(
        &self,
        link: &Link<K>,
        boundary: Option<std::num::NonZeroU64>,
        scratch: &mut [u8],
        decode: impl FnOnce(&[u8]) -> io::Result<R>,
    ) -> io::Result<(R, usize)> {
        const {
            assert!(N >= size_of::<u32>() && N <= MAX_READ_PREFIX);
        }
        #[cfg(all(feature = "mmap", target_os = "linux"))]
        if let Some(map) = &self.mapping {
            let payload = mapped_payload(map, self.end, link.address)?;
            return Ok((decode(payload)?, size_of::<u32>() + payload.len()));
        }
        #[cfg(unix)]
        {
            if boundary.is_some()
                && scratch.len() > MAX_READ_PREFIX
                && link.address.is_multiple_of(scratch.len() as u64)
            {
                return positioned_buffer(
                    &self.file,
                    link.address,
                    self.end,
                    scratch,
                    None,
                    decode,
                );
            }
            positioned_prefix::<N, _>(&self.file, link.address, self.end, boundary, decode)
        }
        #[cfg(not(unix))]
        {
            let _ = (boundary, scratch);
            let (_, payload) = read_record_bytes(&self.file, link.address, self.end)?;
            Ok((decode(&payload)?, payload.len() + 4))
        }
    }
}

// Borrow the already open file. Neither a shared seek position nor a
// cloned descriptor is required, even for short headers or long payloads.
#[cfg(unix)]
pub(super) fn positioned_prefix<const N: usize, R>(
    file: &File,
    address: u64,
    end: u64,
    boundary: Option<std::num::NonZeroU64>,
    decode: impl FnOnce(&[u8]) -> io::Result<R>,
) -> io::Result<(R, usize)> {
    const {
        assert!(N >= 4 && N <= MAX_READ_PREFIX);
    }
    positioned_buffer(file, address, end, &mut [0u8; N], boundary, decode)
}

#[cfg(unix)]
fn positioned_buffer<R>(
    file: &File,
    address: u64,
    end: u64,
    buf: &mut [u8],
    boundary: Option<std::num::NonZeroU64>,
    decode: impl FnOnce(&[u8]) -> io::Result<R>,
) -> io::Result<(R, usize)> {
    use std::os::unix::fs::FileExt;
    let available = prefix_len(address, end, buf.len(), boundary);
    if available < 4 {
        return Err(invalid(
            "record header is outside the published page region",
        ));
    }
    let mut n = loop {
        match file.read_at(&mut buf[..available], address) {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            result => break result?,
        }
    };
    if n < 4 {
        file.read_exact_at(&mut buf[n..4], address + n as u64)?;
        n = 4;
    }
    let length = u32::from_le_bytes(buf[..4].try_into().unwrap());
    let size = length as usize;
    validate_record_length(address, end, length)?;
    if size <= n - 4 {
        return Ok((decode(&buf[4..4 + size])?, size + 4));
    }
    let mut stack;
    let mut heap;
    let payload = if size <= 2048 {
        stack = [0u8; 2048];
        &mut stack[..size]
    } else {
        heap = vec![0; size];
        &mut heap[..]
    };
    let prefix = n - 4;
    payload[..prefix].copy_from_slice(&buf[4..n]);
    file.read_exact_at(&mut payload[prefix..], address + n as u64)?;
    Ok((decode(payload)?, size + 4))
}

/// Reuse one estimate per tree and workload region. Only complete interior
/// leaves from the last successful informative scan are sampled. A generation
/// change discards the estimate; unrelated trees can share generation numbers.
pub struct LeafDensity {
    unit: std::num::NonZeroUsize,
    prior: std::num::NonZeroUsize,
    estimate: Option<(u64, std::num::NonZeroUsize)>,
}

// Delay one leaf so both boundary leaves are excluded. Commit only
// when the entire range has been read without a decoding or I/O error.
#[derive(Default)]
struct InteriorLeaves {
    seen: usize,
    previous: usize,
    total: u128,
}
impl InteriorLeaves {
    fn observe(&mut self, rows: usize) {
        if self.seen >= 2 {
            self.total += self.previous as u128;
        }
        self.seen += 1;
        self.previous = rows;
    }
    fn publish(&self, version: u64, density: &mut LeafDensity) {
        if self.seen > 2 {
            density.estimate =
                std::num::NonZeroUsize::new((self.total / (self.seen - 2) as u128) as usize)
                    .map(|n| (version, n));
        } else if density.estimate.is_some_and(|e| e.0 != version) {
            density.estimate = None;
        }
    }
}

impl LeafDensity {
    pub fn new(unit: std::num::NonZeroUsize, prior: std::num::NonZeroUsize) -> Self {
        Self {
            unit,
            prior,
            estimate: None,
        }
    }

    pub fn predict(&self, generation: u64) -> std::num::NonZeroUsize {
        self.estimate
            .filter(|e| e.0 == generation)
            .map_or(self.prior, |e| e.1)
    }
}

/// Caller-owned scratch space for repeated range visits. Capacities are
/// fixed at construction. Only allocations are reused, never cached records.
/// Previous bytes are not securely erased. Drop to release both buffers.
pub struct ScanBuffers<const PREFETCH: bool = false> {
    primary_budget: usize,
    start_aligned: bool,
    primary: RangeWindow<PREFETCH>,
    secondary: Option<RangeWindow<false>>,
}

fn planned_window(
    rows: usize,
    rows_per_leaf: std::num::NonZeroUsize,
    unit: std::num::NonZeroUsize,
    budget: usize,
) -> usize {
    if rows == 0 {
        return 0;
    }
    let leaves = 1 + (rows - 1).div_ceil(rows_per_leaf.get());
    leaves.min(budget / unit) * unit.get()
}

impl LeafDensity {
    pub(crate) fn window(&self, generation: u64, rows: usize, budget: usize) -> usize {
        planned_window(rows, self.predict(generation), self.unit, budget)
    }
}

impl ScanBuffers<false> {
    /// Resize the fixed read window without reallocating. Supply an estimated
    /// result count, observed rows per leaf and physical layout unit. Budget
    /// one partial starting leaf in the worst case, then whole units. Zero
    /// rows or a budget below one unit disables speculation, never traversal.
    /// Returns the planned bytes. Replan before each differently sized scan.
    pub fn plan_range(
        &mut self,
        rows: usize,
        rows_per_leaf: std::num::NonZeroUsize,
        unit: std::num::NonZeroUsize,
    ) -> usize {
        let bytes = planned_window(rows, rows_per_leaf, unit, self.primary_budget);
        self.primary.initial = bytes;
        self.primary.limit = bytes;
        self.primary.boundary = std::num::NonZeroU64::new(unit.get() as u64);
        self.start_aligned = bytes != 0;
        bytes
    }

    /// Fixed windows as in ReadSession::try_visit_range_dual.
    pub fn dual(leaf_bytes: usize, secondary_bytes: usize) -> io::Result<Self> {
        Self::allocate(leaf_bytes, leaf_bytes, secondary_bytes)
    }
}

impl ScanBuffers<true> {
    /// Growing windows and Linux hints as in ReadSession::try_visit_range_streaming.
    pub fn streaming(leaf_bytes: usize, secondary_bytes: usize) -> io::Result<Self> {
        Self::adaptive_dual(4096, leaf_bytes, secondary_bytes)
    }
}

impl<const PREFETCH: bool> ScanBuffers<PREFETCH> {
    /// On a branch-cached descent, fill the initial window at aligned
    /// misses. Requires with_leaf_boundary. Aligned branches may also
    /// trigger speculative I/O. Only pages reached by real links are used.
    pub fn with_aligned_descent(mut self, enabled: bool) -> Self {
        self.start_aligned = enabled;
        self
    }

    /// Permit a refill when the next tree link lands on the first physical
    /// boundary after a leaf. This never synthesizes a page address.
    /// Padding may be fetched but is not decoded as a record. None restores
    /// exact adjacency. Use the same unit as with_leaf_boundary.
    pub fn with_leaf_boundary(mut self, unit: Option<std::num::NonZeroU64>) -> Self {
        self.primary.boundary = unit;
        self
    }

    /// Grow the primary window on contiguous refills, restarting at the
    /// chosen width on each scan. The initial size is clamped to the leaf
    /// budget with a minimum of four bytes when possible. A smaller budget
    /// falls back to ordinary page reads. Zero secondary bytes disables it.
    /// Select `ScanBuffers::<false>` for no hints, or `<true>` for best-effort
    /// Linux WILLNEED at the full leaf width. Budgets are additive.
    /// For compact branches, try `ScanBuffers::<false>::adaptive_dual(4096, 256 * 1024, 4096)`.
    /// Larger secondary windows can read unused bytes on scattered branch misses.
    pub fn adaptive_dual(
        initial: usize,
        leaf_bytes: usize,
        secondary_bytes: usize,
    ) -> io::Result<Self> {
        Self::allocate(initial.max(4).min(leaf_bytes), leaf_bytes, secondary_bytes)
    }

    fn allocate(initial: usize, limit: usize, secondary: usize) -> io::Result<Self> {
        Ok(Self {
            primary: RangeWindow::new(initial, limit)?,
            primary_budget: limit,
            start_aligned: false,
            secondary: (secondary != 0)
                .then(|| RangeWindow::new(secondary, secondary))
                .transpose()?,
        })
    }
}

// Only the valid prefix belongs to the current scan.
struct RangeWindow<const PREFETCH: bool> {
    initial: usize,
    limit: usize,
    bytes: Vec<u8>,
    start: u64,
    valid: usize,
    next_leaf: Option<u64>,
    boundary: Option<std::num::NonZeroU64>,
}

// Speculative reads can be short. Only the returned prefix is valid.
fn read_window(file: &File, address: u64, buf: &mut [u8]) -> io::Result<usize> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::FileExt;
        file.read_at(buf, address)
    }
    #[cfg(not(unix))]
    {
        let mut file = file;
        file.seek(SeekFrom::Start(address))?;
        file.read(buf)
    }
}

impl<const PREFETCH: bool> RangeWindow<PREFETCH> {
    fn adjacent(&self, address: u64) -> bool {
        self.next_leaf.is_some_and(|end| {
            end == address
                || self
                    .boundary
                    .is_some_and(|unit| end.checked_next_multiple_of(unit.get()) == Some(address))
        })
    }

    fn new(initial: usize, limit: usize) -> io::Result<Self> {
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(limit).map_err(io::Error::other)?;
        Ok(Self {
            initial,
            limit,
            bytes,
            start: 0,
            valid: 0,
            next_leaf: None,
            boundary: None,
        })
    }

    fn reset(&mut self) {
        self.start = 0;
        self.valid = 0;
        self.next_leaf = None;
    }

    fn payload(&self, address: u64) -> Option<&[u8]> {
        let offset = usize::try_from(address.checked_sub(self.start)?).ok()?;
        let tail = self.bytes[..self.valid].get(offset..)?;
        let n = u32::from_le_bytes(tail.get(..4)?.try_into().ok()?) as usize;
        (n > 0 && n <= MAX_RECORD_BYTES).then_some(())?;
        tail.get(4..4 + n)
    }

    fn read_initial<K: Ord + DeserializeOwned, V: DeserializeOwned, F: SnapshotFormat>(
        &mut self,
        reader: &PageReader<F>,
        link: &Link<K>,
        probe: &mut impl ScanProbe<K, V>,
    ) -> io::Result<(Page<K, V>, usize)> {
        if let Some(payload) = self.payload(link.address) {
            return Ok((probe.decode::<F>(link, payload)?, payload.len() + 4));
        }
        let count = reader
            .end
            .saturating_sub(link.address)
            .min(self.initial as u64) as usize;
        if count >= 4 {
            self.valid = 0;
            self.bytes.resize(count, 0);
            if let Ok(n) = read_window(&reader.file, link.address, &mut self.bytes) {
                self.start = link.address;
                self.valid = n;
                if let Some(payload) = self.payload(link.address) {
                    return Ok((probe.decode::<F>(link, payload)?, payload.len() + 4));
                }
            }
        }
        probe.read(reader, link)
    }

    fn read<K: Ord + DeserializeOwned, V: DeserializeOwned, F: SnapshotFormat>(
        &mut self,
        reader: &PageReader<F>,
        link: &Link<K>,
        secondary: Option<&mut RangeWindow<false>>,
    ) -> io::Result<Page<K, V>> {
        self.read_charged(reader, link, secondary, &mut ())
            .map(|(page, _)| page)
    }

    fn read_charged<K: Ord + DeserializeOwned, V: DeserializeOwned, F: SnapshotFormat>(
        &mut self,
        reader: &PageReader<F>,
        link: &Link<K>,
        secondary: Option<&mut RangeWindow<false>>,
        probe: &mut impl ScanProbe<K, V>,
    ) -> io::Result<(Page<K, V>, usize)> {
        if let Some(payload) = self.payload(link.address) {
            return Ok((probe.decode::<F>(link, payload)?, payload.len() + 4));
        }
        // Interleaved branch reads must not evict the leaf run. Refill
        // only for a contiguous successor or an incomplete window tail.
        let adjacent = self.adjacent(link.address);
        let at_tail = link
            .address
            .checked_sub(self.start)
            .is_some_and(|offset| self.valid > 0 && offset <= self.valid as u64);
        if !adjacent && !at_tail {
            let (page, size) = match secondary {
                // Keep the initial descent small. A leaf successor or a
                // populated primary window signals a continuing scan.
                Some(other) if self.next_leaf.is_some() || self.valid != 0 => {
                    other.read_initial(reader, link, probe)?
                }
                _ => probe.read(reader, link)?,
            };
            if matches!(page, Page::Leaf(_)) {
                self.next_leaf = link.address.checked_add(size as u64);
            }
            return Ok((page, size));
        }
        self.next_leaf = None;
        // Grow only after exhausting a contiguous window. Interleaved
        // branch reads leave it intact, a new leaf run starts small again.
        let target = if at_tail {
            self.valid.saturating_mul(2).clamp(self.initial, self.limit)
        } else {
            self.initial
        };
        let count = reader.end.saturating_sub(link.address).min(target as u64) as usize;
        // The session pins an immutable extent. Preserve the incomplete
        // record prefix, even when the next read grows the window.
        let kept = if at_tail {
            let offset = (link.address - self.start) as usize;
            let len = (self.valid - offset).min(count);
            self.bytes.copy_within(offset..offset + len, 0);
            len
        } else {
            0
        };
        self.valid = 0;
        // Reservation precedes callbacks, but a short scan may never refill.
        // Initialize only the prefix passed to Read, never stale tail bytes.
        if count > self.bytes.len() {
            self.bytes.resize(count, 0);
        }
        if count >= 4
            && kept < count
            && let Ok(read) = read_window(
                &reader.file,
                link.address + kept as u64,
                &mut self.bytes[kept..count],
            )
        {
            let n = kept + read;
            #[cfg(target_os = "linux")]
            if PREFETCH && n == count && target == self.limit {
                // n is bounded by the remaining published bytes. Never
                // pass a zero length (which would advise through EOF).
                let next = link.address + n as u64;
                if let Some(len) = std::num::NonZeroU64::new((reader.end - next).min(n as u64)) {
                    use rustix::fs::{Advice, fadvise};
                    let _ = fadvise(&reader.file, next, Some(len), Advice::WillNeed);
                }
            }
            self.start = link.address;
            self.valid = n;
            if let Some(payload) = self.payload(link.address) {
                return Ok((probe.decode::<F>(link, payload)?, payload.len() + 4));
            }
        }
        let (_, payload) = read_record_bytes(&reader.file, link.address, reader.end)?;
        Ok((probe.decode::<F>(link, &payload)?, payload.len() + 4))
    }
}

type Capture<K, V, F> = (ReadSession<K, V, F>, Option<(File, File)>);

#[cfg(target_os = "linux")]
pub(super) struct BaseHandles {
    owner: std::sync::Arc<()>,
    generation: u64,
    file: std::sync::Arc<File>,
    guard: std::sync::Arc<File>,
}

/// A stable root and page prefix. Normal snapshots allow concurrent publication.
pub struct ReadSession<K, V, F> {
    // Non-positional readers share a file offset across cursors.
    #[cfg(not(unix))]
    cursor_lock: std::sync::Mutex<()>,
    committed_tail: Vec<u8>,
    aligned_read: Vec<u8>,
    state: State<K>,
    pages: Option<PageReader<F>>,
    pool: Pool<K, V>,
    _lock: Option<std::sync::Arc<File>>,
}

#[cfg(unix)]
impl<K, V, F> ReadSession<K, V, F> {
    /// Retain up to `budget` bytes ending at this session's committed extent.
    /// Sorted bulk loads place branch levels last. Later updates may scatter
    /// them. This opt-in buffer is additional to the decoded page cache.
    /// Point descents consult it on cache misses before mapping or file I/O.
    /// A record beginning before the buffer uses the ordinary path in full.
    /// Returns the bytes retained. Zero or a failed replacement disables it.
    pub fn cache_committed_tail(&mut self, budget: usize) -> io::Result<usize> {
        use std::os::unix::fs::FileExt;
        self.committed_tail = Vec::new();
        let Some(reader) = &self.pages else {
            return Ok(0);
        };
        let size = budget.min(usize::try_from(reader.end).unwrap_or(usize::MAX));
        if size == 0 {
            return Ok(0);
        }
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(size).map_err(io::Error::other)?;
        bytes.resize(size, 0);
        reader
            .file
            .read_exact_at(&mut bytes, reader.end - size as u64)?;
        self.committed_tail = bytes;
        Ok(size)
    }

    /// Opt into a reusable first read on aligned, boundary-aware cache misses.
    /// Pass the physical layout unit used for loading, including the header.
    /// This can read past a record, never past the pinned publication.
    /// Mappings bypass this buffer. It is separate from the cache budget.
    /// Returns false and restores ordinary reads on zero, small or over-budget
    /// units, or allocation failure. Dropping the buffer does not erase bytes.
    pub fn configure_aligned_reads(&mut self, unit: usize, budget: usize) -> bool {
        self.aligned_read = Vec::new();
        if unit <= MAX_READ_PREFIX || unit > budget || unit > MAX_RECORD_BYTES.saturating_add(4) {
            return false;
        }
        if self.aligned_read.try_reserve_exact(unit).is_err() {
            return false;
        }
        self.aligned_read.resize(unit, 0);
        true
    }
}

#[cfg(all(feature = "mmap", target_os = "linux"))]
impl<K, V, F> ReadSession<K, V, F> {
    /// Read session page misses directly from the published prefix. Empty trees are a no-op.
    /// Mapping faults (including storage errors) may terminate the process with SIGBUS.
    ///
    /// # Safety
    /// Ensure the file prefix remains immutable and is never truncated or hole-punched
    /// until the mapping is disabled or dropped. All writers must respect the arena pin.
    /// Use ordinary positioned reads if external modification is possible.
    pub unsafe fn map_committed(&mut self, pattern: AccessPattern) -> io::Result<()> {
        if let Some(reader) = &mut self.pages {
            let len = usize::try_from(reader.end).map_err(|_| invalid("mapping too large"))?;
            if reader.file.metadata()?.len() < reader.end {
                return Err(invalid("short page file"));
            }
            // SAFETY: caller guarantees immutability. pages drops before the session guard.
            let map = unsafe {
                memmap2::MmapOptions::new()
                    .len(len)
                    .map(reader.file.as_ref())?
            };
            map.advise(Self::mapping_advice(pattern))?;
            reader.mapping = Some(map.into());
        }
        Ok(())
    }

    fn mapping_advice(pattern: AccessPattern) -> memmap2::Advice {
        match pattern {
            AccessPattern::Normal => memmap2::Advice::Normal,
            AccessPattern::Random => memmap2::Advice::Random,
            AccessPattern::Sequential => memmap2::Advice::Sequential,
        }
    }

    /// Change readahead on the existing mapping without remapping or
    /// invalidating borrowed indexes. This affects all users of that mapping.
    /// Empty sessions are a no-op. Positioned reads use [Self::advise_access].
    ///
    /// For a contiguous sorted load, map with sequential advice before
    /// building a directory. Switch to random access for independent probes.
    /// Fragmented trees may benefit from different advice.
    ///
    /// ```no_run
    /// # #[cfg(all(feature = "postcard", feature = "mmap", target_os = "linux"))]
    /// # fn example() -> std::io::Result<()> {
    /// use persist_collections::{AccessPattern, BinaryValue, Postcard, ReadSession};
    /// fn probe(view: &ReadSession<u64, BinaryValue, Postcard>, budget: usize)
    ///     -> std::io::Result<Option<Vec<u8>>> {
    ///     // The caller already mapped and pinned the immutable file prefix.
    ///     view.advise_mapping(AccessPattern::Sequential)?;
    ///     let built = view.mapped_leaf_index(budget);
    ///     view.advise_mapping(AccessPattern::Random)?;
    ///     let index = built?.ok_or_else(|| std::io::Error::other("index budget exceeded"))?;
    ///     Ok(index.get(&42)?.map(<[u8]>::to_vec))
    /// }
    /// # Ok(())
    /// # }
    /// ```
    pub fn advise_mapping(&self, pattern: AccessPattern) -> io::Result<()> {
        if let Some(reader) = &self.pages {
            let map = reader
                .mapping
                .as_ref()
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "no active mapping"))?;
            map.advise(Self::mapping_advice(pattern))?;
        }
        Ok(())
    }

    /// Resume positioned reads, preserving the pinned version and cache.
    pub fn use_positioned_reads(&mut self) {
        if let Some(reader) = &mut self.pages {
            reader.mapping = None;
        }
    }
}

impl<K, V, F> DurableBPlusTree<K, V, F>
where
    K: Clone + Ord + DeserializeOwned + Serialize,
    V: DeserializeOwned + Serialize,
    F: SnapshotFormat,
{
    // Duplicate only the Linux arena lock, whose lifetime extends through
    // the last descriptor. Independently open the immutable page prefix so
    // seek/read positions cannot race. Never consult the moving anchor.
    #[cfg(target_os = "linux")]
    pub(super) fn fork_redo_pin(
        &self,
        pin: &ReadSession<K, V, F>,
        policy: CachePolicy,
    ) -> io::Result<ReadSession<K, V, F>> {
        let state = pin.state.clone();
        let guard = pin
            ._lock
            .as_deref()
            .map(File::try_clone)
            .transpose()?
            .map(Into::into);
        let pages = pin
            .pages
            .as_ref()
            .map(|_| PageReader::open(&self.directory, state.arena, state.end))
            .transpose()?;
        Ok(Self::session_from_snapshot(
            LoadedSnapshot {
                state,
                pages,
                root: None,
            },
            policy,
            guard,
        ))
    }

    // Linux session reads use positional I/O only. Keep the same arena
    // guard until the last view drops, with independent caches and no mmap.
    #[cfg(target_os = "linux")]
    pub(super) fn share_redo_pin(
        pin: &ReadSession<K, V, F>,
        policy: CachePolicy,
    ) -> ReadSession<K, V, F> {
        let pages = pin.pages.as_ref().map(|p| PageReader {
            file: p.file.clone(),
            end: p.end,
            format: PhantomData,
            #[cfg(feature = "mmap")]
            mapping: None,
        });
        Self::session_from_snapshot(
            LoadedSnapshot {
                state: pin.state.clone(),
                pages,
                root: None,
            },
            policy,
            pin._lock.clone(),
        )
    }

    // Only the exclusive redo owner can advance this base. Never reuse
    // these handles for an ordinary tree with independent writers.
    #[cfg(target_os = "linux")]
    pub(super) fn share_current_base(
        &self,
        owner: &std::sync::Arc<()>,
        cache: &mut Option<BaseHandles>,
        policy: CachePolicy,
    ) -> io::Result<ReadSession<K, V, F>> {
        if let Some(hit) = cache.as_ref().filter(|h| {
            std::sync::Arc::ptr_eq(owner, &h.owner) && h.generation == self.generation()
        }) {
            let pages = Some(PageReader {
                file: hit.file.clone(),
                end: self.state.end,
                format: PhantomData,
                #[cfg(feature = "mmap")]
                mapping: None,
            });
            return Ok(Self::session_from_snapshot(
                LoadedSnapshot {
                    state: self.state.clone(),
                    pages,
                    root: None,
                },
                policy,
                Some(hit.guard.clone()),
            ));
        }
        *cache = None;
        let view = self.read_session(policy)?;
        if let (Some(pages), Some(guard)) = (&view.pages, &view._lock) {
            *cache = Some(BaseHandles {
                owner: owner.clone(),
                generation: view.state.generation,
                file: pages.file.clone(),
                guard: guard.clone(),
            });
        }
        Ok(view)
    }

    /// Pin this handle's generation. A stale handle returns WouldBlock.
    /// Append-only publication can proceed. Compaction defers deletion and
    /// returns WouldBlock if its destination still has a reader.
    ///
    /// ```no_run
    /// # #[cfg(feature = "postcard")]
    /// # fn example() -> std::io::Result<()> {
    /// use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
    /// let mut db = DurableBPlusTree::<u64,u64,Postcard>::open("stock", 1)?;
    /// let mut before = db.read_session(CachePolicy::Disabled)?;
    /// let mut tx = db.begin_snapshot_write(CachePolicy::All { pages: 16, bytes: 65536 })?;
    /// let current = tx.get(&7)?.unwrap_or_default();
    /// tx.put(7, current.saturating_add(1));
    /// tx.commit()?;
    /// assert_eq!(before.get(&7)?.unwrap_or_default(), current);
    /// # Ok(())
    /// # }
    /// ```
    pub fn read_session(&self, policy: CachePolicy) -> io::Result<ReadSession<K, V, F>> {
        self.capture::<false>(policy, false, false)
            .map(|(session, _)| session)
    }
    /// Pin a version with independent admission and eviction choices.
    /// Even the protected branches count against both capacity limits.
    pub fn read_session_with_eviction(
        &self,
        policy: CachePolicy,
        eviction: PageEviction,
    ) -> io::Result<ReadSession<K, V, F>> {
        let mut session = self.read_session(policy)?;
        if eviction == PageEviction::BranchPriority && matches!(policy, CachePolicy::All { .. }) {
            // At capture only the root can have been admitted.
            let pool = &mut session.pool;
            let mut q = BranchQueue::default();
            if let Some((Page::Branch(_), size)) = &pool.root_entry {
                q.addresses = std::mem::take(&mut pool.fifo);
                q.bytes = *size;
            }
            pool.protected = Some(Box::new(q));
        }
        Ok(session)
    }

    /// Hold the shared anchor lock until drop. Drop before any write to this tree.
    pub fn locked_session(&self, policy: CachePolicy) -> io::Result<ReadSession<K, V, F>> {
        self.capture::<false>(policy, true, false)
            .map(|(session, _)| session)
    }
    fn capture<const LATEST: bool>(
        &self,
        policy: CachePolicy,
        blocking: bool,
        history: bool,
    ) -> io::Result<Capture<K, V, F>> {
        let lock = shared_anchor(&self.directory)?;
        let LoadedSnapshot { state, pages, root } =
            read_snapshot::<K, V, F>(&self.directory, self.schema)?;
        if !LATEST
            && !persist_collections_proof_kernel::same_snapshot(
                self.generation(),
                self.state.arena,
                self.state.end,
                state.generation,
                state.arena,
                state.end,
            )
        {
            return Err(io::Error::new(
                io::ErrorKind::WouldBlock,
                "refresh stale generation",
            ));
        }
        // Never expose a stale pin to a sweep between validation and capture.
        let subscription = if history {
            Some(history::subscribe_locked(
                &self.directory,
                state.generation,
                &lock,
            )?)
        } else {
            None
        };
        let guard = if blocking {
            Some(lock)
        } else if pages.is_some() || history {
            let pin = pin_file(&self.directory, state.arena)?;
            pin.lock_shared()?;
            drop(lock);
            Some(pin)
        } else {
            None
        };
        Ok((
            Self::session_from_snapshot(
                LoadedSnapshot { state, pages, root },
                policy,
                guard.map(Into::into),
            ),
            subscription,
        ))
    }

    fn session_from_snapshot(
        snapshot: LoadedSnapshot<K, V, F>,
        policy: CachePolicy,
        guard: Option<std::sync::Arc<File>>,
    ) -> ReadSession<K, V, F> {
        let LoadedSnapshot { state, pages, root } = snapshot;
        let mut pool = Pool {
            policy,
            root_address: state.root.as_ref().map_or(0, |link| link.address),
            root_entry: None,
            tags: Vec::new(),
            direct: Vec::new(),
            entries: HashMap::new(),
            fifo: VecDeque::new(),
            protected: None,
            meter: None,
            shared: false,
            scan: ScanCacheStats::default(),
            stats: CacheStats::default(),
        };
        if let (Some(link), Some((page, size))) = (&state.root, root) {
            pool.admit(link.address, page, size);
        }
        ReadSession {
            #[cfg(not(unix))]
            cursor_lock: std::sync::Mutex::new(()),
            committed_tail: Vec::new(),
            aligned_read: Vec::new(),
            state,
            pages,
            pool,
            _lock: guard,
        }
    }

    /// Read one stable version plus staged changes. Commit checks the whole generation.
    pub fn begin_snapshot_write(
        &mut self,
        policy: CachePolicy,
    ) -> io::Result<WriteBatch<'_, K, V, F>> {
        let snapshot = Some(self.read_session(policy)?);
        Ok(WriteBatch {
            tree: self,
            snapshot,
            changes: BTreeMap::new(),
        })
    }

    /// Stage changes against the current generation. Dropping the batch aborts it.
    pub fn begin_write(&mut self) -> WriteBatch<'_, K, V, F> {
        WriteBatch {
            tree: self,
            snapshot: None,
            changes: BTreeMap::new(),
        }
    }
}

enum Route<L, V> {
    Next(L),
    Value(V),
}

fn range_child<'a, K: Clone + Ord>(
    children: &'a [Link<K>],
    first: &K,
    last: &K,
    siblings: &mut Vec<Link<K>>,
) -> Route<&'a Link<K>, ()> {
    let start = child_index(children, first);
    let end = children.partition_point(|child| &child.first <= last);
    if start >= end {
        return Route::Value(());
    }
    siblings.extend(children[start + 1..end].iter().rev().cloned());
    Route::Next(&children[start])
}

fn leaf_bounds<K: Ord, V>(entries: &[(K, V)], first: &K, last: &K) -> std::ops::Range<usize> {
    let start = entries.partition_point(|(k, _)| k < first);
    let end = entries.partition_point(|(k, _)| k <= last);
    start..end
}

fn check_fence<K: Ord, V>(page: &Page<K, V>, link: &Link<K>) -> io::Result<()> {
    if !page.matches_fence(link) {
        return Err(invalid("inconsistent cached fence key"));
    }
    Ok(())
}

// Only after checking the current link, either here on a hit or in
// decode_page on both read_sized paths. No cache mutation intervenes.
fn route_validated<'a, K: Ord + Clone, V: Clone>(
    page: &'a Page<K, V>,
    key: &K,
) -> Route<&'a Link<K>, Option<V>> {
    match page {
        Page::Leaf(rows) => Route::Value(
            rows.binary_search_by(|(k, _)| k.cmp(key))
                .ok()
                .map(|i| rows[i].1.clone()),
        ),
        Page::Branch(children) => Route::Next(&children[child_index(children, key)]),
    }
}

impl<K, V, F> ReadSession<K, V, F>
where
    K: Clone + Ord + DeserializeOwned,
    V: DeserializeOwned + Clone,
    F: SnapshotFormat,
{
    /// Best-effort Linux point read hints for a caller-bounded key window.
    /// Follow resident branches only. Issue at most one WillNeed per key,
    /// clipped to the current unit and published end. Supply the host page
    /// size as unit. The kernel controls actual residency and I/O scheduling.
    /// Returns accepted hints, not completed reads. No lookup or admission.
    #[cfg(target_os = "linux")]
    pub fn prefetch_keys(&self, keys: &[K], unit: std::num::NonZeroU64) -> usize {
        self.prefetch_missing(keys, |addr| unit.get() - addr % unit)
    }

    /// Request a caller-sized prefix at each first uncached record, even
    /// across OS page boundaries. For dense leaves, use an estimated encoded
    /// record length including its header. No header reads or cache admission.
    /// Speculation may include neighboring records, never bytes beyond the
    /// published snapshot. Returns accepted Linux hints, not completed reads.
    #[cfg(target_os = "linux")]
    pub fn prefetch_key_prefixes(&self, keys: &[K], bytes: std::num::NonZeroU64) -> usize {
        self.prefetch_missing(keys, |_| bytes.get())
    }

    /// Plan a single budget across the entire batch without reading headers
    /// or issuing hints. Uses only the current resident routing information.
    /// A missing branch can stand for many keys. Supply the OS page size.
    #[cfg(target_os = "linux")]
    pub fn plan_key_prefixes(
        &self,
        keys: &[K],
        unit: std::num::NonZeroU64,
        prefix: std::num::NonZeroU64,
        bytes: u64,
    ) -> PrefixPlan<'_> {
        let mut plan = PrefixPlan {
            file: self.pages.as_ref().map(|r| r.file.as_ref()),
            ranges: Vec::new(),
            pages: 0,
        };
        if bytes < unit.get() {
            return plan;
        }
        self.prefix_ranges(
            keys,
            unit,
            prefix,
            bytes,
            &mut Vec::new(),
            |start, len, pages| {
                plan.ranges.push((start, len));
                plan.pages += pages;
            },
        );
        plan
    }

    /// Merge overlapping and adjacent OS pages for one key window.
    /// Charge each distinct page once, including a partial final page.
    /// Prefer lower offsets when the budget runs out. Returns the number
    /// of accepted ranges, not pages. The budget covers requested pages,
    /// not actual kernel readahead or outstanding work in other windows.
    #[cfg(target_os = "linux")]
    pub fn prefetch_bounded_prefixes(
        &self,
        keys: &[K],
        unit: std::num::NonZeroU64,
        prefix: std::num::NonZeroU64,
        bytes: u64,
    ) -> usize {
        self.prefetch_ranges(keys, unit, prefix, bytes, &mut Vec::new())
    }

    #[cfg(target_os = "linux")]
    fn prefetch_ranges(
        &self,
        keys: &[K],
        unit: std::num::NonZeroU64,
        prefix: std::num::NonZeroU64,
        bytes: u64,
        ranges: &mut Vec<(u64, u64)>,
    ) -> usize {
        use rustix::fs::{Advice, fadvise};
        let Some(reader) = &self.pages else { return 0 };
        if bytes < unit.get() {
            return 0;
        }
        let mut accepted = 0;
        self.prefix_ranges(keys, unit, prefix, bytes, ranges, |start, len, _| {
            accepted +=
                usize::from(fadvise(&reader.file, start, Some(len), Advice::WillNeed).is_ok());
        });
        accepted
    }

    #[cfg(target_os = "linux")]
    fn prefix_ranges(
        &self,
        keys: &[K],
        unit: std::num::NonZeroU64,
        prefix: std::num::NonZeroU64,
        bytes: u64,
        ranges: &mut Vec<(u64, u64)>,
        mut emit: impl FnMut(u64, std::num::NonZeroU64, u64),
    ) {
        let Some(reader) = &self.pages else { return };
        ranges.clear();
        self.visit_missing(
            keys,
            |_| prefix.get(),
            |address, len| {
                ranges.push((address / unit, (address + len.get() - 1) / unit + 1));
            },
        );
        merge_hint_pages(ranges, bytes / unit, |lo, hi| {
            let start = lo * unit.get();
            let end = reader.end.min(hi.saturating_mul(unit.get()));
            if let Some(len) = std::num::NonZeroU64::new(end - start) {
                emit(start, len, hi - lo);
            }
        });
    }

    #[cfg(target_os = "linux")]
    fn prefetch_missing(&self, keys: &[K], width: impl Fn(u64) -> u64) -> usize {
        use rustix::fs::{Advice, fadvise};
        let Some(reader) = &self.pages else { return 0 };
        let mut accepted = 0;
        self.visit_missing(keys, width, |address, len| {
            accepted +=
                usize::from(fadvise(&reader.file, address, Some(len), Advice::WillNeed).is_ok());
        });
        accepted
    }

    #[cfg(all(target_os = "linux", feature = "postcard"))]
    fn visit_hints(
        &self,
        keys: &[K],
        unit: std::num::NonZeroU64,
        visit: impl FnMut(u64, std::num::NonZeroU64),
    ) {
        self.visit_missing(keys, |addr| unit.get() - addr % unit, visit);
    }

    #[cfg(target_os = "linux")]
    fn visit_missing(
        &self,
        keys: &[K],
        width: impl Fn(u64) -> u64,
        mut visit: impl FnMut(u64, std::num::NonZeroU64),
    ) {
        let (Some(reader), Some(root)) = (&self.pages, &self.state.root) else {
            return;
        };

        for key in keys {
            if key < &root.first {
                continue;
            }
            let mut link = root;
            // Bound speculative routing even for malformed cycles.
            for _ in 0..=self.pool.stats.pages {
                let address = link.address;
                let entry = if address == self.pool.root_address {
                    self.pool.root_entry.as_ref()
                } else if let Some(i) = self.pool.resident_slot(address) {
                    self.pool.direct[i].as_ref()
                } else {
                    self.pool.entries.get(&address)
                };
                match entry {
                    Some((Page::Branch(children), _)) if !children.is_empty() => {
                        link = &children[child_index(children, key)];
                    }
                    Some(_) => break,
                    None => {
                        let len = reader.end.saturating_sub(address).min(width(address));
                        if let Some(len) = std::num::NonZeroU64::new(len) {
                            visit(address, len);
                        }
                        break;
                    }
                }
            }
        }
    }

    /// Ask Linux to tune readahead for this session's file description.
    /// Applies to subsequent point and range reads. The kernel may ignore
    /// the hint. Empty trees have no file to advise.
    #[cfg(target_os = "linux")]
    pub fn advise_access(&self, pattern: AccessPattern) -> io::Result<()> {
        use rustix::fs::{Advice, fadvise};
        if let Some(reader) = &self.pages {
            let hint = match pattern {
                AccessPattern::Normal => Advice::Normal,
                AccessPattern::Random => Advice::Random,
                AccessPattern::Sequential => Advice::Sequential,
            };
            fadvise(&reader.file, 0, None, hint)?;
        }
        Ok(())
    }

    /// Generation captured when opening this view.
    pub fn generation(&self) -> u64 {
        self.state.generation
    }

    /// Occupancy and lookup counters since this session was opened.
    pub fn stats(&self) -> CacheStats {
        self.pool.stats
    }

    /// Cumulative initial branch probes for cached scans on this pinned version.
    /// These do not contribute to the lookup counts in [Self::stats].
    pub fn scan_cache_stats(&self) -> ScanCacheStats {
        self.pool.scan
    }
    /// Same byte budget as the visitor, per active cursor.
    pub const DEFAULT_CURSOR_WINDOW: usize = DEFAULT_VISIT_WINDOW;

    // Decoding checks nonempty pages, fences, intra-leaf order and decreasing
    // child offsets. Compare adjacent leaves once before exposing their rows.
    fn pinned_reader(
        &self,
        window_bytes: usize,
    ) -> impl FnMut(&Link<K>) -> io::Result<Page<K, V>> + '_ {
        #[cfg(unix)]
        let mut window = None;
        #[cfg(not(unix))]
        let _ = window_bytes;
        let mut prior: Option<K> = None;
        move |link| {
            let reader = self
                .pages
                .as_ref()
                .ok_or_else(|| invalid("missing page file"))?;
            #[cfg(unix)]
            let page = {
                let active = window.get_or_insert_with(|| {
                    #[cfg(all(feature = "mmap", target_os = "linux"))]
                    if reader.mapping.is_some() {
                        return None;
                    }
                    if window_bytes == 0 {
                        return None;
                    }
                    RangeWindow::<false>::new(window_bytes, window_bytes).ok()
                });
                match active {
                    Some(w) => w.read(reader, link, None)?,
                    None => reader.read_sized(link)?.0,
                }
            };
            #[cfg(not(unix))]
            let page = {
                let (_, payload) = {
                    let _guard = self
                        .cursor_lock
                        .lock()
                        .map_err(|_| invalid("cursor lock"))?;
                    read_record_bytes(&reader.file, link.address, reader.end)?
                };
                PageReader::<F>::decode_page(link, &payload)?
            };
            if let Page::Leaf(rows) = &page {
                if prior.as_ref().is_some_and(|p| p >= &link.first) {
                    return Err(invalid("cursor key order"));
                }
                prior = rows.last().map(|(k, _)| k.clone());
            }
            Ok(page)
        }
    }

    pub(crate) fn visit_pinned(
        &self,
        first: &K,
        last: &K,
        window_bytes: usize,
        density: Option<&mut LeafDensity>,
        mut emit: impl FnMut((K, V)),
    ) -> io::Result<()> {
        let mut sample = InteriorLeaves::default();
        if first <= last
            && let Some(root) = &self.state.root
        {
            let mut remaining = usize::MAX;
            let mut read = self.pinned_reader(window_bytes);
            visit_with::<false, _, _>(
                &mut |link| {
                    let page = read(link)?;
                    if density.is_some()
                        && let Page::Leaf(rows) = &page
                    {
                        sample.observe(rows.len());
                    }
                    Ok(page)
                },
                root.clone(),
                first,
                last,
                &mut remaining,
                &mut |k, v| {
                    emit((k, v));
                    Ok(())
                },
            )?;
        }
        if let Some(d) = density {
            sample.publish(self.generation(), d);
        }
        Ok(())
    }

    /// Pull an inclusive interval from this exact pin. Each cursor owns its
    /// DFS frontier and one leaf. A decoding error terminates that cursor.
    /// Earlier rows are observable, so consume the whole iterator to validate
    /// the selected range before committing any derived state.
    pub fn cursor(&self, first: K, last: K) -> impl Iterator<Item = io::Result<(K, V)>> + '_ {
        self.cursor_with_window(first, last, Self::DEFAULT_CURSOR_WINDOW)
    }

    /// Request a private read-ahead window for adjacent leaves. Zero uses
    /// page reads. Mapped and non-Unix sessions use their own access paths.
    /// Reservation failure falls back to page reads without changing results.
    pub fn cursor_with_window(
        &self,
        first: K,
        last: K,
        window_bytes: usize,
    ) -> impl Iterator<Item = io::Result<(K, V)>> + '_ {
        self.cursor_observing(first, last, window_bytes, None)
    }

    pub(crate) fn cursor_observing<'a>(
        &'a self,
        first: K,
        last: K,
        window_bytes: usize,
        mut density: Option<&'a mut LeafDensity>,
    ) -> impl Iterator<Item = io::Result<(K, V)>> + 'a {
        let mut read = self.pinned_reader(window_bytes);
        let mut sample = InteriorLeaves::default();
        let mut pending = Vec::new();
        if first <= last
            && let Some(root) = &self.state.root
        {
            pending.push(root.clone());
        }
        let mut leaf = Vec::<(K, V)>::new().into_iter();
        std::iter::from_fn(move || {
            loop {
                if let Some((k, v)) = leaf.next() {
                    if k < first || k > last {
                        continue;
                    }
                    return Some(Ok((k, v)));
                }
                let Some(link) = pending.pop() else {
                    if let Some(d) = density.take() {
                        sample.publish(self.generation(), d);
                    }
                    return None;
                };
                match read(&link) {
                    Err(e) => {
                        density = None;
                        pending.clear();
                        return Some(Err(e));
                    }
                    Ok(Page::Leaf(rows)) => {
                        if density.is_some() {
                            sample.observe(rows.len());
                        }
                        leaf = rows.into_iter();
                    }
                    Ok(Page::Branch(children)) => {
                        if let Route::Next(next) =
                            range_child(&children, &first, &last, &mut pending)
                        {
                            pending.push(next.clone());
                        }
                    }
                }
            }
        })
    }

    /// Scan an inclusive interval from the pinned file without displacing
    /// point-lookup cache entries.
    pub fn range(&mut self, first: &K, last: &K) -> io::Result<Vec<(K, V)>> {
        self.range_limit(first, last, usize::MAX)
    }

    /// Return at most the first `limit` entries of an inclusive range in key order.
    /// Uses the pinned generation even after a writer publishes. Like [Self::range],
    /// this bypasses the point cache. Pages beyond the prefix are not validated.
    pub fn range_limit(&mut self, first: &K, last: &K, limit: usize) -> io::Result<Vec<(K, V)>> {
        let mut rows = Vec::new();
        if limit != 0
            && first <= last
            && let (Some(reader), Some(root)) = (&mut self.pages, &self.state.root)
        {
            tree_visit(reader, root.clone(), first, last, limit, &mut rows)?;
        }
        Ok(rows)
    }

    /// Return up to limit rows in descending key order from the inclusive
    /// interval [first, last] of this pinned generation. Stops at the limit.
    /// Unvisited pages are not validated. Bypasses the point cache.
    pub fn range_rev_limit(
        &mut self,
        first: &K,
        last: &K,
        mut limit: usize,
    ) -> io::Result<Vec<(K, V)>> {
        let mut rows = Vec::new();
        if limit != 0
            && first <= last
            && let (Some(reader), Some(root)) = (&mut self.pages, &self.state.root)
        {
            visit_with::<true, _, _>(
                &mut |link| reader.read_page(link),
                root.clone(),
                first,
                last,
                &mut limit,
                &mut |k, v| {
                    rows.push((k, v));
                    Ok(())
                },
            )?;
        }
        Ok(rows)
    }

    /// Inclusive range using the same decoded page pool as point reads.
    /// Each visited page counts as a probe and may evict an earlier entry.
    /// Use [Self::range] to avoid this for scans without locality.
    pub fn range_cached(&mut self, first: &K, last: &K) -> io::Result<Vec<(K, V)>> {
        self.range_with_admission(first, last, |_| true)
    }

    /// Decide which decoded leaf misses may enter the shared point cache.
    /// The predicate receives the pinned file offset after validation. It
    /// cannot change the rows emitted. Branch admission follows the pool.
    pub fn range_with_admission(
        &mut self,
        first: &K,
        last: &K,
        mut admit: impl FnMut(u64) -> bool,
    ) -> io::Result<Vec<(K, V)>> {
        if first > last || self.state.root.is_none() {
            return Ok(Vec::new());
        }
        if matches!(self.pool.policy, CachePolicy::Disabled) {
            return self.range(first, last);
        }
        let mut rows = Vec::new();
        let mut siblings = Vec::new();
        let mut resume = None;
        loop {
            // Match the default point-read prefix. Only the immediate child
            // may borrow the page: pending links must survive FIFO eviction.
            self.descend_decoded::<512, _>(
                resume.as_ref(),
                usize::MAX,
                None,
                &mut admit,
                |_, page| match page {
                    Page::Branch(children) => range_child(children, first, last, &mut siblings),
                    Page::Leaf(entries) => {
                        rows.extend_from_slice(&entries[leaf_bounds(entries, first, last)]);
                        Route::Value(())
                    }
                },
                |link, bytes| PageReader::<F>::decode_page(link, bytes).map(Route::Next),
            )?;
            let Some(next) = siblings.pop() else { break };
            resume = Some(next);
        }
        Ok(rows)
    }

    /// Scan with one 16 KiB read-ahead window for adjacent records.
    /// Intended for dense runs. Fragmented layouts may fetch unused bytes.
    /// The returned rows still occupy memory proportional to the result.
    pub fn range_with_read_ahead(&mut self, first: &K, last: &K) -> io::Result<Vec<(K, V)>> {
        let mut rows = Vec::new();
        self.try_visit_range(first, last, |k, v| {
            rows.push((k, v));
            Ok(())
        })?;
        Ok(rows)
    }

    /// Fold an inclusive covering index range from the pinned generation.
    ///
    /// Read the expected entry count from the same session. Bounds, strict
    /// key order and cardinality are checked, not agreement with base rows.
    /// Only the previous key and accumulator are retained between callbacks.
    /// On error the accumulator is discarded. External callback side effects
    /// cannot be rolled back, so keep the reducer free of such effects.
    pub fn try_fold_covered_range<A>(
        &mut self,
        first: &K,
        last: &K,
        expected: u64,
        mut initial: A,
        mut step: impl FnMut(&mut A, &K, V) -> io::Result<()>,
    ) -> io::Result<A> {
        let mut remaining = expected;
        let mut previous = None;
        if first <= last {
            self.try_visit_range(first, last, |key, value| {
                if &key < first
                    || &key > last
                    || previous.as_ref().is_some_and(|prior| prior >= &key)
                {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "invalid covering index order",
                    ));
                }
                remaining = remaining.checked_sub(1).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "excess covering index rows")
                })?;
                step(&mut initial, &key, value)?;
                previous = Some(key);
                Ok(())
            })?;
        }
        if remaining != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "missing covering index rows",
            ));
        }
        Ok(initial)
    }

    /// Deliver an inclusive range in key order from this pinned generation.
    /// Retains the traversal path and a 16 KiB read window, not the result.
    /// A callback or read error stops the scan. Earlier callback effects
    /// remain visible, so retries must account for an already delivered prefix.
    pub fn try_visit_range(
        &mut self,
        first: &K,
        last: &K,
        emit: impl FnMut(K, V) -> io::Result<()>,
    ) -> io::Result<()> {
        self.try_visit_range_with_window(first, last, DEFAULT_VISIT_WINDOW, emit)
    }

    /// As try_visit_range, with a read-ahead buffer of the requested byte size.
    /// Zero disables read-ahead. A page larger than the window uses a direct
    /// read. Decoded pages, traversal state and callback memory are additional.
    pub fn try_visit_range_with_window(
        &mut self,
        first: &K,
        last: &K,
        window_bytes: usize,
        emit: impl FnMut(K, V) -> io::Result<()>,
    ) -> io::Result<()> {
        self.visit_window::<false>(first, last, window_bytes, window_bytes, 0, emit)
    }

    /// Like try_visit_range_with_window, reserving the full cap before
    /// delivery but starting each leaf run at up to 4 KiB. Contiguous
    /// refills double the previous read size up to the cap. Zero disables
    /// read-ahead. Callback effects remain visible after errors.
    pub fn try_visit_range_adaptive(
        &mut self,
        first: &K,
        last: &K,
        max_bytes: usize,
        emit: impl FnMut(K, V) -> io::Result<()>,
    ) -> io::Result<()> {
        self.visit_window::<false>(first, last, max_bytes.min(4096), max_bytes, 0, emit)
    }

    /// Like try_visit_range_with_window, also asking Linux to prefetch
    /// up to one more window after a full refill. Hints are best effort,
    /// may outlive early termination and can read beyond the last key
    /// within the pinned file extent. Other systems use normal windowing.
    pub fn try_visit_range_prefetched(
        &mut self,
        first: &K,
        last: &K,
        window_bytes: usize,
        emit: impl FnMut(K, V) -> io::Result<()>,
    ) -> io::Result<()> {
        self.visit_window::<true>(first, last, window_bytes, window_bytes, 0, emit)
    }

    /// Use separate windows for contiguous leaves and interleaved reads
    /// (typically branches). The byte budgets add. Zero secondary bytes
    /// restores single-window behavior. Both buffers are reserved upfront,
    /// but secondary reads are deferred until after the first leaf.
    pub fn try_visit_range_dual(
        &mut self,
        first: &K,
        last: &K,
        leaf_bytes: usize,
        secondary_bytes: usize,
        emit: impl FnMut(K, V) -> io::Result<()>,
    ) -> io::Result<()> {
        self.visit_window::<false>(first, last, leaf_bytes, leaf_bytes, secondary_bytes, emit)
    }

    /// Start leaf reads at up to 4 KiB, then double on contiguous refills.
    /// Keep a separate secondary window as in try_visit_range_dual. At full
    /// window size Linux may fetch one additional window within the pinned
    /// extent, even if the callback stops early. Hints are best effort.
    pub fn try_visit_range_streaming(
        &mut self,
        first: &K,
        last: &K,
        leaf_bytes: usize,
        secondary_bytes: usize,
        emit: impl FnMut(K, V) -> io::Result<()>,
    ) -> io::Result<()> {
        self.visit_window::<true>(
            first,
            last,
            leaf_bytes.min(4096),
            leaf_bytes,
            secondary_bytes,
            emit,
        )
    }

    fn visit_window<const PREFETCH: bool>(
        &mut self,
        first: &K,
        last: &K,
        initial: usize,
        window_bytes: usize,
        secondary_bytes: usize,
        emit: impl FnMut(K, V) -> io::Result<()>,
    ) -> io::Result<()> {
        if first > last || self.pages.is_none() || self.state.root.is_none() {
            return Ok(());
        }
        let mut buffers =
            ScanBuffers::<PREFETCH>::allocate(initial, window_bytes, secondary_bytes)?;
        self.try_visit_range_buffered(first, last, &mut buffers, emit)
    }

    /// Reuse scratch storage even across sessions or after a callback error.
    /// Reset both valid prefixes before the first read of every scan.
    pub fn try_visit_range_buffered<const PREFETCH: bool>(
        &mut self,
        first: &K,
        last: &K,
        buffers: &mut ScanBuffers<PREFETCH>,
        emit: impl FnMut(K, V) -> io::Result<()>,
    ) -> io::Result<()> {
        self.scan_buffers::<PREFETCH, false>(first, last, buffers, emit, |_| {}, &mut ())
    }

    /// Use the pinned session's branch cache for the descent to the first
    /// leaf. Only Branches enables admission. Other policies use the ordinary
    /// buffered scan. A scan may evict branches, but never counts point probes.
    /// Scratch windows are reset even if reused across files or generations.
    pub fn try_visit_range_cached<const PREFETCH: bool>(
        &mut self,
        first: &K,
        last: &K,
        buffers: &mut ScanBuffers<PREFETCH>,
        emit: impl FnMut(K, V) -> io::Result<()>,
    ) -> io::Result<()> {
        self.scan_buffers::<PREFETCH, true>(first, last, buffers, emit, |_| {}, &mut ())
    }

    /// Plan a window using estimated result size, then observe decoded leaf
    /// cardinalities during the same scan. Errors leave the estimate unchanged.
    /// Returns planned bytes; estimates never limit the number of results.
    pub fn try_visit_range_planned(
        &mut self,
        first: &K,
        last: &K,
        rows: usize,
        buffers: &mut ScanBuffers,
        density: &mut LeafDensity,
        emit: impl FnMut(K, V) -> io::Result<()>,
    ) -> io::Result<usize> {
        let version = self.generation();
        let planned = buffers.plan_range(rows, density.predict(version), density.unit);
        let mut sample = InteriorLeaves::default();
        self.scan_buffers::<false, true>(
            first,
            last,
            buffers,
            emit,
            |n| sample.observe(n),
            &mut (),
        )?;
        sample.publish(version, density);
        Ok(planned)
    }

    fn scan_buffers<const PREFETCH: bool, const CACHE: bool>(
        &mut self,
        first: &K,
        last: &K,
        buffers: &mut ScanBuffers<PREFETCH>,
        mut emit: impl FnMut(K, V) -> io::Result<()>,
        mut observe: impl FnMut(usize),
        probe: &mut impl ScanProbe<K, V>,
    ) -> io::Result<()> {
        if first <= last
            && let (Some(reader), Some(root)) = (&mut self.pages, &self.state.root)
        {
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
            let mut descending = CACHE
                && match self.pool.policy {
                    CachePolicy::Branches { .. } => true,
                    CachePolicy::All { .. } => self.pool.shared,
                    CachePolicy::Disabled => false,
                };
            let mut remaining = usize::MAX;
            visit_routed::<false, _, _>(
                &mut |link| {
                    if !descending {
                        let (page, _) =
                            primary.read_charged(reader, link, secondary.as_mut(), probe)?;
                        if let Page::Leaf(rows) = &page {
                            observe(rows.len());
                        }
                        return Ok(VisitPage::Full(page));
                    }
                    let mut next = None;
                    loop {
                        let link = next.as_ref().unwrap_or(link);
                        let address = link.address;
                        let pool = &mut self.pool;
                        let since = probe.clock();
                        let entry = if address == pool.root_address {
                            pool.root_entry.as_ref()
                        } else if let Some(i) = pool.resident_slot(address) {
                            pool.direct[i].as_ref()
                        } else {
                            pool.entries.get(&address)
                        };
                        probe.looked(since);
                        if let Some((page @ Page::Branch(children), _)) = entry {
                            check_fence(page, link)?;
                            probe.hit(page);
                            pool.scan.hits = cache_event(pool.scan.hits);

                            // Own just the selected link before the next admission
                            // can evict this parent. A wider scan needs its siblings.
                            let index = child_index(children, first);
                            if let Some(child) = children.get(index)
                                && &child.first <= last
                                && children
                                    .get(index + 1)
                                    .is_none_or(|after| &after.first > last)
                            {
                                next = Some(child.clone());
                                continue;
                            }
                            let suffix = children.get(index..).unwrap_or_default();
                            let count = suffix.partition_point(|child| &child.first <= last);
                            return Ok(VisitPage::Window(suffix[..count].to_vec()));
                        }
                        let (page, size) = if *start_aligned
                            && primary
                                .boundary
                                .is_some_and(|unit| address.is_multiple_of(unit.get()))
                        {
                            primary.read_initial(reader, link, probe)?
                        } else {
                            probe.read(reader, link)?
                        };
                        match &page {
                            Page::Branch(children) => {
                                pool.scan.misses = cache_event(pool.scan.misses);
                                let since = probe.clock();
                                pool.admit(address, Page::Branch(children.clone()), size);
                                probe.admitted(since);
                            }
                            Page::Leaf(rows) => {
                                observe(rows.len());
                                descending = false;
                                primary.next_leaf = address.checked_add(size as u64);
                            }
                        }
                        return Ok(VisitPage::Full(page));
                    }
                },
                root.clone(),
                first,
                last,
                &mut remaining,
                &mut emit,
            )?;
        }
        Ok(())
    }

    // Fresh All session only. With eviction excluded, pool residency
    // doubles as the visited set. A failed attempt is discarded by caller.
    #[cfg(target_os = "linux")]
    pub(super) fn fill_live_base(&mut self) -> io::Result<bool> {
        if self.pool.meter.is_some() {
            return Ok(false);
        }
        let CachePolicy::All { pages, bytes } = self.pool.policy else {
            return Ok(false);
        };
        let Some(root) = &self.state.root else {
            return Ok(true);
        };
        let Some((page, _)) = &self.pool.root_entry else {
            return Ok(false);
        };
        check_fence(page, root)?;
        let mut stack = match page {
            Page::Leaf(_) => return Ok(true),
            Page::Branch(children) => children.iter().rev().cloned().collect::<Vec<_>>(),
        };
        let reader = self
            .pages
            .as_mut()
            .ok_or_else(|| invalid("missing base reader"))?;
        while let Some(link) = stack.pop() {
            let address = link.address;
            if address == self.pool.root_address
                || self.pool.resident_slot(address).is_some()
                || self.pool.entries.contains_key(&address)
            {
                return Err(invalid("repeated base page"));
            }
            if self.pool.stats.pages >= pages {
                return Ok(false);
            }
            let (page, size) = reader.read_sized(&link)?;
            if size > bytes - self.pool.stats.bytes {
                return Ok(false);
            }
            if let Page::Branch(children) = &page {
                stack.extend(children.iter().rev().cloned());
            }
            self.pool.admit(address, page, size);
        }
        Ok(true)
    }

    /// Populate the pinned search path without materializing a value.
    /// A missing key can still warm its candidate leaf. Normal cache
    /// limits and evictions apply. No row existence is implied.
    pub fn warm_path(&mut self, key: &K) -> io::Result<()> {
        if self
            .state
            .root
            .as_ref()
            .is_none_or(|root| key < &root.first)
        {
            return Ok(());
        }
        self.descend::<512, _>(None, usize::MAX, |_, page| match page {
            Page::Leaf(_) => Route::Value(()),
            Page::Branch(children) => Route::Next(&children[child_index(children, key)]),
        })
    }

    /// Look up a key without reopening the file or crossing generations.
    pub fn get(&mut self, key: &K) -> io::Result<Option<V>> {
        self.get_with_cache_depth(key, usize::MAX)
    }

    /// Follow a secondary key to a base row in this same pinned generation.
    /// Only a missing index entry returns None. An undecodable pointer,
    /// dangling target or rejected row returns InvalidData. Verify the full
    /// index identity using the index key, target key and target value.
    /// This cannot detect missing index entries or prove uniqueness.
    pub fn get_indexed(
        &mut self,
        index: &K,
        decode: impl FnOnce(V) -> Option<K>,
        verify: impl FnOnce(&K, &K, &V) -> bool,
    ) -> io::Result<Option<(K, V)>> {
        let Some(pointer) = self.get(index)? else {
            return Ok(None);
        };
        let invalid = || {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "invalid secondary index reference",
            )
        };
        let target = decode(pointer).ok_or_else(invalid)?;
        let row = self.get(&target)?.ok_or_else(invalid)?;
        if !verify(index, &target, &row) {
            return Err(invalid());
        }
        Ok(Some((target, row)))
    }

    /// Opt into four routing probes followed by an exact key check on
    /// 16-row leaves. Shorter leaves use the standard binary search.
    /// This may help warm integer lookups. Benchmark with your key type.
    pub fn get_with_full_leaf_search(&mut self, key: &K) -> io::Result<Option<V>> {
        if self
            .state
            .root
            .as_ref()
            .is_none_or(|root| key < &root.first)
        {
            return Ok(None);
        }
        self.descend::<512, _>(None, usize::MAX, |_, page| {
            if let Page::Leaf(rows) = page
                && let Ok(full) = <&[(K, V); 16]>::try_from(rows.as_slice())
            {
                let slot = full_slot(|i| full[i].0.cmp(key).is_le());
                let (candidate, value) = &full[slot];
                Route::Value(candidate.cmp(key).is_eq().then(|| value.clone()))
            } else {
                route_validated(page, key)
            }
        })
    }

    /// Opt-in point lookup for small all-page caches with changing locality.
    /// Sample 64 full-depth reads. If evictions outnumber reads, restrict
    /// caching to the first two levels for 448 reads, then sample again.
    /// Keep the closure across calls. Dropping it resets only the controller.
    pub fn adaptive_lookup(&mut self) -> impl FnMut(&K) -> io::Result<Option<V>> + '_ {
        let mut baseline = self.stats().evictions;
        let mut sampled = 0usize;
        let mut bypass = 0usize;
        move |key| {
            if bypass > 0 {
                let value = self.get_with_cache_depth(key, 2)?;
                bypass -= 1;
                if bypass == 0 {
                    baseline = self.stats().evictions;
                }
                return Ok(value);
            }
            let value = self.get(key)?;
            sampled += 1;
            if sampled == 64 {
                let now = self.stats().evictions;
                if now.saturating_sub(baseline) > 64 {
                    bypass = 448;
                }
                baseline = now;
                sampled = 0;
            }
            Ok(value)
        }
    }

    /// Consult and populate the session cache only for the first `levels`
    /// pages of this lookup, counting the root as level one. Deeper reads
    /// count as misses and leave the FIFO untouched, even on a warm path.
    /// Zero bypasses the cache. The session policy still limits admission.
    pub fn get_with_cache_depth(&mut self, key: &K, levels: usize) -> io::Result<Option<V>> {
        self.get_with_read_prefix::<512>(key, levels)
    }

    /// Same cache depth rules as get_with_cache_depth. On Unix, read up to
    /// N bytes on a page miss before fetching any missing suffix. Larger
    /// prefixes trade extra bytes and stack space for fewer system calls.
    /// N must be 4..=4096. Other platforms keep their normal read path.
    pub fn get_with_read_prefix<const N: usize>(
        &mut self,
        key: &K,
        levels: usize,
    ) -> io::Result<Option<V>> {
        let Some(root) = self.state.root.as_ref() else {
            return Ok(None);
        };
        if key < &root.first {
            return Ok(None);
        }
        self.descend::<N, _>(None, levels, |_, page| route_validated(page, key))
    }

    /// On Unix, fetch up to the next supplied file-page boundary on
    /// each miss. The first read is capped by the 4 KiB stack budget and
    /// may cross the boundary to read a four-byte length. Missing bytes
    /// use the normal validated suffix path. Use the host page size for
    /// sparse aligned records. Other platforms use the standard reader.
    pub fn get_with_page_prefix(
        &mut self,
        key: &K,
        levels: usize,
        unit: std::num::NonZeroU64,
    ) -> io::Result<Option<V>> {
        if self
            .state
            .root
            .as_ref()
            .is_none_or(|root| key < &root.first)
        {
            return Ok(None);
        }
        self.descend_with_boundary::<MAX_READ_PREFIX, _>(None, levels, Some(unit), |_, page| {
            route_validated(page, key)
        })
    }

    /// Build a point lookup for clustered keys in arbitrary order. Only
    /// probes actually made count toward cache statistics. Drop the closure
    /// to release the exclusive session borrow. Prefer get for scattered keys.
    pub fn local_lookup(&mut self) -> impl FnMut(&K) -> io::Result<Option<V>> + '_ {
        let mut memo: Option<(Link<K>, Option<K>)> = None;
        move |key| {
            // A validated leaf's lower fence is at least the pinned root's.
            // A memo hit therefore already passes the root bound check.
            if let Some((link, upper)) = &memo
                && key >= &link.first
                && upper.as_ref().is_none_or(|end| key < end)
            {
                return self.descend::<512, _>(Some(link), 1, |_, page| route_validated(page, key));
            }
            let Some(root) = self.state.root.as_ref() else {
                return Ok(None);
            };
            if key < &root.first {
                return Ok(None);
            }
            memo = None;
            let mut upper = None;
            self.descend::<512, _>(None, usize::MAX, |link, page| match page {
                Page::Branch(children) => {
                    let i = child_index(children, key);
                    if let Some(next) = children.get(i + 1)
                        && upper.as_ref().is_none_or(|end| &next.first < end)
                    {
                        upper = Some(next.first.clone());
                    }
                    Route::Next(&children[i])
                }
                Page::Leaf(_) => {
                    memo = Some((link.clone(), upper.take()));
                    route_validated(page, key)
                }
            })
        }
    }

    /// Look up nondecreasing keys in this pinned version. Keeps duplicates
    /// and returns None for each miss. Unsorted input fails before any probe.
    /// Each run sharing a leaf uses one descent and one leaf cache probe.
    pub fn get_sorted_batch(&mut self, keys: &[K]) -> io::Result<Vec<Option<V>>> {
        self.sorted_batch::<false>(keys)
    }

    /// Like [Self::get_sorted_batch], with a shortcut for batches that
    /// usually probe just one key per leaf. Dense probes may cost more.
    pub fn get_sparse_sorted_batch(&mut self, keys: &[K]) -> io::Result<Vec<Option<V>>> {
        self.sorted_batch::<true>(keys)
    }

    fn sorted_batch<const SPARSE: bool>(&mut self, keys: &[K]) -> io::Result<Vec<Option<V>>> {
        if !keys.is_sorted() {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "unsorted keys"));
        }
        let mut out = Vec::with_capacity(keys.len());
        let skip = self.state.root.as_ref().map_or(keys.len(), |root| {
            keys.partition_point(|key| key < &root.first)
        });
        out.resize_with(skip, || None);
        // Each deferred suffix belongs to its saved ancestor. Store only
        // links and exclusive key offsets: FIFO eviction can drop the pages.
        let mut pending = Vec::new();
        while out.len() < keys.len() {
            let (resume, end) = pending
                .pop()
                .map_or((None, keys.len()), |(link, end)| (Some(link), end));
            let start = out.len();
            let mut run = &keys[start..end];
            self.descend::<512, _>(resume.as_ref(), usize::MAX, |link, page| match page {
                Page::Branch(children) => {
                    let i = child_index(children, &run[0]);
                    // Intersect every ancestor's exclusive upper fence.
                    if let Some(next) = children.get(i + 1) {
                        // A sparse batch often has only one probe below this fence.
                        let end = if SPARSE && run.get(1).is_some_and(|k| k >= &next.first) {
                            1
                        } else {
                            1 + run[1..].partition_point(|k| k < &next.first)
                        };
                        if end < run.len() {
                            pending.push((link.clone(), start + run.len()));
                            run = &run[..end];
                        }
                    }
                    Route::Next(&children[i])
                }
                Page::Leaf(rows) => {
                    if run.len() < 4 {
                        for key in run {
                            out.push(
                                rows.binary_search_by(|(k, _)| k.cmp(key))
                                    .ok()
                                    .map(|i| rows[i].1.clone()),
                            );
                        }
                    } else {
                        // Only discard strictly smaller keys. Leave a hit
                        // in place for duplicate probes in the same run.
                        let mut rest = rows.as_slice();
                        for key in run {
                            while rest.first().is_some_and(|(k, _)| k < key) {
                                rest = &rest[1..];
                            }
                            out.push(
                                rest.first()
                                    .filter(|(k, _)| k == key)
                                    .map(|(_, v)| v.clone()),
                            );
                        }
                    }
                    Route::Value(())
                }
            })?;
        }
        Ok(out)
    }

    fn descend<const N: usize, R>(
        &mut self,
        resume: Option<&Link<K>>,
        levels: usize,
        step: impl for<'a> FnMut(&Link<K>, &'a Page<K, V>) -> Route<&'a Link<K>, R>,
    ) -> io::Result<R> {
        self.descend_with_boundary::<N, R>(resume, levels, None, step)
    }

    fn descend_with_boundary<const N: usize, R>(
        &mut self,
        resume: Option<&Link<K>>,
        levels: usize,
        boundary: Option<std::num::NonZeroU64>,
        step: impl for<'a> FnMut(&Link<K>, &'a Page<K, V>) -> Route<&'a Link<K>, R>,
    ) -> io::Result<R> {
        self.descend_decoded::<N, R>(
            resume,
            levels,
            boundary,
            |_| true,
            step,
            |link, bytes| PageReader::<F>::decode_page(link, bytes).map(Route::Next),
        )
    }

    fn descend_decoded<const N: usize, R>(
        &mut self,
        resume: Option<&Link<K>>,
        mut levels: usize,
        boundary: Option<std::num::NonZeroU64>,
        mut admit_leaf: impl FnMut(u64) -> bool,
        mut step: impl for<'a> FnMut(&Link<K>, &'a Page<K, V>) -> Route<&'a Link<K>, R>,
        mut decode: impl FnMut(&Link<K>, &[u8]) -> io::Result<Route<Page<K, V>, R>>,
    ) -> io::Result<R> {
        let mut current = resume.or(self.state.root.as_ref()).expect("nonempty root");
        let reader = self.pages.as_mut().expect("nonempty root");
        let mut owned;
        loop {
            let address = current.address;
            let eligible = levels != 0;
            let entry = if !eligible {
                None
            } else if address == self.pool.root_address {
                self.pool.root_entry.as_ref()
            } else if let Some(i) = self.pool.resident_slot(address) {
                self.pool.direct[i].as_ref()
            } else {
                self.pool.entries.get(&address)
            };
            let stats = &mut self.pool.stats;
            (stats.hits, stats.misses) = cache_probe(stats.hits, stats.misses, entry.is_some());
            // Borrow through hits. On a miss, own the next link before
            // cache admission can evict the parent.
            if let Some((page, _)) = entry {
                check_fence(page, current)?;
                match step(current, page) {
                    Route::Next(child) => current = child,
                    Route::Value(value) => return Ok(value),
                }
            } else {
                // The session owns one pinned snapshot and never rebinds its reader.
                let tail = &self.committed_tail;
                let (decoded, size) = if !tail.is_empty()
                    && address >= reader.end - tail.len() as u64
                {
                    let relative = address - (reader.end - tail.len() as u64);
                    let offset = usize::try_from(relative).map_err(|_| invalid("page offset"))?;
                    let bytes = tail.get(offset..).ok_or_else(|| invalid("page offset"))?;
                    let payload = resident_payload(bytes, reader.end, address)?;
                    (decode(current, payload)?, payload.len() + 4)
                } else {
                    reader.read_prefix::<N, K, _>(
                        current,
                        boundary,
                        &mut self.aligned_read,
                        |bytes| decode(current, bytes),
                    )?
                };
                let page = match decoded {
                    Route::Next(page) => page,
                    Route::Value(answer) => return Ok(answer),
                };
                let step = match step(current, &page) {
                    Route::Next(child) => Route::Next(child.clone()),
                    Route::Value(value) => Route::Value(value),
                };
                if eligible && (!matches!(page, Page::Leaf(_)) || admit_leaf(address)) {
                    self.pool.admit(address, page, size);
                }
                match step {
                    Route::Next(child) => {
                        owned = child;
                        current = &owned;
                    }
                    Route::Value(value) => return Ok(value),
                }
            }
            levels = levels.saturating_sub(1);
        }
    }
}

/// A one-shot Linux hint plan borrowing the pinned snapshot's file.
/// Counts logical pages requested, not physical I/O or cache misses.
#[cfg(target_os = "linux")]
pub struct PrefixPlan<'a> {
    file: Option<&'a File>,
    ranges: Vec<(u64, std::num::NonZeroU64)>,
    pages: u64,
}

#[cfg(target_os = "linux")]
impl PrefixPlan<'_> {
    pub fn pages(&self) -> u64 {
        self.pages
    }
    pub fn requests(&self) -> usize {
        self.ranges.len()
    }
    /// Skip speculation for batches below the caller's page threshold.
    /// Otherwise issue each merged range once. Returns accepted requests.
    pub fn issue_if(self, minimum_pages: u64) -> usize {
        use rustix::fs::{Advice, fadvise};
        let Some(file) = self.file else { return 0 };
        if self.pages < minimum_pages {
            return 0;
        }
        self.ranges
            .into_iter()
            .filter(|&(start, len)| fadvise(file, start, Some(len), Advice::WillNeed).is_ok())
            .count()
    }
}

// Half-open page intervals. Flush a run only when no later start can
// intersect it. Even a huge requested prefix uses one pair per key.
#[cfg(target_os = "linux")]
fn merge_hint_pages(ranges: &mut [(u64, u64)], mut left: u64, mut emit: impl FnMut(u64, u64)) {
    ranges.sort_unstable();
    let mut iter = ranges.iter().copied().peekable();
    while let Some((lo, mut hi)) = iter.next() {
        if left == 0 {
            break;
        }
        while let Some(&(_, end)) = iter.peek().filter(|(start, _)| *start <= hi) {
            hi = hi.max(end);
            iter.next();
        }
        let take = (hi - lo).min(left);
        emit(lo, lo + take);
        left -= take;
    }
}

#[cfg(all(test, target_os = "linux"))]
#[test]
fn merged_hints_match_distinct_page_prefix() {
    for a in 0..6 {
        for b in 0..6 {
            for cap in 0..12 {
                let mut input = [(b, b + 3), (a, a + 1), (a, a + 2), (b, b + 3), (8, 10)];
                let expected: std::collections::BTreeSet<_> =
                    input.iter().flat_map(|&(lo, hi)| lo..hi).collect();
                let mut pages = Vec::new();
                let mut previous = None;
                merge_hint_pages(&mut input, cap, |lo, hi| {
                    assert!(lo < hi && previous.is_none_or(|end| end < lo));
                    previous = Some(hi);
                    pages.extend(lo..hi);
                });
                assert_eq!(
                    pages,
                    expected.into_iter().take(cap as usize).collect::<Vec<_>>()
                );
            }
        }
    }
    let mut result = Vec::new();
    merge_hint_pages(&mut [(0, u64::MAX)], u64::MAX, |a, b| result.push((a, b)));
    assert_eq!(result, [(0, u64::MAX)]);
}

/// Physical plan for ordered point reads. Windows bound speculative work,
/// not the output vector or kernel cache residency.
#[cfg(all(target_os = "linux", feature = "postcard"))]
pub enum BinaryBatch<'a> {
    Direct,
    /// Suggest reads for the first window and then one window ahead.
    Ahead {
        keys: std::num::NonZeroUsize,
        bytes: u64,
    },
    /// Observe completed batches only. Use a controller per comparable stream.
    Adaptive {
        keys: std::num::NonZeroUsize,
        bytes: u64,
        controller: &'a mut crate::adaptive::AdaptivePrefetch,
    },
}

#[cfg(all(feature = "postcard", feature = "mmap", target_os = "linux"))]
mod binary_index;
#[cfg(all(feature = "postcard", feature = "mmap", target_os = "linux"))]
pub use binary_index::{IndexAccess, MappedBinaryIndex, MappedLeafIndex};

// The canonical Postcard Leaf tag has already been consumed. Keep the
// candidate borrowed until the last key and the end of input are checked.
#[cfg(feature = "postcard")]
fn scan_leaf<'a, K: Ord + DeserializeOwned>(
    bytes: &'a [u8],
    first: &K,
    key: &K,
) -> io::Result<Option<&'a [u8]>> {
    let bad = || invalid("invalid B+ tree page");
    let (len, mut rest) = postcard::take_from_bytes::<usize>(bytes).map_err(|_| bad())?;
    if !(1..=FANOUT).contains(&len) {
        return Err(bad());
    }
    let mut previous = None;
    let mut found = None;
    for _ in 0..len {
        let ((k, v), tail) = postcard::take_from_bytes::<(K, &[u8])>(rest).map_err(|_| bad())?;
        if previous
            .as_ref()
            .map_or_else(|| &k != first, |prev| prev >= &k)
        {
            return Err(bad());
        }
        if &k == key {
            found = Some(v);
        }
        previous = Some(k);
        rest = tail;
    }
    if !rest.is_empty() {
        return Err(bad());
    }
    Ok(found)
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn streamed_leaf_matches_validated_postcard_including_bad_suffixes() {
    fn compare(bytes: &[u8], first: u64, key: u64) {
        let link = Link { first, address: 0 };
        let baseline = crate::Postcard::body::<Page<u64, &[u8]>>(bytes)
            .and_then(|page| PageReader::<crate::Postcard>::validate_page(&link, page))
            .map(|page| match page {
                Page::Leaf(rows) => rows
                    .binary_search_by_key(&key, |r| r.0)
                    .ok()
                    .map(|i| rows[i].1),
                _ => unreachable!(),
            });
        assert_eq!(
            baseline.map_err(|e| e.kind()),
            scan_leaf(&bytes[1..], &first, &key).map_err(|e| e.kind())
        );
    }
    for n in 0..=FANOUT + 1 {
        let rows = (0..n)
            .map(|i| (128 + 2 * i as u64, vec![i as u8; i * 13]))
            .collect();
        let mut bytes = postcard::to_stdvec(&Page::Leaf(rows)).unwrap();
        assert_eq!(bytes[0], 0);
        for key in 127..=129 + 2 * n as u64 {
            compare(&bytes, 128, key);
        }
        compare(&bytes, 129, 128);
        for end in 1..bytes.len() {
            compare(&bytes[..end], 128, 128);
        }
        bytes.push(0);
        compare(&bytes, 128, 128);
    }
    for last in [1u64, 2, 3] {
        let bytes = postcard::to_stdvec(&Page::Leaf(vec![
            (1, vec![1u8]),
            (3, vec![]),
            (last, vec![2]),
        ]))
        .unwrap();
        compare(&bytes, 1, 1);
    }
}

#[cfg(feature = "postcard")]
impl<K: Clone + Ord + DeserializeOwned> ReadSession<K, crate::BinaryValue, crate::Postcard> {
    /// One result per input, including duplicates and misses. Errors from
    /// hints are ignored. The first real lookup error aborts the batch.
    /// Supply the host page size as unit. Each hint window requests at most
    /// floor(bytes/unit) pages. A smaller budget disables hints.
    #[cfg(target_os = "linux")]
    pub fn get_binary_batch(
        &mut self,
        keys: &[K],
        unit: std::num::NonZeroU64,
        plan: BinaryBatch<'_>,
    ) -> io::Result<Vec<Option<crate::BinaryValue>>> {
        self.binary_batch_inner(keys, unit, plan, None)
    }

    /// Like get_binary_batch, with merged page ranges for speculative
    /// prefixes. Each window has its own byte budget; the first two
    /// windows may be advised before the first lookup. Direct never hints.
    #[cfg(target_os = "linux")]
    pub fn get_binary_batch_with_prefix(
        &mut self,
        keys: &[K],
        unit: std::num::NonZeroU64,
        plan: BinaryBatch<'_>,
        prefix: std::num::NonZeroU64,
    ) -> io::Result<Vec<Option<crate::BinaryValue>>> {
        self.binary_batch_inner(keys, unit, plan, Some(prefix))
    }

    #[cfg(target_os = "linux")]
    fn binary_batch_inner(
        &mut self,
        keys: &[K],
        unit: std::num::NonZeroU64,
        plan: BinaryBatch<'_>,
        prefix: Option<std::num::NonZeroU64>,
    ) -> io::Result<Vec<Option<crate::BinaryValue>>> {
        let budget = match &plan {
            BinaryBatch::Direct => 0,
            BinaryBatch::Ahead { bytes, .. } | BinaryBatch::Adaptive { bytes, .. } => *bytes,
        };
        use rustix::fs::{Advice, fadvise};
        use std::num::NonZeroUsize;
        let Some(count) = NonZeroUsize::new(keys.len()) else {
            return Ok(Vec::new());
        };
        let (requested, controller) = match plan {
            BinaryBatch::Direct => (0, None),
            BinaryBatch::Ahead { keys, bytes } => (
                keys.get()
                    .min(usize::try_from(bytes / unit).unwrap_or(usize::MAX)),
                None,
            ),
            BinaryBatch::Adaptive {
                keys,
                bytes,
                controller,
            } => (
                keys.get()
                    .min(usize::try_from(bytes / unit).unwrap_or(usize::MAX)),
                Some(controller),
            ),
        };
        let timing = controller
            .filter(|_| requested > 0)
            .map(|c| (c, std::time::Instant::now()));
        let enabled = requested > 0 && timing.as_ref().is_none_or(|(c, _)| c.should_hint());
        let mut results = Vec::with_capacity(keys.len());
        let mut scratch = Vec::new();
        let mut ranges = Vec::new();
        let mut suggest = |view: &Self, chunk: &[K]| {
            if let Some(width) = prefix {
                view.prefetch_ranges(chunk, unit, width, budget, &mut ranges);
                return;
            }
            let Some(reader) = &view.pages else { return };
            scratch.clear();
            view.visit_hints(chunk, unit, |address, len| scratch.push((address, len)));
            scratch.sort_unstable();
            scratch.dedup_by_key(|(a, _)| *a / unit);
            for &(address, len) in &scratch {
                let _ = fadvise(&reader.file, address, Some(len), Advice::WillNeed);
            }
        };
        let mut chunks = keys
            .chunks(if enabled { requested } else { keys.len() })
            .peekable();
        if enabled && let Some(first) = chunks.peek() {
            suggest(self, first);
        }
        while let Some(chunk) = chunks.next() {
            if let Some(next) = chunks.peek() {
                suggest(self, next);
            }
            for key in chunk {
                results.push(self.get_binary(key, unit)?);
            }
        }
        if let Some((controller, start)) = timing {
            controller.observe(count, start.elapsed());
        }
        Ok(results)
    }

    /// Inclusive Postcard scan. Decode every key and validate the complete
    /// page before copying only the matching values. All-page sessions use
    /// the owned path so leaf admission still works. No returned value borrows
    /// from a read buffer or mapping.
    pub fn range_binary(
        &mut self,
        first: &K,
        last: &K,
    ) -> io::Result<Vec<(K, crate::BinaryValue)>> {
        self.range_binary_inner(first, last, None)
    }

    /// As range_binary, using the configured aligned first read on Unix.
    /// Use the physical layout boundary for the prefix hint. Misaligned
    /// pages retain the small prefix, and mappings bypass the buffer.
    #[cfg(unix)]
    pub fn range_binary_with_boundary(
        &mut self,
        first: &K,
        last: &K,
        boundary: std::num::NonZeroU64,
    ) -> io::Result<Vec<(K, crate::BinaryValue)>> {
        self.range_binary_inner(first, last, Some(boundary))
    }

    fn range_binary_inner(
        &mut self,
        first: &K,
        last: &K,
        boundary: Option<std::num::NonZeroU64>,
    ) -> io::Result<Vec<(K, crate::BinaryValue)>> {
        if first > last || self.state.root.is_none() {
            return Ok(Vec::new());
        }
        if matches!(self.pool.policy, CachePolicy::All { .. }) {
            return self.range_cached(first, last);
        }
        let mut rows = Vec::new();
        let mut siblings = Vec::new();
        let mut resume = None;
        loop {
            // Disabled and branch-only pools cannot hold a leaf. The
            // borrowed leaf decoder completes the descent inside read_prefix.
            self.descend_decoded::<512, _>(
                resume.as_ref(),
                usize::MAX,
                boundary,
                |_| false,
                |_, page| match page {
                    Page::Branch(children) => range_child(children, first, last, &mut siblings),
                    Page::Leaf(_) => unreachable!("leaf in branch-only pool"),
                },
                |link, mut bytes| {
                    crate::Postcard::read_header(&mut bytes)?;
                    let page: Page<K, &[u8]> = crate::Postcard::body(bytes)?;
                    match PageReader::<crate::Postcard>::validate_page(link, page)? {
                        Page::Branch(children) => Ok(Route::Next(Page::Branch(children))),
                        Page::Leaf(mut entries) => {
                            let bounds = leaf_bounds(&entries, first, last);
                            rows.extend(
                                entries
                                    .drain(bounds)
                                    .map(|(k, v)| (k, crate::BinaryValue(v.to_vec()))),
                            );
                            Ok(Route::Value(()))
                        }
                    }
                },
            )?;
            let Some(next) = siblings.pop() else { break };
            resume = Some(next);
        }
        Ok(rows)
    }

    /// Borrow Postcard leaf values during a point read, copying only the hit.
    /// The page and every key are still decoded and validated. The returned
    /// bytes are owned. All-page caching uses the usual owned decoder so a
    /// miss can populate the cache. The prefix boundary is a caller hint.
    pub fn get_binary(
        &mut self,
        key: &K,
        unit: std::num::NonZeroU64,
    ) -> io::Result<Option<crate::BinaryValue>> {
        self.binary_observed(key, unit, |_| {})
    }

    // The observer receives only the validated leaf address, never data.
    pub(crate) fn binary_observed(
        &mut self,
        key: &K,
        unit: std::num::NonZeroU64,
        observe: impl Fn(u64),
    ) -> io::Result<Option<crate::BinaryValue>> {
        self.binary_observed_span::<false>(key, unit, |addr, _| observe(addr))
    }

    /// Same lookup as get_binary. Observe the validated leaf record byte
    /// range when the borrowed decoder runs, including the length header.
    /// No event on an early miss or with all-page caching. The range is
    /// local to this snapshot and is not a persistent record identifier.
    pub fn get_binary_with_span(
        &mut self,
        key: &K,
        unit: std::num::NonZeroU64,
        observe: impl Fn(std::ops::Range<u64>),
    ) -> io::Result<Option<crate::BinaryValue>> {
        self.binary_observed_span::<false>(key, unit, |addr, size| {
            if let Some(n) = size {
                observe(addr..addr + n);
            }
        })
    }

    /// Scan canonical Postcard leaves without materializing a row vector.
    /// Validates the full leaf even on a hit. All-page caches, branches
    /// and noncanonical tags retain the ordinary decoder.
    pub fn get_binary_streaming(
        &mut self,
        key: &K,
        unit: std::num::NonZeroU64,
    ) -> io::Result<Option<crate::BinaryValue>> {
        self.binary_observed_span::<true>(key, unit, |_, _| {})
    }

    fn binary_observed_span<const STREAM: bool>(
        &mut self,
        key: &K,
        unit: std::num::NonZeroU64,
        observe: impl Fn(u64, Option<u64>),
    ) -> io::Result<Option<crate::BinaryValue>> {
        if self
            .state
            .root
            .as_ref()
            .is_none_or(|root| key < &root.first)
        {
            return Ok(None);
        }
        let route = |link: &Link<K>, page: &Page<K, crate::BinaryValue>| {
            if matches!(page, Page::Leaf(_)) {
                observe(link.address, None);
            }
        };
        if matches!(self.pool.policy, CachePolicy::All { .. }) {
            return self.descend_with_boundary::<MAX_READ_PREFIX, _>(
                None,
                usize::MAX,
                Some(unit),
                |link, page| {
                    route(link, page);
                    route_validated(page, key)
                },
            );
        }
        self.descend_decoded::<MAX_READ_PREFIX, _>(
            None,
            usize::MAX,
            Some(unit),
            |_| true,
            |link, page| {
                route(link, page);
                route_validated(page, key)
            },
            |link, mut bytes| {
                let size = (size_of::<u32>() + bytes.len()) as u64;
                crate::Postcard::read_header(&mut bytes)?;
                if STREAM && let Some(body) = bytes.strip_prefix(&[0]) {
                    let hit = scan_leaf(body, &link.first, key)?;
                    observe(link.address, Some(size));
                    return Ok(Route::Value(hit.map(|v| crate::BinaryValue(v.to_vec()))));
                }
                let page: Page<K, &[u8]> = crate::Postcard::body(bytes)?;
                match PageReader::<crate::Postcard>::validate_page(link, page)? {
                    Page::Branch(children) => Ok(Route::Next(Page::Branch(children))),
                    Page::Leaf(rows) => {
                        observe(link.address, Some(size));
                        Ok(Route::Value(
                            rows.binary_search_by(|(k, _)| k.cmp(key))
                                .ok()
                                .map(|i| crate::BinaryValue(rows[i].1.to_vec())),
                        ))
                    }
                }
            },
        )
    }
}

// Both inputs are strictly increasing. Match BTreeMap::insert by
// retaining the original key object when Ord ignores a non-key field.
fn merge_overlay<'a, K: Clone + Ord + 'a, V: Clone + 'a>(
    rows: Vec<(K, V)>,
    changes: impl Iterator<Item = (&'a K, &'a Option<V>)>,
) -> Vec<(K, V)> {
    merge_ordered(rows, changes.map(|(k, v)| (k, v.as_ref())))
}

pub(super) fn merge_ordered<'a, K: Clone + Ord + 'a, V: Clone + 'a>(
    rows: Vec<(K, V)>,
    changes: impl Iterator<Item = (&'a K, Option<&'a V>)>,
) -> Vec<(K, V)> {
    debug_assert!(rows.windows(2).all(|w| w[0].0 < w[1].0));
    let mut edits = changes.peekable();
    if edits.peek().is_none() {
        return rows;
    }
    let mut out = Vec::with_capacity(rows.len());
    let mut base = rows.into_iter().peekable();
    for (key, value) in edits {
        while base.peek().is_some_and(|(k, _)| k < key) {
            out.push(base.next().unwrap());
        }
        let original = base.next_if(|(k, _)| k == key);
        if let Some(v) = value {
            out.push((original.map_or_else(|| key.clone(), |(k, _)| k), v.clone()));
        }
    }
    out.extend(base);
    out
}

// Preserve the original ReadSession default. Callers may choose another
// read-ahead size or disable it independently of overlay processing.
const DEFAULT_VISIT_WINDOW: usize = 16 * 1024;

/// Optimistic transaction over a single tree. Conflicts cover the entire
/// generation. No changes are published until commit.
#[must_use]
pub struct WriteBatch<'a, K, V, F> {
    tree: &'a mut DurableBPlusTree<K, V, F>,
    snapshot: Option<ReadSession<K, V, F>>,
    changes: BTreeMap<K, Option<V>>,
}

impl<K, V, F> WriteBatch<'_, K, V, F>
where
    K: Clone + Ord + DeserializeOwned + Serialize,
    V: DeserializeOwned + Serialize,
    F: SnapshotFormat,
{
    /// Stage an insertion or replacement. The last operation for a key wins.
    pub fn put(&mut self, key: K, value: V) {
        self.changes.insert(key, Some(value));
    }
    /// Stage a deletion. Removing a missing key leaves it absent.
    pub fn remove(&mut self, key: K) {
        self.changes.insert(key, None);
    }
    /// Read through the overlay. Without a snapshot, revalidate on baseline reads.
    pub fn get(&mut self, key: &K) -> io::Result<Option<V>>
    where
        V: Clone,
    {
        if let Some(value) = self.changes.get(key) {
            return Ok(value.clone());
        }
        if let Some(view) = &mut self.snapshot {
            return view.get(key);
        }
        self.tree.read_session(CachePolicy::Disabled)?.get(key)
    }
    /// Read an inclusive range with staged replacements and deletions.
    pub fn range(&mut self, first: &K, last: &K) -> io::Result<Vec<(K, V)>>
    where
        V: Clone,
    {
        if first > last {
            return Ok(Vec::new());
        }
        let rows = match &mut self.snapshot {
            Some(view) => view.range(first, last)?,
            None => self
                .tree
                .read_session(CachePolicy::Disabled)?
                .range(first, last)?,
        };
        Ok(merge_overlay(rows, self.changes.range(first..=last)))
    }

    /// Stream the same ordered rows as range without collecting the result.
    /// Earlier callback effects remain visible after a callback or I/O error.
    pub fn try_visit_range(
        &mut self,
        first: &K,
        last: &K,
        emit: impl FnMut(K, V) -> io::Result<()>,
    ) -> io::Result<()>
    where
        V: Clone,
    {
        self.try_visit_range_with_window(first, last, DEFAULT_VISIT_WINDOW, emit)
    }

    /// Choose read-ahead bytes (zero disables it). Staged edits and the
    /// traversal path are separate from the read-ahead buffer.
    pub fn try_visit_range_with_window(
        &mut self,
        first: &K,
        last: &K,
        window_bytes: usize,
        mut emit: impl FnMut(K, V) -> io::Result<()>,
    ) -> io::Result<()>
    where
        V: Clone,
    {
        if first > last {
            return Ok(());
        }
        let mut edits = self.changes.range(first..=last).peekable();
        let mut temporary;
        let view = match &mut self.snapshot {
            Some(v) => v,
            None => {
                temporary = self.tree.read_session(CachePolicy::Disabled)?;
                &mut temporary
            }
        };
        view.try_visit_range_with_window(first, last, window_bytes, |key, value| {
            while let Some((k, change)) = edits.next_if(|(k, _)| *k < &key) {
                if let Some(v) = change {
                    emit(k.clone(), v.clone())?;
                }
            }
            match edits.next_if(|(k, _)| *k == &key) {
                Some((_, Some(v))) => emit(key, v.clone()),
                Some((_, None)) => Ok(()),
                None => emit(key, value),
            }
        })?;
        // Never drain the tail after an aborted base scan.
        for (key, change) in edits {
            if let Some(v) = change {
                emit(key.clone(), v.clone())?;
            }
        }
        Ok(())
    }

    /// Discard all staged changes without touching the page file.
    pub fn rollback(self) {}
    /// Publish all changes under the exclusive lock. If the observed
    /// generation is stale, refresh and restart the entire transaction.
    /// Other I/O failures may leave the result unknown.
    pub fn commit(self) -> io::Result<u64> {
        self.commit_with_buffer(None, None)
    }

    /// Coalesce consecutive output pages up to the requested encoded bytes.
    /// Oversized pages bypass the buffer. Flush before journal finalization
    /// and the existing page sync and root publication barriers.
    pub fn commit_buffered(self, bytes: std::num::NonZeroUsize) -> io::Result<u64> {
        self.commit_with_buffer(Some(bytes), None)
    }

    /// Opt into PCDELTA2 for a single history block whose encoded payload
    /// and index fit the byte limit. Larger deltas retain sidecars. Inline
    /// bytes share the page sync and are reclaimed only by arena compaction.
    /// Older readers cannot validate transactions across PCDELTA2 entries.
    /// Upgrade every process before use. Normal commit keeps PCDELTA1.
    pub fn commit_inline_history(self, limit: std::num::NonZeroUsize) -> io::Result<u64> {
        self.commit_inline_history_below(limit, u64::MAX)
    }

    /// As in `commit_inline_history`, but only embed a history entry if
    /// its end (including the footer) fits within the current arena ceiling
    /// in bytes. Equality is allowed. Otherwise use a sidecar. This does
    /// not cap page data, sidecar footers or total disk usage. Compaction
    /// can make room for inline entries again. Requires PCDELTA2 readers.
    pub fn commit_inline_history_below(
        self,
        limit: std::num::NonZeroUsize,
        ceiling: u64,
    ) -> io::Result<u64> {
        self.commit_with_buffer(None, Some((limit, ceiling)))
    }

    /// Choose history placement for this publication without changing the barrier.
    pub fn commit_with_history(self, placement: HistoryPlacement) -> io::Result<u64> {
        self.commit_with_buffer(None, placement.bounds())
    }

    /// Publish with an explicit page split policy. Only new pages are affected.
    /// Returns the generation with the same durability and error semantics as [Self::commit].
    pub fn commit_with_split(self, split: BatchSplit) -> io::Result<u64> {
        self.commit_options(None, None, split)
    }

    fn commit_with_buffer(
        self,
        bytes: Option<std::num::NonZeroUsize>,
        inline: Option<(std::num::NonZeroUsize, u64)>,
    ) -> io::Result<u64> {
        self.commit_options(bytes, inline, BatchSplit::Packed)
    }

    fn commit_options(
        self,
        bytes: Option<std::num::NonZeroUsize>,
        inline: Option<(std::num::NonZeroUsize, u64)>,
        split: BatchSplit,
    ) -> io::Result<u64> {
        drop(self.snapshot);
        let generation = self.tree.generation();
        if self.changes.is_empty() {
            return self.tree.validate_noop(generation);
        }
        let budget = self.tree.leaf_budget;
        self.tree.publish_with(generation, |pages, state, journal| {
            journal.inline_limit(inline);
            // Sorted rewrite visits only original links, never the staged tail.
            let build = |output: &mut PageWriter<F>| {
                apply_changes(output, state, journal, self.changes, (budget, split))
            };
            match bytes {
                Some(n) => pages.buffered_limit(n.get(), build),
                None => build(pages),
            }
        })
    }
}

pub(super) fn apply_changes<K, V, F>(
    pages: &mut PageWriter<F>,
    state: State<K>,
    journal: &mut history::Journal<K>,
    changes: BTreeMap<K, Option<V>>,
    layout: (Option<usize>, BatchSplit),
) -> io::Result<(Option<Link<K>>, u64)>
where
    K: Clone + Ord + DeserializeOwned + Serialize,
    V: DeserializeOwned + Serialize,
    F: SnapshotFormat,
{
    let mut len = state.len;
    let mut edits = changes.into_iter().peekable();
    let mut level = if let Some(root) = state.root {
        rewrite(pages, root, &mut edits, None, &mut len, journal, layout)?
    } else {
        merge_leaf(
            pages,
            Vec::new(),
            &mut edits,
            None,
            &mut len,
            journal,
            layout,
        )?
    };
    if edits.peek().is_some() {
        return Err(invalid("unconsumed edits"));
    }
    while level.len() > 1 {
        level = branches::<K, V, F>(pages, level, layout.1)?;
    }
    Ok((level.pop(), len))
}

type Edits<K, V> = std::iter::Peekable<std::collections::btree_map::IntoIter<K, Option<V>>>;

fn before<K: Ord, V>(edits: &mut Edits<K, V>, upper: Option<&K>) -> bool {
    edits
        .peek()
        .is_some_and(|(key, _)| upper.is_none_or(|end| key < end))
}

// Consume the sorted edits in each child's half-open interval. The first
// child also receives keys below the previous minimum. Untouched links are
// copied verbatim and new children are written before their parents.
fn rewrite<K, V, F>(
    pages: &mut PageWriter<F>,
    link: Link<K>,
    edits: &mut Edits<K, V>,
    upper: Option<&K>,
    len: &mut u64,
    journal: &mut history::Journal<K>,
    layout: (Option<usize>, BatchSplit),
) -> io::Result<Vec<Link<K>>>
where
    K: Clone + Ord + Serialize + DeserializeOwned,
    V: Serialize + DeserializeOwned,
    F: SnapshotFormat,
{
    match pages.read_page(&link)? {
        Page::Leaf(rows) => merge_leaf(pages, rows, edits, upper, len, journal, layout),
        Page::Branch(children) => {
            let mut next = Vec::with_capacity(children.len());
            let mut children = children.into_iter().peekable();
            while let Some(child) = children.next() {
                let end = children.peek().map(|p| &p.first).or(upper);
                if before(edits, end) {
                    next.extend(rewrite(pages, child, edits, end, len, journal, layout)?);
                } else {
                    next.push(child);
                }
            }
            branches::<K, V, F>(pages, next, layout.1)
        }
    }
}

fn branches<K: Clone + Serialize, V: Serialize, F: SnapshotFormat>(
    pages: &mut PageWriter<F>,
    links: Vec<Link<K>>,
    split: BatchSplit,
) -> io::Result<Vec<Link<K>>> {
    let mut result = Vec::new();
    let mut iter = links.into_iter();
    while iter.len() > 0 {
        let count =
            if split == BatchSplit::Balanced && iter.len() > FANOUT && iter.len() < 2 * FANOUT {
                iter.len().div_ceil(2)
            } else {
                FANOUT
            };
        result.push(write_branch::<K, V, F>(
            pages,
            iter.by_ref().take(count).collect(),
        )?);
    }
    Ok(result)
}

fn merge_leaf<K: Ord + Clone + Serialize, V: Serialize, F: SnapshotFormat>(
    pages: &mut PageWriter<F>,
    rows: Vec<(K, V)>,
    edits: &mut Edits<K, V>,
    upper: Option<&K>,
    len: &mut u64,
    journal: &mut history::Journal<K>,
    (budget, split): (Option<usize>, BatchSplit),
) -> io::Result<Vec<Link<K>>> {
    let mut rows = rows.into_iter().peekable();
    let mut links = Vec::new();
    let mut block = Vec::with_capacity(FANOUT);
    while rows.peek().is_some() || before(edits, upper) {
        let entry = if before(edits, upper)
            && rows
                .peek()
                .is_none_or(|(k, _)| &edits.peek().unwrap().0 <= k)
        {
            let (key, value) = edits.next().unwrap();
            let existing = rows.next_if(|(k, _)| k == &key);
            journal.record::<V, F>(&key, existing.as_ref().map(|(_, v)| v), value.as_ref())?;
            match (existing, value) {
                (Some((k, _)), Some(v)) => (k, v),
                (None, Some(v)) => {
                    *len = len
                        .checked_add(1)
                        .ok_or_else(|| invalid("length overflow"))?;
                    (key, v)
                }
                (Some(_), None) => {
                    *len = len
                        .checked_sub(1)
                        .ok_or_else(|| invalid("length underflow"))?;
                    continue;
                }
                (None, None) => continue,
            }
        } else {
            rows.next().unwrap()
        };
        block.push(entry);
        if split == BatchSplit::Balanced && block.len() == 2 * FANOUT {
            let tail = block.split_off(FANOUT);
            emit_leaves(
                pages,
                std::mem::replace(&mut block, tail),
                budget,
                &mut links,
            )?;
        } else if split == BatchSplit::Packed && block.len() == FANOUT {
            emit_leaves(pages, std::mem::take(&mut block), budget, &mut links)?;
        }
    }
    if block.len() > FANOUT {
        let tail = block.split_off(block.len().div_ceil(2));
        emit_leaves(
            pages,
            std::mem::replace(&mut block, tail),
            budget,
            &mut links,
        )?;
    }
    if !block.is_empty() {
        emit_leaves(pages, block, budget, &mut links)?;
    }
    Ok(links)
}

/// Conflict detection for a pinned, single-tree transaction.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ConcurrencyControl {
    /// Reject any intervening publication, including compaction.
    #[default]
    Generation,
    /// Compare point reads, inclusive intervals and all write keys by value.
    KeyRange,
    /// Equivalent value validation via versioned change records.
    VersionHistory,
}

#[must_use]
pub struct Transaction<'a, K, V, F> {
    batch: WriteBatch<'a, K, V, F>,
    strategy: ConcurrencyControl,
    _subscription: Option<(File, File)>,
    points: std::collections::BTreeSet<K>,
    ranges: Vec<(K, K)>,
}

impl<K, V, F> DurableBPlusTree<K, V, F>
where
    K: Clone + Ord + DeserializeOwned + Serialize,
    V: Clone + Eq + DeserializeOwned + Serialize,
    F: SnapshotFormat,
{
    /// Start from this handle's current snapshot. Equality must capture all
    /// observable value differences. Use canonical keys (Ord defines identity).
    pub fn begin_transaction(
        &mut self,
        strategy: ConcurrencyControl,
        policy: CachePolicy,
    ) -> io::Result<Transaction<'_, K, V, F>> {
        self.start_transaction::<false>(strategy, policy)
    }

    /// Capture the latest committed version and pin it under one shared
    /// anchor lock. Unlike begin_transaction, adopts that snapshot even on
    /// a stale handle. Failed capture leaves the handle unchanged. Later
    /// commits still undergo the selected strategy's conflict checks.
    pub fn begin_latest_transaction(
        &mut self,
        strategy: ConcurrencyControl,
        policy: CachePolicy,
    ) -> io::Result<Transaction<'_, K, V, F>> {
        self.start_transaction::<true>(strategy, policy)
    }

    fn start_transaction<const LATEST: bool>(
        &mut self,
        strategy: ConcurrencyControl,
        policy: CachePolicy,
    ) -> io::Result<Transaction<'_, K, V, F>> {
        let active = strategy == ConcurrencyControl::VersionHistory;
        let (session, subscription) = self.capture::<LATEST>(policy, false, active)?;
        if LATEST {
            self.state = session.state.clone();
        }
        let snapshot = Some(session);
        Ok(Transaction {
            _subscription: subscription,
            batch: WriteBatch {
                tree: self,
                snapshot,
                changes: BTreeMap::new(),
            },
            strategy,
            points: Default::default(),
            ranges: Vec::new(),
        })
    }
}

impl<K, V, F> Transaction<'_, K, V, F>
where
    K: Clone + Ord + DeserializeOwned + Serialize,
    V: Clone + Eq + DeserializeOwned + Serialize,
    F: SnapshotFormat,
{
    pub fn get(&mut self, key: &K) -> io::Result<Option<V>> {
        if self.strategy != ConcurrencyControl::Generation {
            self.points.insert(key.clone());
        }
        self.batch.get(key)
    }

    /// Read through the overlay like get, omitting redundant point tracking
    /// inside the last recorded inclusive range. Useful for many repeated
    /// reads after a scan. The entire range still participates in validation.
    pub fn get_after_range(&mut self, key: &K) -> io::Result<Option<V>> {
        // Recorded ranges only grow. One inclusive witness is enough;
        // on a miss keep the point even if an older range covers it.
        if self.strategy != ConcurrencyControl::Generation
            && !self
                .ranges
                .last()
                .is_some_and(|(lo, hi)| lo <= key && key <= hi)
        {
            self.points.insert(key.clone());
        }
        self.batch.get(key)
    }
    fn track_range(&mut self, first: &K, last: &K) {
        if self.strategy != ConcurrencyControl::Generation && first <= last {
            self.ranges.push((first.clone(), last.clone()));
        }
    }
    pub fn range(&mut self, first: &K, last: &K) -> io::Result<Vec<(K, V)>> {
        self.track_range(first, last);
        self.batch.range(first, last)
    }

    /// Stream an inclusive interval. Even a failed scan tracks the entire
    /// requested range for conflict detection. Callback effects are not undone.
    pub fn try_visit_range(
        &mut self,
        first: &K,
        last: &K,
        emit: impl FnMut(K, V) -> io::Result<()>,
    ) -> io::Result<()> {
        self.try_visit_range_with_window(first, last, DEFAULT_VISIT_WINDOW, emit)
    }

    /// As try_visit_range with explicit read-ahead bytes (zero disables it).
    pub fn try_visit_range_with_window(
        &mut self,
        first: &K,
        last: &K,
        window_bytes: usize,
        emit: impl FnMut(K, V) -> io::Result<()>,
    ) -> io::Result<()> {
        self.track_range(first, last);
        self.batch
            .try_visit_range_with_window(first, last, window_bytes, emit)
    }
    pub fn put(&mut self, key: K, value: V) {
        self.batch.put(key, value)
    }
    pub fn remove(&mut self, key: K) {
        self.batch.remove(key)
    }
    pub fn rollback(self) {}
    /// Validate against the latest committed root and apply only local edits.
    /// Retry the whole transaction after a conflict (WouldBlock).
    /// KeyRange validation across generations may use a second temporary
    /// cache with the same per-view limits as the transaction snapshot.
    pub fn commit(self) -> io::Result<u64> {
        self.commit_history(None)
    }

    /// Use the same validation and conflict rules as commit. For live
    /// history readers, use the layout of WriteBatch::commit_inline_history.
    /// All readers must understand PCDELTA2 before enabling this option.
    pub fn commit_inline_history(self, limit: std::num::NonZeroUsize) -> io::Result<u64> {
        self.commit_inline_history_below(limit, u64::MAX)
    }

    /// As in `commit_inline_history`, but only embed a history entry if
    /// its end (including the footer) fits within the current arena ceiling
    /// in bytes. Equality is allowed. Otherwise use a sidecar. This does
    /// not cap page data, sidecar footers or total disk usage. Compaction
    /// can make room for inline entries again. Requires PCDELTA2 readers.
    pub fn commit_inline_history_below(
        self,
        limit: std::num::NonZeroUsize,
        ceiling: u64,
    ) -> io::Result<u64> {
        self.commit_history(Some((limit, ceiling)))
    }

    /// Choose history placement without changing transaction validation.
    pub fn commit_with_history(self, placement: HistoryPlacement) -> io::Result<u64> {
        self.commit_history(placement.bounds())
    }

    fn commit_history(self, inline: Option<(std::num::NonZeroUsize, u64)>) -> io::Result<u64> {
        if self.strategy == ConcurrencyControl::Generation {
            return self.batch.commit_with_buffer(None, inline);
        }
        let WriteBatch {
            tree,
            snapshot,
            changes,
        } = self.batch;
        let mut base = snapshot.expect("transactions always pin their snapshot");
        let lock = open_lock(&tree.directory)?;
        lock.lock()?;
        let LoadedSnapshot {
            mut state,
            pages,
            root,
        } = read_snapshot::<K, V, F>(&tree.directory, tree.schema)?;
        let generation = state.generation;
        if generation < base.generation() {
            return Err(invalid("durable generation regressed"));
        }
        if generation != base.generation() {
            // Compare raw snapshots, never the overlay. Even blind writes
            // and absent keys participate in validation.
            let mut points = self.points;
            points.extend(changes.keys().cloned());
            if self.strategy == ConcurrencyControl::VersionHistory {
                let latest = DurableBPlusTree::<K, V, F> {
                    directory: tree.directory.clone(),
                    schema: tree.schema,
                    anchor_sync: tree.anchor_sync,
                    leaf_budget: tree.leaf_budget,
                    predict_leaf_size: tree.predict_leaf_size,
                    leaf_boundary: tree.leaf_boundary,
                    state,
                    format: PhantomData,
                };
                history::validate(&latest, &base.state, &points, &self.ranges)?;
                state = latest.state;
            } else {
                // The exclusive anchor pins this second view until validation
                // ends. Never share cached addresses across generations.
                let mut latest = DurableBPlusTree::session_from_snapshot(
                    LoadedSnapshot { state, pages, root },
                    base.pool.policy,
                    None,
                );
                // A single complete inclusive scan also validates absent keys
                // and blind writes. Avoid quadratic work for multiple ranges.
                let covered = match self.ranges.as_slice() {
                    [(lo, hi)] => Some((lo, hi)),
                    _ => None,
                };
                let mut conflict = false;
                for key in points {
                    if covered.is_some_and(|(lo, hi)| lo <= &key && &key <= hi) {
                        continue;
                    }
                    if base.get(&key)? != latest.get(&key)? {
                        if covered.is_none() {
                            return Err(io::Error::new(
                                io::ErrorKind::WouldBlock,
                                "point conflict",
                            ));
                        }
                        conflict = true;
                    }
                }
                // Preserve point-conflict precedence above. Both raw views are
                // pinned, so consecutive identical scans have the same result.
                let mut ranges = self.ranges;
                ranges.dedup();
                for (lo, hi) in ranges {
                    if base.range(&lo, &hi)? != latest.range(&lo, &hi)? {
                        return Err(io::Error::new(io::ErrorKind::WouldBlock, "range conflict"));
                    }
                }
                if conflict {
                    return Err(io::Error::new(io::ErrorKind::WouldBlock, "point conflict"));
                }
                state = latest.state;
            }
        }
        drop(base);
        if changes.is_empty() {
            tree.state = state;
            return Ok(generation);
        }
        let budget = tree.leaf_budget;
        tree.publish_locked(lock, state, generation, |pages, state, journal| {
            journal.inline_limit(inline);
            apply_changes(pages, state, journal, changes, (budget, BatchSplit::Packed))
        })
    }
}

#[test]
fn fifo_admission_matches_shortest_eviction_prefix() {
    for pages in [0, 1, 3, usize::MAX] {
        for bytes in [0, 8, 16, 23, usize::MAX] {
            let mut pool = Pool::<u64, u64> {
                policy: CachePolicy::All { pages, bytes },
                root_address: 1,
                root_entry: None,
                tags: Vec::new(),
                direct: Vec::new(),
                entries: HashMap::new(),
                fifo: VecDeque::new(),
                protected: None,
                meter: None,
                shared: false,
                scan: ScanCacheStats::default(),
                stats: CacheStats::default(),
            };
            let mut model: Vec<(u64, usize)> = Vec::new();
            let mut removed = 0;
            for (address, charge) in [8, 8, 7, 9, usize::MAX, 8, 15, 8, 8, 16, 8]
                .into_iter()
                .enumerate()
            {
                let address = address as u64;
                if let Some(skip) = (0..=model.len()).find(|&i| {
                    model.len() - i < pages
                        && model[i..].iter().map(|p| p.1 as u128).sum::<u128>() + charge as u128
                            <= bytes as u128
                }) {
                    model.drain(..skip);
                    removed += skip as u64;
                    model.push((address, charge));
                }
                pool.admit(address, Page::Leaf(vec![(address, address)]), charge);
                assert_eq!(pool.stats.evictions, removed);
                assert_eq!(pool.stats.pages, model.len());
                assert_eq!(pool.stats.bytes, model.iter().map(|p| p.1).sum::<usize>());
                assert_eq!(
                    pool.entries.len()
                        + pool.direct.iter().flatten().count()
                        + usize::from(pool.root_entry.is_some()),
                    model.len()
                );
                assert!(pool.fifo.iter().copied().eq(model.iter().map(|p| p.0)));
                for (addr, size) in &model {
                    let item = if *addr == pool.root_address {
                        pool.root_entry.as_ref().unwrap()
                    } else if let Some(i) = pool.resident_slot(*addr) {
                        pool.direct[i].as_ref().unwrap()
                    } else {
                        &pool.entries[addr]
                    };
                    assert_eq!(item.1, *size);
                }
            }
        }
    }
}

#[test]
fn saturated_events_do_not_distort_occupancy() {
    assert_eq!(cache_event(u64::MAX - 1), u64::MAX);
    let mut pool = Pool::<u64, u64> {
        policy: CachePolicy::All {
            pages: 2,
            bytes: usize::MAX,
        },
        root_address: 1,
        root_entry: None,
        tags: Vec::new(),
        direct: Vec::new(),
        entries: HashMap::new(),
        fifo: VecDeque::new(),
        protected: None,
        meter: None,
        shared: false,
        scan: ScanCacheStats::default(),
        stats: CacheStats {
            evictions: u64::MAX - 1,
            ..CacheStats::default()
        },
    };
    for (address, charge) in [(1, 1), (2, usize::MAX - 1), (3, usize::MAX)] {
        pool.admit(address, Page::Leaf(vec![]), charge);
    }
    assert_eq!(pool.stats.evictions, u64::MAX);
    assert_eq!(pool.stats.bytes, usize::MAX);
    assert_eq!(pool.stats.pages, 1);
    assert_eq!(pool.fifo, [3]);
}

#[cfg(feature = "postcard")]
#[test]
fn cached_and_decoded_pages_share_fence_validation() {
    use crate::Postcard;
    let link = Link {
        first: 5u64,
        address: 128,
    };
    let wrong = Link {
        first: 6u64,
        address: 128,
    };
    for page in [
        Page::Leaf(vec![(5u64, 8u64)]),
        Page::Branch(vec![Link {
            first: 5,
            address: 32,
        }]),
        Page::Leaf(vec![]),
        Page::Branch(vec![]),
    ] {
        let mut bytes = Vec::new();
        Postcard::encode(&mut bytes, &page).unwrap();
        for incoming in [&link, &wrong] {
            let expected = incoming.first == 5
                && match &page {
                    Page::Leaf(rows) => !rows.is_empty(),
                    Page::Branch(children) => !children.is_empty(),
                };
            assert_eq!(check_fence(&page, incoming).is_ok(), expected);
            assert_eq!(
                PageReader::<Postcard>::decode_page::<u64, u64>(incoming, &bytes).is_ok(),
                expected
            );
        }
    }
}

#[cfg(feature = "postcard")]
#[test]
fn decoder_checks_page_shape_even_when_the_fence_matches() {
    use crate::Postcard;
    let link = Link {
        first: 1u64,
        address: 128,
    };
    let accepts = |page: Page<u64, u64>| {
        let mut bytes = Vec::new();
        Postcard::encode(&mut bytes, &page).unwrap();
        PageReader::<Postcard>::decode_page::<u64, u64>(&link, &bytes).is_ok()
    };
    for n in 1..=FANOUT + 1 {
        let keys = 1..=n as u64;
        assert_eq!(
            accepts(Page::Leaf(keys.clone().map(|k| (k, k)).collect())),
            n <= FANOUT
        );
        assert_eq!(
            accepts(Page::Branch(
                keys.map(|first| Link {
                    first,
                    address: first * 4
                })
                .collect()
            )),
            n <= FANOUT
        );
    }
    for keys in [[1, 3, 3], [1, 3, 2]] {
        assert!(!accepts(Page::Leaf(keys.map(|k| (k, k)).to_vec())));
        assert!(!accepts(Page::Branch(
            keys.map(|first| Link {
                first,
                address: first * 4
            })
            .to_vec()
        )));
    }
    for address in [127, 128, 129, u64::MAX] {
        assert_eq!(
            accepts(Page::Branch(vec![
                Link {
                    first: 1,
                    address: 4
                },
                Link { first: 2, address }
            ])),
            address < link.address
        );
    }
}

#[cfg(feature = "postcard")]
#[test]
fn seeded_root_rechecks_incoming_fence_without_disturbing_cache() -> io::Result<()> {
    for count in [1, FANOUT as u64 + 1] {
        let dir = tempfile::tempdir()?;
        let mut db = DurableBPlusTree::<u64, u64, crate::Postcard>::open(dir.path(), 1)?;
        db.load_sorted(0, (1..=count).map(|key| (key, key)))?;
        for policy in [
            CachePolicy::Disabled,
            CachePolicy::All {
                pages: 2,
                bytes: 4096,
            },
        ] {
            let mut view = db.read_session(policy)?;
            let before = view.stats();
            let order = view.pool.fifo.clone();
            // Simulate a second incoming link to the same address.
            view.state.root.as_mut().unwrap().first = 0;
            assert_eq!(view.get(&1).unwrap_err().kind(), io::ErrorKind::InvalidData);
            let after = view.stats();
            assert_eq!(after.hits, u64::from(policy != CachePolicy::Disabled));
            assert_eq!(after.misses, u64::from(policy == CachePolicy::Disabled));
            assert_eq!(
                (after.pages, after.bytes, after.evictions),
                (before.pages, before.bytes, before.evictions)
            );
            assert_eq!(view.pool.fifo, order);
            view.state.root.as_mut().unwrap().first = 1;
            assert_eq!(view.get(&1)?, Some(1));
        }
    }
    Ok(())
}

#[cfg(feature = "postcard")]
#[test]
fn point_lookup_checks_each_fence_once() -> io::Result<()> {
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    static CHECKS: AtomicUsize = AtomicUsize::new(0);

    #[derive(Clone, Eq, Ord, PartialOrd, Serialize, Deserialize)]
    struct Key(u64);
    impl PartialEq for Key {
        fn eq(&self, other: &Self) -> bool {
            CHECKS.fetch_add(1, Relaxed);
            self.0 == other.0
        }
    }

    for size in [8, 4096] {
        let dir = tempfile::tempdir()?;
        let mut db = DurableBPlusTree::<Key, String, crate::Postcard>::open(dir.path(), 1)?;
        let value = "x".repeat(size);
        db.load_sorted(0, (1..=40).map(|n| (Key(n), value.clone())))?;
        for policy in [
            CachePolicy::Disabled,
            CachePolicy::All {
                pages: 4,
                bytes: 1 << 20,
            },
        ] {
            let mut view = db.read_session(policy)?;
            for _ in 0..2 {
                let before = view.stats();
                CHECKS.store(0, Relaxed);
                assert_eq!(view.get(&Key(7))?.as_ref(), Some(&value));
                let after = view.stats();
                let probes = after.hits - before.hits + (after.misses - before.misses);
                assert!(probes > 1);
                assert_eq!(CHECKS.load(Relaxed) as u64, probes);
            }
        }
    }
    Ok(())
}

#[cfg(all(test, unix, feature = "postcard"))]
#[test]
fn suffix_read_respects_published_end_and_physical_eof() -> io::Result<()> {
    for width in [1024, 2048] {
        suffix_read_case(width)?;
    }
    Ok(())
}

#[cfg(all(test, unix, feature = "postcard"))]
fn suffix_read_case(width: usize) -> io::Result<()> {
    use crate::Postcard;
    use std::io::Write;
    let mut file = tempfile::tempfile()?;
    let link = Link {
        first: 7u64,
        address: 13,
    };
    let text = "z".repeat(width);
    let mut bytes = Vec::new();
    Postcard::encode(&mut bytes, &Page::Leaf(vec![(7u64, text.clone())]))?;
    file.write_all(&[0; 13])?;
    file.write_all(&(bytes.len() as u32).to_le_bytes())?;
    file.write_all(&bytes)?;
    let end = file.metadata()?.len();
    let mut reader = PageReader::<Postcard> {
        #[cfg(all(feature = "mmap", target_os = "linux"))]
        mapping: None,
        file: file.into(),
        end,
        format: PhantomData,
    };
    let (page, size) = reader.read_sized::<_, String>(&link)?;
    assert!(matches!(page,Page::Leaf(rows) if rows==[(7,text)]));
    assert_eq!(size, bytes.len() + 4);
    reader.end = end - 1;
    assert_eq!(
        reader.read_sized::<_, String>(&link).err().unwrap().kind(),
        io::ErrorKind::InvalidData
    );
    reader.end = end;
    reader.file.set_len(end - 1)?;
    assert_eq!(
        reader.read_sized::<_, String>(&link).err().unwrap().kind(),
        io::ErrorKind::UnexpectedEof
    );
    Ok(())
}

#[test]
fn colliding_branches_keep_independent_fifo_positions() {
    let mut pool = Pool::<u64, u64> {
        policy: CachePolicy::Branches {
            pages: 128,
            bytes: 2,
        },
        tags: Vec::new(),
        direct: Vec::new(),
        root_address: 0,
        root_entry: None,
        entries: HashMap::new(),
        fifo: VecDeque::new(),
        protected: None,
        meter: None,
        shared: false,
        scan: ScanCacheStats::default(),
        stats: CacheStats::default(),
    };
    let addresses: Vec<_> = (1..)
        .filter(|&i| direct_slot(i, 128) == 0)
        .take(4)
        .collect();
    for &address in &addresses {
        pool.admit(
            address,
            Page::Branch(vec![Link {
                first: address,
                address,
            }]),
            1,
        );
    }
    assert_eq!(pool.tags[0], addresses[2]);
    assert_eq!(pool.entries.len(), 1);
    assert!(pool.entries.contains_key(&addresses[3]));
    assert_eq!(pool.stats.evictions, 2);
    assert_eq!(pool.stats.bytes, 2);
    assert!(pool.fifo.iter().eq(&addresses[2..]));
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn window_tail_survives_growth_and_short_suffix_reads() -> io::Result<()> {
    use crate::Postcard;
    use std::io::Write;
    let mut bytes = vec![0; 7];
    let mut data = Vec::new();
    Postcard::encode(&mut data, &Page::Leaf(vec![(7u64, 23u64)]))?;
    bytes.extend_from_slice(&(data.len() as u32).to_le_bytes());
    bytes.extend_from_slice(&data);
    let mut file = tempfile::tempfile()?;
    file.write_all(&bytes)?;
    let reader = PageReader::<Postcard> {
        #[cfg(all(feature = "mmap", target_os = "linux"))]
        mapping: None,
        file: file.into(),
        end: bytes.len() as u64 + 64,
        format: PhantomData,
    };
    let link = Link {
        first: 7u64,
        address: 7,
    };
    for valid in 7..bytes.len() {
        let mut window = RangeWindow::<false> {
            initial: 8,
            limit: 128,
            bytes: bytes[..valid].to_vec(),
            start: 0,
            valid,
            next_leaf: None,
            boundary: None,
        };
        let page = window.read::<u64, u64, _>(&reader, &link, None)?;
        assert!(matches!(page, Page::Leaf(rows) if rows == [(7, 23)]));
        // A short prefetch is legal. The fallback decodes the full page
        // without extending the cached prefix.
        let kept = valid - 7;
        assert!((kept..=bytes.len() - 7).contains(&window.valid));
        assert_eq!(window.start, 7);
        assert_eq!(&window.bytes[..window.valid], &bytes[7..7 + window.valid]);
    }
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn secondary_window_waits_for_a_leaf() -> io::Result<()> {
    use crate::Postcard;
    use std::io::Write;
    let mut data = Vec::new();
    Postcard::encode(&mut data, &Page::Leaf(vec![(7u64, 23u64)]))?;
    let mut file = tempfile::tempfile()?;
    file.write_all(&(data.len() as u32).to_le_bytes())?;
    file.write_all(&data)?;
    file.rewind()?;
    let reader = PageReader::<Postcard> {
        #[cfg(all(feature = "mmap", target_os = "linux"))]
        mapping: None,
        end: file.metadata()?.len(),
        file: file.into(),
        format: PhantomData,
    };
    let link = Link {
        first: 7u64,
        address: 0,
    };
    let mut primary = RangeWindow::<false>::new(64, 64)?;
    let mut secondary = RangeWindow::<false>::new(64, 64)?;
    let encoded = [&(data.len() as u32).to_le_bytes()[..], &data].concat();
    for first in [true, false] {
        let page = primary.read::<u64, u64, _>(&reader, &link, Some(&mut secondary))?;
        assert!(matches!(page, Page::Leaf(rows) if rows == [(7, 23)]));
        if first {
            assert_eq!(secondary.valid, 0);
        } else {
            assert!((1..=encoded.len()).contains(&secondary.valid));
            assert_eq!(
                &secondary.bytes[..secondary.valid],
                &encoded[..secondary.valid]
            );
        }
    }
    // The file can grow beyond the session's pinned extent.
    secondary.reset();
    secondary.bytes.resize(64, 0xff);
    reader.file.as_ref().seek(SeekFrom::End(0))?;
    reader.file.as_ref().write_all(&[42; 64])?;
    let (page, size) = secondary.read_initial::<u64, u64, _>(&reader, &link, &mut ())?;
    assert_eq!(size, data.len() + 4);
    assert!(matches!(page, Page::Leaf(rows) if rows == [(7, 23)]));
    assert!((1..=size).contains(&secondary.valid));
    assert_eq!(
        &secondary.bytes[..secondary.valid],
        &encoded[..secondary.valid]
    );
    assert!(secondary.payload(size as u64).is_none());
    Ok(())
}

#[test]
fn wide_slots_preserve_leaf_branch_collision_order() {
    let mut pool = Pool::<u64, u64> {
        policy: CachePolicy::All {
            pages: 2048,
            bytes: 1 << 20,
        },
        tags: Vec::new(),
        direct: Vec::new(),
        root_address: 0,
        root_entry: None,
        entries: HashMap::new(),
        fifo: VecDeque::new(),
        protected: None,
        meter: None,
        shared: false,
        scan: ScanCacheStats::default(),
        stats: CacheStats::default(),
    };
    let keys: Vec<_> = (1..)
        .filter(|&a| direct_slot(a, 2048) == 0)
        .take(4)
        .collect();
    for (i, &a) in keys.iter().enumerate() {
        let page = if i % 2 == 0 {
            Page::Leaf(vec![(a, a)])
        } else {
            Page::Branch(vec![Link {
                first: a,
                address: a,
            }])
        };
        pool.admit(a, page, 1 << 19);
    }
    assert_eq!(pool.tags[0], keys[2]);
    assert_eq!(pool.resident_slot(keys[3]), Some(1));
    assert!(pool.entries.is_empty());
    assert_eq!(pool.stats.evictions, 2);
    assert_eq!(pool.stats.bytes, 1 << 20);
    assert!(pool.fifo.iter().eq(&keys[2..]));
    // Evict slot zero by admitting an unrelated address; slot one
    // must still be reachable. Then force a third collider to overflow.
    let other = (1..).find(|&a| direct_slot(a, 2048) > 1).unwrap();
    pool.admit(other, Page::Leaf(vec![(other, other)]), 1);
    assert_eq!(pool.resident_slot(keys[3]), Some(1));
    assert!(pool.direct[0].is_none());
    assert_eq!(pool.resident_slot(keys[2]), None);
    pool.admit(keys[0], Page::Leaf(vec![(0, 0)]), 1);
    pool.admit(keys[1], Page::Leaf(vec![(1, 1)]), 1);
    assert!(pool.entries.contains_key(&keys[1]));
    pool.admit(keys[2], Page::Leaf(vec![(2, 2)]), 1 << 20);
    assert_eq!(pool.fifo.len(), 1);
    assert!(pool.entries.is_empty());
    assert_eq!(pool.stats.bytes, 1 << 20);
}

#[test]
fn adaptive_start_is_bounded_even_at_extremes() -> io::Result<()> {
    for cap in [0, 1, 3, 4, 511, 8192] {
        for start in [0, 1, 3, 4, 513, usize::MAX] {
            let b = ScanBuffers::<false>::adaptive_dual(start, cap, 0)?;
            assert_eq!(b.primary.initial, start.clamp(cap.min(4), cap));
            assert!(b.secondary.is_none());
        }
    }
    Ok(())
}

/// Linux file readahead policy, independent of decoded page caching.
#[cfg(target_os = "linux")]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum AccessPattern {
    /// Restore the kernel's default readahead.
    #[default]
    Normal,
    /// Sparse, unrelated point reads.
    Random,
    /// Sequential scans of physically adjacent pages.
    Sequential,
}

#[test]
fn planned_windows_are_bounded_and_cover_all_start_slots() {
    let mut buffers = ScanBuffers::dual(1001, 0).unwrap();
    for density in 1usize..=32 {
        let mut previous = 0;
        for count in 0usize..=128 {
            let bytes =
                buffers.plan_range(count, density.try_into().unwrap(), 64.try_into().unwrap());
            let worst = (0..density)
                .map(|offset| {
                    if count == 0 {
                        0
                    } else {
                        (offset + count).div_ceil(density)
                    }
                })
                .max()
                .unwrap();
            assert_eq!(bytes, 64 * worst.min(1001 / 64));
            assert!(previous <= bytes && bytes <= 1001);
            previous = bytes;
        }
    }
    assert_eq!(
        buffers.plan_range(usize::MAX, 1.try_into().unwrap(), 1.try_into().unwrap()),
        1001
    );
    assert_eq!(
        buffers.plan_range(1, 1.try_into().unwrap(), usize::MAX.try_into().unwrap()),
        0
    );
    assert_eq!(
        buffers.plan_range(1, 1.try_into().unwrap(), 64.try_into().unwrap()),
        64
    );
}

#[test]
fn padded_successors_are_hints_only() {
    let mut w = RangeWindow::<false>::new(128, 128).unwrap();
    w.next_leaf = Some(135);
    assert!(w.adjacent(135));
    assert!(!w.adjacent(192));
    w.boundary = std::num::NonZeroU64::new(64);
    assert!(w.adjacent(192));
    for other in [128, 134, 136, 191, 193, 256] {
        assert!(!w.adjacent(other));
    }
    w.next_leaf = Some(192);
    assert!(!w.adjacent(256));
    w.next_leaf = Some(u64::MAX);
    assert!(!w.adjacent(0));
    w.reset();
    assert!(!w.adjacent(0));
}

#[test]
fn bounded_prefix_limits_io_but_covers_header() {
    let page = std::num::NonZeroU64::new(257);
    for offset in 0..=514 {
        let ask = prefix_len(offset, u64::MAX, MAX_READ_PREFIX, page);
        assert_eq!(ask as u64, (257 - offset % 257).max(4));
    }
    assert_eq!(prefix_len(u64::MAX - 3, u64::MAX, MAX_READ_PREFIX, page), 3);
    assert_eq!(prefix_len(u64::MAX, 1, MAX_READ_PREFIX, page), 0);
    assert_eq!(
        prefix_len(
            0,
            u64::MAX,
            MAX_READ_PREFIX,
            std::num::NonZeroU64::new(65536)
        ),
        MAX_READ_PREFIX
    );
    assert_eq!(prefix_len(256, 1024, 512, None), 512);
}

#[cfg(all(test, unix))]
#[test]
fn checkpoint_positioned_reads_leave_cursor_and_tail_untouched() -> io::Result<()> {
    let mut file = tempfile::tempfile()?;
    for len in [1usize, 508, 509, 2048, 2049, 8192] {
        let address = file.seek(SeekFrom::End(0))?;
        let payload = vec![0x71; len];
        file.write_all(&(len as u32).to_le_bytes())?;
        file.write_all(&payload)?;
        let end = file.stream_position()?;
        file.write_all(&[0xfe; 32])?;
        let cursor = file.stream_position()?;
        let (bytes, charge) =
            positioned_prefix::<SMALL_RECORD_WINDOW, _>(&file, address, end, None, |b| {
                Ok(b.to_vec())
            })?;
        assert_eq!(bytes, payload);
        assert_eq!(charge, len + 4);
        for limit in [address, address + 3, end - 1] {
            assert!(
                positioned_prefix::<SMALL_RECORD_WINDOW, _>(
                    &file,
                    address,
                    limit,
                    None,
                    |_| Ok(())
                )
                .is_err()
            );
        }
        assert_eq!(file.stream_position()?, cursor);
    }
    Ok(())
}

#[test]
fn overlay_merge_matches_ordered_map_for_all_small_edit_sets() {
    // Four choices per key: untouched, deleted, changed or changed twice.
    for mask in 0u32..16 {
        let base: Vec<_> = (0..4)
            .filter(|k| mask & (1 << k) != 0)
            .map(|k| (k, k))
            .collect();
        for code in 0u32..256 {
            let mut changes = BTreeMap::new();
            for k in 0..4 {
                match (code >> (2 * k)) & 3 {
                    0 => continue,
                    1 => {
                        changes.insert(k, None);
                    }
                    2 => {
                        changes.insert(k, Some(k + 10));
                    }
                    _ => {
                        changes.insert(k, None);
                        changes.insert(k, Some(k + 20));
                    }
                }
            }
            for lo in 0..4 {
                for hi in lo..4 {
                    let rows: Vec<_> = base
                        .iter()
                        .copied()
                        .filter(|(k, _)| (lo..=hi).contains(k))
                        .collect();
                    let mut oracle: BTreeMap<_, _> = rows.iter().copied().collect();
                    for (&k, &v) in changes.range(lo..=hi) {
                        if let Some(v) = v {
                            oracle.insert(k, v);
                        } else {
                            oracle.remove(&k);
                        }
                    }
                    assert_eq!(
                        merge_overlay(rows, changes.range(lo..=hi)),
                        oracle.into_iter().collect::<Vec<_>>()
                    );
                }
            }
        }
    }
}

#[test]
fn overlay_replacement_preserves_original_key_object() {
    #[derive(Clone)]
    struct Key(u64, &'static str);
    impl PartialEq for Key {
        fn eq(&self, other: &Self) -> bool {
            self.0 == other.0
        }
    }
    impl Eq for Key {}
    impl PartialOrd for Key {
        fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
            Some(self.cmp(other))
        }
    }
    impl Ord for Key {
        fn cmp(&self, other: &Self) -> std::cmp::Ordering {
            self.0.cmp(&other.0)
        }
    }
    let changes = BTreeMap::from([(Key(1, "replacement"), Some(2))]);
    let result = merge_overlay(vec![(Key(1, "original"), 1)], changes.iter());
    assert_eq!((result[0].0.1, result[0].1), ("original", 2));
}

#[cfg(unix)]
impl<K, V, F> ReadSession<K, V, F> {
    /// Read the first `bytes` of the pinned page file, clamped to its
    /// published end. Returns bytes read, not a guarantee of residency.
    /// Includes obsolete pages in that prefix. The kernel may read ahead.
    /// The caller supplies scratch space; no cache entries are admitted.
    /// Positioned reads leave the cursor untouched. On failure earlier
    /// chunks may already have been fetched. An empty request is a no-op.
    pub fn warm_prefix(&self, bytes: u64, scratch: &mut [u8]) -> io::Result<u64> {
        self.warm_range(0, bytes, scratch)
    }

    /// Read the entire published prefix once, starting at a byte offset
    /// and wrapping at the pinned end. Use the first byte after a hot
    /// prefix as the pivot to request that prefix last. Pivots beyond
    /// the end reduce to forward order. Does not guarantee residency.
    /// On error the OS may have cached part of the request.
    pub fn warm_rotated(&self, pivot: u64, scratch: &mut [u8]) -> io::Result<u64> {
        let split = pivot.min(self.page_file_len());
        let suffix = self.warm_range(split, u64::MAX, scratch)?;
        let prefix = self.warm_prefix(split, scratch)?;
        Ok(suffix + prefix)
    }

    /// Published end of this pinned page file, including obsolete pages.
    /// Physical offsets are specific to this file and layout.
    pub fn page_file_len(&self) -> u64 {
        self.pages.as_ref().map_or(0, |reader| reader.end)
    }

    /// Like [Self::warm_prefix], starting at a physical byte offset.
    /// Reads at most `bytes` without rounding or crossing the pinned end.
    /// A start at or beyond the end is a no-op. Kernel readahead and
    /// residency are outside this request budget.
    pub fn warm_range(&self, start: u64, bytes: u64, scratch: &mut [u8]) -> io::Result<u64> {
        use std::os::unix::fs::FileExt;
        let Some(reader) = &self.pages else {
            return Ok(0);
        };
        let count = bytes.min(reader.end.saturating_sub(start));
        if count == 0 {
            return Ok(0);
        }
        let limit = start + count;
        if scratch.is_empty() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "empty warmup buffer",
            ));
        }
        let mut offset = start;
        while offset < limit {
            let n = (limit - offset).min(scratch.len() as u64);
            reader
                .file
                .read_exact_at(&mut scratch[..n as usize], offset)?;
            offset += n;
        }
        Ok(count)
    }
}

/// Opt-in, calibrated prediction for one pinned prefix and access mode.
/// Count only expected cold touches, not all requests. Budget is the
/// allowance after reserving memory for other users, not a residency guarantee.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WarmPolicy {
    pub available_bytes: u64,
    pub cold_touches: u64,
    pub cold_ns: u64,
    pub hot_ns: u64,
    pub setup_ns: u64,
}
impl WarmPolicy {
    /// Ties stay on demand. Both multiplicands fit in u64.
    pub fn should_warm(self, prefix_bytes: u64) -> bool {
        prefix_bytes != 0
            && prefix_bytes <= self.available_bytes
            && u128::from(self.cold_touches) * u128::from(self.cold_ns.saturating_sub(self.hot_ns))
                > u128::from(self.setup_ns)
    }
}

#[cfg(unix)]
impl<K, V, F> ReadSession<K, V, F> {
    /// Warm the whole published prefix if it fits and predicted savings
    /// exceed setup. A skipped warmup returns zero without touching scratch.
    /// An I/O failure is reported; no query or retry is performed here.
    pub fn warm_if_beneficial(&self, policy: WarmPolicy, scratch: &mut [u8]) -> io::Result<u64> {
        let end = self.pages.as_ref().map_or(0, |reader| reader.end);
        if policy.should_warm(end) {
            self.warm_prefix(end, scratch)
        } else {
            Ok(0)
        }
    }
}

#[cfg(target_os = "linux")]
impl<K, V, F> ReadSession<K, V, F> {
    // Only called by one exclusive pipeline with two read_session pins.
    // Both shared arena locks overlap: reclaim_lock cannot succeed between
    // these snapshots. The writer only appends to the pinned file prefix.
    pub(super) fn inherit_pinned_pages(&mut self, old: Self) {
        use std::os::unix::fs::MetadataExt;
        if old.pool.meter.is_some()
            || self.pool.meter.is_some()
            || old.pool.protected.is_some()
            || self.pool.protected.is_some()
            || old.pool.policy != self.pool.policy
            || old.pool.fifo.is_empty()
            || self.state.arena != old.state.arena
            || self.state.generation <= old.state.generation
            || self.state.end <= old.state.end
            || self.pool.root_address < old.state.end
        {
            return;
        }
        let same = |a: &File, b: &File| {
            matches!((a.metadata(),b.metadata()),
            (Ok(x),Ok(y)) if x.dev()==y.dev() && x.ino()==y.ino())
        };
        let (Some(a), Some(b), Some(x), Some(y)) =
            (&self._lock, &old._lock, &self.pages, &old.pages)
        else {
            return;
        };
        if !same(a, b) || !same(&x.file, &y.file) {
            return;
        }
        let root = self.pool.root_entry.take();
        let address = self.pool.root_address;
        // Retire the old dedicated slot before changing its address. The
        // previous root may still be a child, in which case a miss reloads it.
        self.pool = old.pool;
        if let Some((_, charge)) = self.pool.root_entry.take() {
            let slot = self
                .pool
                .fifo
                .iter()
                .position(|&a| a == self.pool.root_address)
                .expect("resident root in FIFO");
            self.pool.fifo.remove(slot);
            self.pool.stats.pages = self.pool.fifo.len();
            self.pool.stats.bytes = cache_release(self.pool.stats.bytes, charge);
        }
        self.pool.root_address = address;
        if let Some((page, charge)) = root {
            self.pool.admit(address, page, charge);
        }
        self.pool.stats.hits = 0;
        self.pool.stats.misses = 0;
        self.pool.stats.evictions = 0;
    }
}

/// Optional Linux page-table population for a newly mapped frozen view.
/// Limits apply to the requested range, not residency or kernel readahead.
#[cfg(all(target_os = "linux", feature = "mmap"))]
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub enum FrozenPrefault {
    #[default]
    Lazy,
    Inline {
        bytes: usize,
    },
    Worker {
        bytes: usize,
    },
}

#[cfg(all(target_os = "linux", feature = "mmap"))]
pub(super) struct PrefaultJob {
    map: std::sync::Arc<memmap2::Mmap>,
    // Release the mapping before its guard, including on spawn failure.
    _guard: std::sync::Arc<File>,
    len: usize,
}

#[cfg(all(target_os = "linux", feature = "mmap"))]
impl PrefaultJob {
    pub(super) fn run(self) {
        // Unsupported kernel, partial population or pressure: the mapping
        // remains readable via normal demand faults. Never skip log sync.
        let _ = self
            .map
            .advise_range(memmap2::Advice::PopulateRead, 0, self.len);
    }
}

#[cfg(all(target_os = "linux", feature = "mmap"))]
impl<K, V, F> ReadSession<K, V, F> {
    pub(super) fn prefault_job(&self, policy: FrozenPrefault) -> Option<PrefaultJob> {
        let budget = match policy {
            FrozenPrefault::Lazy => return None,
            FrozenPrefault::Inline { bytes } | FrozenPrefault::Worker { bytes } => bytes,
        };
        let map = self.pages.as_ref()?.mapping.as_ref()?;
        let len = budget.min(map.len());
        if len == 0 {
            return None;
        }
        let job = PrefaultJob {
            map: map.clone(),
            _guard: self._lock.as_ref()?.clone(),
            len,
        };
        if matches!(policy, FrozenPrefault::Inline { .. }) {
            job.run();
            None
        } else {
            Some(job)
        }
    }
}

/// Fixed-size physical leaf histogram for a single observation window.
/// Retains a file handle (not the arena lock) to prevent inode reuse.
/// Drop the profile after choosing a pivot to release unlinked storage.
#[cfg(unix)]
pub struct LeafHeat {
    file: Option<std::sync::Arc<File>>,
    version: (u64, u64, u64),
    bins: Vec<u64>,
    samples: u64,
}

#[cfg(unix)]
impl LeafHeat {
    pub fn samples(&self) -> u64 {
        self.samples
    }
    pub fn counts(&self) -> &[u64] {
        &self.bins
    }
    pub fn reset(&mut self) {
        self.bins.fill(0);
        self.samples = 0;
    }
}

#[cfg(unix)]
impl<K, V, F> ReadSession<K, V, F> {
    /// Choose the histogram resolution and memory cost (eight bytes per bin).
    pub fn leaf_heat(&self, bins: std::num::NonZeroUsize) -> io::Result<LeafHeat> {
        let mut counts = Vec::new();
        counts
            .try_reserve_exact(bins.get())
            .map_err(io::Error::other)?;
        counts.resize(bins.get(), 0);
        Ok(LeafHeat {
            file: self.pages.as_ref().map(|r| r.file.clone()),
            version: (
                self.state.generation,
                self.state.manifest,
                self.page_file_len(),
            ),
            bins: counts,
            samples: 0,
        })
    }

    /// Choose the byte immediately after a strict majority bin. Forward
    /// order wins without a majority, on stale physical identity, or
    /// when the last bin is hot. Reopen of the same version is supported.
    /// A page offset is a hint only. Round down to a caller-selected unit.
    pub fn observed_pivot(
        &self,
        heat: &LeafHeat,
        minimum: std::num::NonZeroU64,
        unit: std::num::NonZeroU64,
    ) -> io::Result<u64> {
        let Some(i) = self.majority_bin(heat, minimum)? else {
            return Ok(0);
        };
        let end = self.page_file_len();
        if i + 1 == heat.bins.len() {
            return Ok(0);
        }
        let cut = (u128::from(end) * (i + 1) as u128 / heat.bins.len() as u128) as u64;
        Ok(cut - cut % unit)
    }

    /// Plan a corrective read after a rotated full warmup. No I/O on
    /// page data. If the new majority bin starts in the first `at_risk`
    /// bytes read (potential eviction victims), suggest its leading
    /// bytes, capped by `budget`. Neither argument guarantees residency.
    /// The caller schedules warm_range separately and controls retries.
    pub fn warm_correction(
        &self,
        heat: &LeafHeat,
        minimum: std::num::NonZeroU64,
        pivot: u64,
        at_risk: u64,
        budget: u64,
    ) -> io::Result<Option<std::ops::Range<u64>>> {
        if budget == 0 || at_risk == 0 {
            return Ok(None);
        }
        let Some(i) = self.majority_bin(heat, minimum)? else {
            return Ok(None);
        };
        let end = self.page_file_len();
        // Invert floor(offset * bins / end) using ceiling division.
        let edge =
            |n: usize| (u128::from(end) * n as u128).div_ceil(heat.bins.len() as u128) as u64;
        let start = edge(i);
        let cut = pivot.min(end);
        let distance = if start >= cut {
            start - cut
        } else {
            end - cut + start
        };
        if distance >= at_risk {
            return Ok(None);
        }
        let len = budget.min(edge(i + 1) - start);
        Ok((len > 0).then_some(start..start + len))
    }

    fn majority_bin(
        &self,
        heat: &LeafHeat,
        minimum: std::num::NonZeroU64,
    ) -> io::Result<Option<usize>> {
        use std::os::unix::fs::MetadataExt;
        let end = self.page_file_len();
        if heat.samples < minimum.get()
            || heat.version != (self.state.generation, self.state.manifest, end)
        {
            return Ok(None);
        }
        let (Some(reader), Some(file)) = (&self.pages, &heat.file) else {
            return Ok(None);
        };
        let a = reader.file.metadata()?;
        let b = file.metadata()?;
        if (a.dev(), a.ino()) != (b.dev(), b.ino()) {
            return Ok(None);
        }
        let Some(i) = heat.bins.iter().position(|n| *n > heat.samples / 2) else {
            return Ok(None);
        };
        Ok(Some(i))
    }
}

#[cfg(all(unix, feature = "postcard"))]
impl<K: Clone + Ord + DeserializeOwned> ReadSession<K, crate::BinaryValue, crate::Postcard> {
    /// Same lookup as get_binary. Only observations from the originating
    /// session count. Misses reaching a validated leaf count as touches.
    pub fn observe_binary(
        &mut self,
        key: &K,
        unit: std::num::NonZeroU64,
        heat: &mut LeafHeat,
    ) -> io::Result<Option<crate::BinaryValue>> {
        let end = self.page_file_len();
        let bound = matches!((&self.pages,&heat.file),(Some(r),Some(f)) if std::sync::Arc::ptr_eq(&r.file,f))
            && heat.version == (self.state.generation, self.state.manifest, end);
        let address = std::cell::Cell::new(None);
        let result = self.binary_observed(key, unit, |offset| address.set(Some(offset)))?;
        if let Some(offset) = address.get()
            && bound
            && offset < end
            && heat.samples < u64::MAX
        {
            let i = (u128::from(offset) * heat.bins.len() as u128 / u128::from(end)) as usize;
            heat.bins[i] += 1;
            heat.samples += 1;
        }
        Ok(result)
    }
}

#[test]
fn priority_reserves_branch_charge_and_evicts_in_class_order() {
    let mut pool = Pool::<u64, u64> {
        policy: CachePolicy::All {
            pages: 3,
            bytes: 10,
        },
        root_address: 1,
        root_entry: None,
        tags: Vec::new(),
        direct: Vec::new(),
        entries: HashMap::new(),
        fifo: VecDeque::new(),
        protected: Some(Box::default()),
        meter: None,
        shared: false,
        scan: ScanCacheStats::default(),
        stats: CacheStats::default(),
    };
    pool.admit(1, Page::Branch(vec![]), 4);
    pool.admit(2, Page::Leaf(vec![]), 3);
    pool.admit(3, Page::Leaf(vec![]), 3);
    pool.admit(4, Page::Leaf(vec![]), 7);
    assert_eq!(pool.fifo, [2, 3]);
    pool.admit(5, Page::Leaf(vec![]), 4);
    assert_eq!(pool.fifo, [5]);
    assert!(pool.root_entry.is_some());
    pool.admit(6, Page::Branch(vec![]), 6);
    assert_eq!(pool.protected.as_ref().unwrap().addresses, [1, 6]);
    pool.admit(7, Page::Branch(vec![]), 4);
    assert!(pool.root_entry.is_none());
    assert_eq!(pool.protected.as_ref().unwrap().addresses, [6, 7]);
    assert_eq!(
        (pool.stats.pages, pool.stats.bytes, pool.stats.evictions),
        (2, 10, 4)
    );
}

#[cfg(all(test, unix))]
#[test]
fn stale_aligned_buffer_cannot_complete_a_truncated_record() -> io::Result<()> {
    let mut file = tempfile::tempfile()?;
    let mut scratch = vec![0x55; 8192];
    file.write_all(&16u32.to_le_bytes())?;
    file.write_all(&[0x11; 16])?;
    file.write_all(&[0x22; 16])?;
    assert_eq!(
        positioned_buffer(&file, 0, 36, &mut scratch, None, |b| Ok(b.to_vec()))?,
        (vec![0x11; 16], 20)
    );
    for end in [0, 3, 4, 19] {
        assert!(positioned_buffer(&file, 0, end, &mut scratch, None, |_| Ok(())).is_err());
    }
    for bytes in [19, 5, 4, 3, 0] {
        file.set_len(bytes)?;
        let err = positioned_buffer(&file, 0, 36, &mut scratch, None, |_| Ok(())).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::UnexpectedEof);
    }
    Ok(())
}

#[cfg(feature = "postcard")]
#[test]
fn pinned_reader_rejects_a_repeated_valid_leaf() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, u64, crate::Postcard>::open(dir.path(), 1)?;
    db.load_sorted(0, [(1, 10), (2, 20)])?;
    let session = db.read_session(CachePolicy::Disabled)?;
    let link = session.state.root.as_ref().unwrap();
    for width in [0, DEFAULT_VISIT_WINDOW] {
        let mut read = session.pinned_reader(width);
        assert!(matches!(read(link)?, Page::Leaf(_)));
        assert!(matches!(read(link), Err(e) if e.kind()==io::ErrorKind::InvalidData));
    }
    Ok(())
}
