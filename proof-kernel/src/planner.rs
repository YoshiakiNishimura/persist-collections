//! Pure policy decisions shared with the Lean extraction.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Persistence {
    Snapshot,
    Wal,
    CowBTree,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SearchMode {
    Auto,
    FullScan,
    OrderedRange,
    HashLookup,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StatisticsMode {
    None,
    Histogram,
    Exact,
}

/// The WAL and primary checkpoint are authoritative under every policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IndexRecovery {
    /// Publish a separate checked index after every durable change.
    Saved,
    /// Ignore index files and build from the final recovered rows.
    Rebuild,
    /// Restore the checkpoint index and replay only newer complete frames.
    WalDelta,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum AccessPath {
    FullScan,
    OrderedRange,
    HashLookup,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HashUnavailable {
    NoEquality,
    PendingMaintenance,
    NoIndex,
}

/// How an element can be addressed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Addressing {
    /// An element's position in the sequence. Edits may shift positions.
    Position,
    /// An explicit unique ID that is stable when other records are removed.
    UniqueId { allocation: IdAllocation },
    /// An explicitly supplied unique key in a finite partial function.
    UniqueKey,
}

/// How explicit IDs are assigned.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum IdAllocation {
    /// A successful insertion advances the counter; deletion keeps it.
    /// Restoring an older snapshot also restores its counter.
    Monotonic,
    Unspecified,
}

/// The guaranteed order when enumerating the whole collection.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum IterationOrder {
    Position,
    AscendingId,
    AscendingKey,
    Unspecified,
}

pub fn recovery_allowed(backend: Persistence, recovery: IndexRecovery) -> bool {
    match recovery {
        IndexRecovery::WalDelta => matches!(backend, Persistence::Wal),
        _ => true,
    }
}

pub fn ordered_allowed(address: Addressing, order: IterationOrder) -> bool {
    matches!(
        (address, order),
        (Addressing::UniqueId { .. }, IterationOrder::AscendingId)
            | (Addressing::UniqueKey, IterationOrder::AscendingKey)
    )
}

pub fn effective_statistics(mode: StatisticsMode, pending: bool) -> StatisticsMode {
    match mode {
        StatisticsMode::Exact if pending => StatisticsMode::None,
        _ => mode,
    }
}

pub fn hash_allowed(equality: bool, pending: bool) -> bool {
    equality && !pending
}

pub fn hash_reason(equality: bool, pending: bool, indexed: bool) -> Option<HashUnavailable> {
    if !equality {
        Some(HashUnavailable::NoEquality)
    } else if pending {
        Some(HashUnavailable::PendingMaintenance)
    } else if !indexed {
        Some(HashUnavailable::NoIndex)
    } else {
        None
    }
}

pub fn candidate_count(upper: u64, full: bool, hint: Option<u64>) -> u64 {
    match hint {
        Some(n) if !full && n < upper => n,
        _ => upper,
    }
}

/// Absent cost means unavailable. Strict comparisons prefer scan, then range.
pub fn choose_path(
    mode: SearchMode,
    scan: u64,
    range: Option<u64>,
    hash: Option<u64>,
    equality: bool,
    pending: bool,
) -> AccessPath {
    let usable = hash_allowed(equality, pending);
    let h = if usable { hash } else { None };
    match mode {
        SearchMode::FullScan => AccessPath::FullScan,
        SearchMode::OrderedRange => AccessPath::OrderedRange,
        SearchMode::HashLookup => match h {
            Some(_) => AccessPath::HashLookup,
            None => AccessPath::FullScan,
        },
        SearchMode::Auto => {
            let r = match range {
                Some(n) => n,
                None => scan,
            };
            let cost = match h {
                Some(n) => n,
                None => scan,
            };
            if cost < scan && cost < r {
                AccessPath::HashLookup
            } else if r < scan {
                AccessPath::OrderedRange
            } else {
                AccessPath::FullScan
            }
        }
    }
}

/// Binary seek cost, including empty and singleton collections.
pub fn seek_cost(mut n: u64) -> u64 {
    let mut steps = 0u64;
    while n > 1 {
        n = (n - 1) / 2 + 1;
        steps = steps.saturating_add(1);
    }
    steps
}

pub fn range_cost(seek: u64, k: u64, streaming: bool, buffered: bool) -> u64 {
    let base = seek.saturating_add(k);
    if streaming {
        base
    } else if buffered {
        base.saturating_add(k)
    } else {
        base.saturating_add(seek)
    }
}

pub fn hash_cost(seek: u64, k: u64, owned: bool) -> u64 {
    let unit = if owned { seek.saturating_add(2) } else { 2 };
    let work = (unit as u128) * (k as u128);
    if work >= u64::MAX as u128 {
        u64::MAX
    } else {
        (work as u64).saturating_add(1)
    }
}

pub fn upper_count(n: u64, first: u64, last: u64) -> u64 {
    if first > last {
        return 0;
    }
    let width = (last - first).saturating_add(1);
    if n < width {
        n
    } else {
        width
    }
}

/// ceil(a*b/d), for d > 0 and at least one factor <= d.
pub fn scale_count(a: u64, b: u64, d: u64) -> u64 {
    ((a as u128) * (b as u128)).div_ceil(d as u128) as u64
}

/// Intersection of a nonempty histogram bucket with an inclusive interval.
/// The caller supplies the clipped endpoints and distinct-key count.
pub fn bucket_count(first: u64, last: u64, count: u64, lo: u64, hi: u64) -> u64 {
    if lo > hi {
        return 0;
    }
    let left = if lo == first { 1u64 } else { 0 };
    let ends = if count > 1 && hi == last {
        left + 1
    } else {
        left
    };
    if count <= 2 {
        return ends;
    }
    let interior = ((hi as u128) + 1 - (lo as u128) - (ends as u128)) as u64;
    ends + scale_count(count - 2, interior, last - first - 1)
}

/// Ordered input. Each successful read includes its text in the pending
/// frequency table. Emitting a bucket consumes that table.
pub trait HistogramStream {
    fn read_id(&mut self) -> Option<u64>;
    fn emit(&mut self, first: u64, last: u64, count: u64);
}

fn fill_bucket<S: HistogramStream>(stream: &mut S, depth: u64, first: u64) {
    let mut count = 1;
    let mut last = first;
    while count < depth {
        match stream.read_id() {
            None => break,
            Some(id) => {
                last = id;
                count += 1;
            }
        }
    }
    stream.emit(first, last, count);
}

pub fn analyze<S: HistogramStream>(stream: &mut S, entries: u64) {
    let depth = entries.div_ceil(64);
    while let Some(first) = stream.read_id() {
        fill_bucket(stream, depth, first);
    }
}

pub fn clip_bucket(first: u64, last: u64, start: u64, end: u64) -> (u64, u64) {
    let lo = if first < start { start } else { first };
    let hi = if end < last { end } else { last };
    (lo, hi)
}

pub fn frequency_increment(previous: u64) -> u64 {
    previous + 1
}

pub fn tail_average(sum: u64, distinct: u64) -> u64 {
    if distinct == 0 {
        0
    } else {
        sum.div_ceil(distinct)
    }
}
