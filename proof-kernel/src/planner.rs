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
