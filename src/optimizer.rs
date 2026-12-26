//! Read-only planning for ordered, unique u64 addresses.
use crate::{
    Addressing, CostFormula, CostVariable, Estimate, FullScan, IdRecords, IterationOrder,
    OrderedAddresses, OrderedRange, PersistentBPlusTree, RecordPredicate, SearchStrategy,
    Statistics, WorkloadScale,
};
use std::sync::LazyLock;

/// A range-capable collection with constant-time cardinality.
pub trait QueryStats: OrderedAddresses<Address = u64> {
    fn entry_count(&self) -> usize;
    /// Does the range iterator buffer candidates before filtering?
    const BUFFERS_RANGE: bool;
    fn pending_index_edits(&self) -> bool {
        false
    }
    /// Sorted IDs for owned indexes. None disables this access path.
    fn posting_ids(&self, _text: &str) -> Option<&[u64]> {
        None
    }
    fn live_estimate<T: AsRef<str>>(&self, _p: &RecordPredicate<T>) -> Option<Estimate> {
        None
    }
    /// Entries must be unique and in ascending ID order.
    /// None means unavailable. Some(empty) means a verified miss on this version.
    fn postings(&self, _text: &str) -> Option<&[(u64, &Self::Item)]> {
        None
    }
}

impl<V> QueryStats for PersistentBPlusTree<u64, V> {
    fn entry_count(&self) -> usize {
        self.len()
    }
    const BUFFERS_RANGE: bool = true;
}

impl QueryStats for IdRecords {
    fn entry_count(&self) -> usize {
        self.restrict(..).len()
    }
    const BUFFERS_RANGE: bool = false;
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

/// Estimated work units for this version and predicate, not elapsed time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QueryPlan {
    pub path: AccessPath,
    pub entries: u64,
    pub candidate_upper_bound: u64,
    /// Estimated range entries before the residual text filter.
    pub estimated_candidates: u64,
    /// Estimated final output, when statistics are available.
    pub estimated_matches: Option<u64>,
    pub scan_work: u64,
    /// None when ordered access is ineligible or estimation failed.
    pub range_work: Option<u64>,
    /// Current frequency before applying residual conditions.
    pub hash_candidates: Option<u64>,
    pub hash_work: Option<u64>,
    pub hash_unavailable: Option<HashUnavailable>,
}

/// Choose the cheaper eligible path. Ties favor streaming the whole collection.
#[derive(Clone, Copy, Debug)]
pub struct Auto;

static SEEK: LazyLock<CostFormula> = LazyLock::new(|| {
    CostFormula::constant(2).ceil_log(CostFormula::variable(CostVariable::EntryCount))
});

pub(crate) fn lookup_key<T: AsRef<str>>(p: &RecordPredicate<T>) -> Option<&str> {
    match p {
        RecordPredicate::TextEq(t) => Some(t.as_ref()),
        RecordPredicate::IdBetween(_) => None,
        RecordPredicate::And(a, b) => lookup_key(a).or_else(|| lookup_key(b)),
    }
}

impl Auto {
    pub fn explain<C: QueryStats, T: AsRef<str>>(
        self,
        collection: &C,
        predicate: &RecordPredicate<T>,
    ) -> QueryPlan {
        plan(collection, predicate, collection.live_estimate(predicate))
    }

    pub fn with_statistics<S>(self, stats: &S) -> WithStatistics<'_, S> {
        WithStatistics(stats)
    }
}

/// Automatic planning with a borrowed distribution summary.
pub struct WithStatistics<'s, S>(&'s S);

impl<S> WithStatistics<'_, S> {
    pub fn explain<C: QueryStats, T: AsRef<str>>(
        &self,
        collection: &C,
        predicate: &RecordPredicate<T>,
    ) -> QueryPlan
    where
        S: Statistics<T>,
    {
        let n = collection.entry_count() as u64;
        plan(collection, predicate, self.0.estimate(predicate, n))
    }
}

fn plan<C: QueryStats, T: AsRef<str>>(
    collection: &C,
    predicate: &RecordPredicate<T>,
    estimate: Option<Estimate>,
) -> QueryPlan {
    plan_for(collection, predicate, estimate, false)
}

pub(crate) fn plan_for<C: QueryStats, T: AsRef<str>>(
    collection: &C,
    predicate: &RecordPredicate<T>,
    estimate: Option<Estimate>,
    streaming_tree: bool,
) -> QueryPlan {
    let entries = collection.entry_count() as u64;
    let bounds = predicate.id_bounds();
    let width = if bounds.is_empty() {
        0
    } else {
        (bounds.end() - bounds.start()).saturating_add(1)
    };
    let candidate_upper_bound = entries.min(width);
    // Estimates never become bounds. A full-domain range always reads all entries.
    let estimated_candidates = match estimate {
        Some(e) if bounds != (0..=u64::MAX) => e.candidates.min(candidate_upper_bound),
        _ => candidate_upper_bound,
    };
    let estimated_matches = estimate.map(|e| e.matches.min(estimated_candidates));
    let eligible = matches!(
        (C::SHAPE.addressing, C::SHAPE.order),
        (Addressing::UniqueId { .. }, IterationOrder::AscendingId)
            | (Addressing::UniqueKey, IterationOrder::AscendingKey)
    );
    let scale = WorkloadScale {
        entry_count: entries,
        collection_count: 1,
        data_bytes: 0,
        change_bytes: 0,
        page_bytes: 0,
        fanout: 0,
    };
    let scan_work = entries;
    let range_work = if eligible {
        SEEK.evaluate(scale).ok().map(|seek| {
            // Tree: one descent, buffer then filter. Slice: two binary searches.
            if streaming_tree {
                seek.saturating_add(estimated_candidates)
            } else if C::BUFFERS_RANGE {
                seek.saturating_add(estimated_candidates.saturating_mul(2))
            } else {
                seek.saturating_mul(2).saturating_add(estimated_candidates)
            }
        })
    } else {
        None
    };
    // Read the live posting length, including IDs outside the residual range.
    let key = lookup_key(predicate);
    let eligible_key = key.filter(|_| !collection.pending_index_edits());
    let posting = eligible_key.and_then(|t| collection.postings(t));
    let ids = eligible_key.and_then(|t| collection.posting_ids(t));
    let hash_candidates = posting
        .map(|v| v.len() as u64)
        .or_else(|| ids.map(|v| v.len() as u64));
    // Owned postings require an additional primary lookup per candidate.
    let unit = if posting.is_none() && ids.is_some() {
        SEEK.evaluate(scale).unwrap_or(u64::MAX).saturating_add(2)
    } else {
        2
    };
    let hash_work = hash_candidates.map(|n| n.saturating_mul(unit).saturating_add(1));
    let path = match (hash_work, range_work) {
        (Some(h), r) if h < scan_work && r.is_none_or(|w| h < w) => AccessPath::HashLookup,
        (_, Some(cost)) if cost < scan_work => AccessPath::OrderedRange,
        _ => AccessPath::FullScan,
    };
    QueryPlan {
        path,
        entries,
        candidate_upper_bound,
        estimated_candidates,
        estimated_matches,
        scan_work,
        range_work,
        hash_candidates,
        hash_work,
        hash_unavailable: match (key, eligible_key, hash_candidates) {
            (None, _, _) => Some(HashUnavailable::NoEquality),
            (_, None, _) => Some(HashUnavailable::PendingMaintenance),
            (_, _, None) => Some(HashUnavailable::NoIndex),
            _ => None,
        },
    }
}

impl<C: QueryStats, T: AsRef<str>> SearchStrategy<C, T> for Auto {
    fn candidates<'a>(
        self,
        c: &'a C,
        p: &RecordPredicate<T>,
    ) -> impl Iterator<Item = (u64, &'a C::Item)> + use<'a, C, T> {
        self.explain(c, p).path.candidates(c, p)
    }
}

impl<'s, C: QueryStats, T: AsRef<str>, S: Statistics<T>> SearchStrategy<C, T>
    for WithStatistics<'s, S>
{
    fn candidates<'a>(
        self,
        c: &'a C,
        p: &RecordPredicate<T>,
    ) -> impl Iterator<Item = (u64, &'a C::Item)> + use<'s, 'a, C, T, S> {
        self.explain(c, p).path.candidates(c, p)
    }
}

impl<C: QueryStats, T: AsRef<str>> SearchStrategy<C, T> for AccessPath {
    fn candidates<'a>(
        self,
        c: &'a C,
        p: &RecordPredicate<T>,
    ) -> impl Iterator<Item = (u64, &'a C::Item)> + use<'a, C, T> {
        // Construct only the chosen iterator, without boxing either path.
        let key = if self == AccessPath::HashLookup && !c.pending_index_edits() {
            lookup_key(p)
        } else {
            None
        };
        let hash = key.and_then(|text| c.postings(text));
        let ids = if hash.is_none() {
            key.and_then(|text| c.posting_ids(text))
        } else {
            None
        };
        let (scan, range) = match self {
            AccessPath::HashLookup if hash.is_some() || ids.is_some() => (None, None),
            AccessPath::HashLookup | AccessPath::FullScan => {
                (Some(FullScan.candidates(c, p)), None)
            }
            AccessPath::OrderedRange => (None, Some(OrderedRange.candidates(c, p))),
        };
        scan.into_iter()
            .flatten()
            .chain(range.into_iter().flatten())
            .chain(hash.into_iter().flatten().copied())
            .chain(
                ids.into_iter()
                    .flatten()
                    .filter_map(move |&id| c.at(id).map(|v| (id, v))),
            )
    }
}

/// Look up a text equality. Scan when the predicate or collection lacks one.
#[derive(Clone, Copy, Debug)]
pub struct HashLookup;

impl<C: QueryStats, T: AsRef<str>> SearchStrategy<C, T> for HashLookup {
    fn candidates<'a>(
        self,
        c: &'a C,
        p: &RecordPredicate<T>,
    ) -> impl Iterator<Item = (u64, &'a C::Item)> + use<'a, C, T> {
        AccessPath::HashLookup.candidates(c, p)
    }
}
