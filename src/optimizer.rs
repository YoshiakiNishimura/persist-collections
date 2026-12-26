//! Read-only planning for ordered, unique u64 addresses.
use crate::{
    Estimate, FullScan, IdRecords, OrderedAddresses, OrderedRange, PersistentBPlusTree,
    RecordPredicate, SearchStrategy, Statistics,
};
use persist_collections_proof_kernel::planner::{self, SearchMode};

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

pub use persist_collections_proof_kernel::planner::{AccessPath, HashUnavailable};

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
pub struct WithStatistics<'s, S>(pub(crate) &'s S);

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
    plan_for(collection, predicate, estimate, false, SearchMode::Auto)
}

pub(crate) fn plan_for<C: QueryStats, T: AsRef<str>>(
    collection: &C,
    predicate: &RecordPredicate<T>,
    estimate: Option<Estimate>,
    streaming_tree: bool,
    mode: SearchMode,
) -> QueryPlan {
    let entries = collection.entry_count() as u64;
    let bounds = predicate.id_bounds();
    let candidate_upper_bound = planner::upper_count(entries, *bounds.start(), *bounds.end());
    // Estimates never become bounds. A full-domain range always reads all entries.
    let estimated_candidates = planner::candidate_count(
        candidate_upper_bound,
        bounds == (0..=u64::MAX),
        estimate.map(|e| e.candidates),
    );
    let estimated_matches = estimate.map(|e| e.matches.min(estimated_candidates));
    let eligible = planner::ordered_allowed(C::SHAPE.addressing, C::SHAPE.order);
    let scan_work = entries;
    let seek = planner::seek_cost(entries);
    let range_work = eligible
        .then(|| planner::range_cost(seek, estimated_candidates, streaming_tree, C::BUFFERS_RANGE));
    // Read the live posting length, including IDs outside the residual range.
    let key = lookup_key(predicate);
    let pending = collection.pending_index_edits();
    let eligible_key = key.filter(|_| planner::hash_allowed(key.is_some(), pending));
    let posting = eligible_key.and_then(|t| collection.postings(t));
    let ids = eligible_key.and_then(|t| collection.posting_ids(t));
    let hash_candidates = posting
        .map(|v| v.len() as u64)
        .or_else(|| ids.map(|v| v.len() as u64));
    // Owned postings require an additional primary lookup per candidate.
    let hash_work = hash_candidates.map(|n| planner::hash_cost(seek, n, posting.is_none()));
    let path = planner::choose_path(
        mode,
        scan_work,
        range_work,
        hash_work,
        key.is_some(),
        pending,
    );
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
        hash_unavailable: planner::hash_reason(key.is_some(), pending, hash_candidates.is_some()),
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
        let key = if self == AccessPath::HashLookup {
            lookup_key(p).filter(|_| planner::hash_allowed(true, c.pending_index_edits()))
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
            AccessPath::OrderedRange => (None, Some(OrderedRange.candidates(c, p))),
            _ => (Some(FullScan.candidates(c, p)), None),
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

use crate::{CostVector, JoinPlan, JoinProperties, JoinStrategy, JoinTable, choose_join};

/// Estimated incremental CPU work after input preparation. Omitted
/// resource dimensions are unmodeled. Missing paths are ineligible.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct JoinCosts {
    pub left: u64,
    pub right: u64,
    pub matches: u64,
    pub nested: CostVector,
    pub merge: Option<CostVector>,
    pub index: Option<CostVector>,
    pub hash: Option<CostVector>,
}

impl JoinCosts {
    pub fn minimum_work(self) -> u64 {
        match self.cheapest() {
            JoinStrategy::NestedLoop => self.nested,
            JoinStrategy::Merge => self.merge.unwrap(),
            JoinStrategy::Index => self.index.unwrap(),
            JoinStrategy::Hash => self.hash.unwrap(),
            JoinStrategy::Auto => unreachable!(),
        }
        .work_units
    }

    pub fn cheapest(&self) -> JoinStrategy {
        let work = |c: CostVector| c.work_units;
        persist_collections_proof_kernel::joining::cheapest(
            self.nested.work_units,
            self.merge.map(work),
            self.index.map(work),
            self.hash.map(work),
        )
    }
}

impl Auto {
    /// Score eligible paths using current capabilities and advisory output size.
    pub fn explain_join(
        self,
        properties: JoinProperties,
        left: u64,
        right: u64,
        matches: u64,
    ) -> JoinCosts {
        let product = left.saturating_mul(right);
        let matches = matches.min(product);
        let input = left.saturating_add(right);
        let work = |units: u64| CostVector {
            work_units: units.saturating_add(matches),
            ..Default::default()
        };
        let eligible = |path, units| choose_join(path, properties).map(|_| work(units));
        JoinCosts {
            left,
            right,
            matches,
            nested: work(product),
            merge: eligible(JoinStrategy::Merge, input),
            index: eligible(
                JoinStrategy::Index,
                planner::range_cost(
                    left.saturating_mul(planner::seek_cost(right).saturating_add(1)),
                    matches,
                    true,
                    false,
                ),
            ),
            hash: eligible(
                JoinStrategy::Hash,
                planner::hash_cost(0, input, false).saturating_add(matches),
            ),
        }
    }
}

impl<S> WithStatistics<'_, S> {
    /// Use a right-side TextEq summary. Statistics can never supply rows or capabilities.
    pub fn plan_join<'a, K: Ord + std::hash::Hash, L, R>(
        &self,
        table: &'a JoinTable<K, R>,
        left: impl IntoIterator<Item = L>,
        key: impl Fn(&L) -> K,
    ) -> JoinPlan<'a, K, L, R>
    where
        S: for<'k> Statistics<&'k K>,
    {
        table.optimized(left, key, |k, n| {
            self.0
                .estimate(&RecordPredicate::TextEq(k), n)
                .map(|e| e.matches)
        })
    }
}
