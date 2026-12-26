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
}

/// Choose the cheaper eligible path. Ties favor streaming the whole collection.
#[derive(Clone, Copy, Debug)]
pub struct Auto;

static SEEK: LazyLock<CostFormula> = LazyLock::new(|| {
    CostFormula::constant(2).ceil_log(CostFormula::variable(CostVariable::EntryCount))
});

impl Auto {
    pub fn explain<C: QueryStats, T>(
        self,
        collection: &C,
        predicate: &RecordPredicate<T>,
    ) -> QueryPlan {
        plan::<C, T>(collection.entry_count() as u64, predicate, None)
    }

    pub fn with_statistics<S>(self, stats: &S) -> WithStatistics<'_, S> {
        WithStatistics(stats)
    }
}

/// Automatic planning with a borrowed distribution summary.
pub struct WithStatistics<'s, S>(&'s S);

impl<S> WithStatistics<'_, S> {
    pub fn explain<C: QueryStats, T>(
        &self,
        collection: &C,
        predicate: &RecordPredicate<T>,
    ) -> QueryPlan
    where
        S: Statistics<T>,
    {
        let n = collection.entry_count() as u64;
        plan::<C, T>(n, predicate, self.0.estimate(predicate, n))
    }
}

fn plan<C: QueryStats, T>(
    entries: u64,
    predicate: &RecordPredicate<T>,
    estimate: Option<Estimate>,
) -> QueryPlan {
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
            if C::BUFFERS_RANGE {
                seek.saturating_add(estimated_candidates.saturating_mul(2))
            } else {
                seek.saturating_mul(2).saturating_add(estimated_candidates)
            }
        })
    } else {
        None
    };
    let path = match range_work {
        Some(cost) if cost < scan_work => AccessPath::OrderedRange,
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
    }
}

impl<C: QueryStats, T> SearchStrategy<C, T> for Auto {
    fn candidates<'a>(
        self,
        c: &'a C,
        p: &RecordPredicate<T>,
    ) -> impl Iterator<Item = (u64, &'a C::Item)> + use<'a, C, T> {
        self.explain(c, p).path.candidates(c, p)
    }
}

impl<'s, C: QueryStats, T, S: Statistics<T>> SearchStrategy<C, T> for WithStatistics<'s, S> {
    fn candidates<'a>(
        self,
        c: &'a C,
        p: &RecordPredicate<T>,
    ) -> impl Iterator<Item = (u64, &'a C::Item)> + use<'s, 'a, C, T, S> {
        self.explain(c, p).path.candidates(c, p)
    }
}

impl<C: QueryStats, T> SearchStrategy<C, T> for AccessPath {
    fn candidates<'a>(
        self,
        c: &'a C,
        p: &RecordPredicate<T>,
    ) -> impl Iterator<Item = (u64, &'a C::Item)> + use<'a, C, T> {
        // Construct only the chosen iterator, without boxing either path.
        let (scan, range) = match self {
            AccessPath::FullScan => (Some(FullScan.candidates(c, p)), None),
            AccessPath::OrderedRange => (None, Some(OrderedRange.candidates(c, p))),
        };
        scan.into_iter()
            .flatten()
            .chain(range.into_iter().flatten())
    }
}
