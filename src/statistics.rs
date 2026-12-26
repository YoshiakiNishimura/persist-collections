//! Optional distribution estimates, separate from the live counts in QueryStats.
use crate::{QueryStats, RecordPredicate};
use std::collections::HashMap;

/// Estimated rows read by an ID range and rows surviving the full predicate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Estimate {
    pub candidates: u64,
    pub matches: u64,
}

/// Advisory only. Return None to use the current width bound.
pub trait Statistics<T> {
    fn estimate(&self, predicate: &RecordPredicate<T>, live_entries: u64) -> Option<Estimate>;
}

/// Use only the range-width bound for planning. Index availability and
/// the exact length of a hash posting remain properties of the access path.
#[derive(Clone, Copy, Debug)]
pub struct NoStatistics;

impl<T> Statistics<T> for NoStatistics {
    fn estimate(&self, _: &RecordPredicate<T>, _: u64) -> Option<Estimate> {
        None
    }
}

const BUCKETS: usize = 64;
const TOP: usize = 16;

struct Bucket {
    first: u64,
    last: u64,
    count: u64,
    frequent: HashMap<String, u64>,
    other_average: u64,
}

/// Immutable equal-depth summary. Rebuild explicitly to refresh.
pub struct Histogram {
    entries: u64,
    buckets: Vec<Bucket>,
}

impl Histogram {
    /// One ordered pass. Retains at most 64 buckets with 16 text values each.
    pub fn analyze<C: QueryStats>(collection: &C) -> Self
    where
        C::Item: AsRef<str>,
    {
        let entries = collection.entry_count();
        let depth = entries.div_ceil(BUCKETS).max(1);
        let mut rows = collection.entries().peekable();
        let mut buckets = Vec::new();
        while let Some(&(first, _)) = rows.peek() {
            let mut counts = HashMap::new();
            let mut last = first;
            let mut count = 0u64;
            for (id, value) in rows.by_ref().take(depth) {
                *counts.entry(value.as_ref()).or_insert(0u64) += 1;
                last = id;
                count += 1;
            }
            let mut values: Vec<_> = counts.into_iter().collect();
            let mut other_average = 0;
            if values.len() > TOP {
                values
                    .select_nth_unstable_by(TOP, |(a, x), (b, y)| y.cmp(x).then_with(|| a.cmp(b)));
                let rest = &values[TOP..];
                other_average = rest
                    .iter()
                    .map(|(_, n)| n)
                    .sum::<u64>()
                    .div_ceil(rest.len() as u64);
                values.truncate(TOP);
            }
            let frequent = values.into_iter().map(|(s, n)| (s.to_owned(), n)).collect();
            buckets.push(Bucket {
                first,
                last,
                count,
                frequent,
                other_average,
            });
        }
        Self {
            entries: entries as u64,
            buckets,
        }
    }
}

// Equalities on the same field are redundant or contradictory, never independent.
pub(crate) fn equality<T: AsRef<str>>(p: &RecordPredicate<T>) -> Result<Option<&str>, ()> {
    match p {
        RecordPredicate::IdBetween(_) => Ok(None),
        RecordPredicate::TextEq(t) => Ok(Some(t.as_ref())),
        RecordPredicate::And(a, b) => match (equality(a)?, equality(b)?) {
            (Some(x), Some(y)) if x != y => Err(()),
            (x, y) => Ok(x.or(y)),
        },
    }
}

impl<T: AsRef<str>> Statistics<T> for Histogram {
    fn estimate(&self, predicate: &RecordPredicate<T>, live_entries: u64) -> Option<Estimate> {
        if self.entries == 0 {
            return None;
        }
        let bounds = predicate.id_bounds();
        let text = equality(predicate);
        let (mut candidates, mut matches) = (0u64, 0u64);
        for b in &self.buckets {
            let lo = b.first.max(*bounds.start());
            let hi = b.last.min(*bounds.end());
            if lo > hi || bounds.is_empty() {
                continue;
            }
            // The two boundary keys are known. Only interpolate across the interior.
            let mut k = u64::from(lo == b.first) + u64::from(b.count > 1 && hi == b.last);
            if b.count > 2 {
                let interior = u128::from(hi - lo) + 1 - u128::from(k);
                let width = u128::from(b.last - b.first - 1);
                k += (u128::from(b.count - 2) * interior).div_ceil(width) as u64;
            }
            candidates += k;
            let frequency = match text {
                Ok(None) => b.count,
                Ok(Some(t)) => b.frequent.get(t).copied().unwrap_or(b.other_average),
                Err(()) => 0,
            };
            matches += (u128::from(frequency) * u128::from(k)).div_ceil(u128::from(b.count)) as u64;
        }
        let scale = |n: u64| {
            (u128::from(n) * u128::from(live_entries)).div_ceil(u128::from(self.entries)) as u64
        };
        Some(Estimate {
            candidates: scale(candidates),
            matches: scale(matches),
        })
    }
}
