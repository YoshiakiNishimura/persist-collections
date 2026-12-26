//! Optional distribution estimates, separate from the live counts in QueryStats.
use crate::{QueryStats, RecordPredicate};
use crate::{frequencies, top_k};
use persist_collections_proof_kernel::planner::{self, bucket_count, scale_count};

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

const TOP: usize = 16;

struct Bucket {
    first: u64,
    last: u64,
    count: u64,
    frequent: Vec<(String, u64)>,
    other_average: u64,
}

/// Immutable equal-depth summary. Rebuild explicitly to refresh.
pub struct Histogram {
    entries: u64,
    buckets: Vec<Bucket>,
}

struct Builder<'a, I> {
    rows: I,
    texts: Vec<&'a str>,
    buckets: Vec<Bucket>,
}

impl<'a, I: Iterator<Item = (u64, &'a str)>> planner::HistogramStream for Builder<'a, I> {
    fn read_id(&mut self) -> Option<u64> {
        let (id, text) = self.rows.next()?;
        self.texts.push(text);
        Some(id)
    }

    fn emit(&mut self, first: u64, last: u64, count: u64) {
        let counts = frequencies(std::mem::take(&mut self.texts));
        let distinct = counts.len();
        let best = top_k(counts, TOP);
        let retained = crate::sum(crate::map(&best, |(_, n)| *n))
            .expect("retained frequencies are bounded by the bucket count");
        let other_average = planner::tail_average(count - retained, (distinct - best.len()) as u64);
        let frequent = best.into_iter().map(|(s, n)| (s.to_owned(), n)).collect();
        self.buckets.push(Bucket {
            first,
            last,
            count,
            frequent,
            other_average,
        });
    }
}

impl Histogram {
    /// One ordered pass. Retains at most 64 buckets with 16 text values each.
    pub fn analyze<C: QueryStats>(collection: &C) -> Self
    where
        C::Item: AsRef<str>,
    {
        let entries = collection.entry_count() as u64;
        let mut builder = Builder {
            rows: collection
                .entries()
                .map(|(id, value)| (id, value.as_ref()))
                .fuse(),
            texts: Vec::new(),
            buckets: Vec::new(),
        };
        planner::analyze(&mut builder, entries);
        Self {
            entries,
            buckets: builder.buckets,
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
            let (lo, hi) = planner::clip_bucket(b.first, b.last, *bounds.start(), *bounds.end());
            let k = bucket_count(b.first, b.last, b.count, lo, hi);
            if k == 0 {
                continue;
            }
            candidates += k;
            let frequency = match text {
                Ok(None) => b.count,
                Ok(Some(t)) => b
                    .frequent
                    .iter()
                    .find(|(s, _)| s == t)
                    .map(|(_, n)| *n)
                    .unwrap_or(b.other_average),
                Err(()) => 0,
            };
            matches += scale_count(frequency, k, b.count);
        }
        let scale = |n| scale_count(n, live_entries, self.entries);
        Some(Estimate {
            candidates: scale(candidates),
            matches: scale(matches),
        })
    }
}

// Equal-width strata. Weight each sampled key by its stratum size so
// the estimated frequencies always sum to the live cardinality.
pub(crate) fn join_sample<K: Ord, V>(rows: &[(K, V)]) -> std::collections::BTreeMap<&K, u64> {
    let mut counts = std::collections::BTreeMap::new();
    let n = rows.len().min(128);
    let mut start = 0;
    for i in 1..=n {
        let end = (i as u128 * rows.len() as u128 / n as u128) as usize;
        *counts
            .entry(&rows[start + (end - start) / 2].0)
            .or_default() += (end - start) as u64;
        start = end;
    }
    counts
}

pub(crate) fn join_matches<K: Ord, L, R>(
    left: &[(K, L)],
    right: &[(K, R)],
    hint: impl Fn(&K, u64) -> Option<u64>,
) -> u64 {
    if left.is_empty() || right.is_empty() {
        return 0;
    }
    let mut sample = None;
    let n = right.len() as u64;
    join_sample(left).into_iter().fold(0u64, |sum, (k, count)| {
        let frequency = hint(k, n).unwrap_or_else(|| {
            *sample
                .get_or_insert_with(|| join_sample(right))
                .get(k)
                .unwrap_or(&0)
        });
        sum.saturating_add(count.saturating_mul(frequency.min(n)))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AssociateKey, PersistentBPlusTree};

    #[test]
    fn generated_buckets_match_sorted_reference() -> std::io::Result<()> {
        // Sparse keys, a short tail, ties across the top-16 cutoff, and
        // a nonintegral mean among the discarded values.
        for n in [0usize, 1, 63, 64, 65, 127, 128, 129, 4095] {
            let mut tree = PersistentBPlusTree::new();
            let rows: Vec<_> = (0..n)
                .map(|i| {
                    let key = i as u64 * 11;
                    let text = format!("t{:02}", (i % 64) % 23);
                    (key, text)
                })
                .collect();
            for (key, text) in &rows {
                tree.associate_key(*key, text.clone())?;
            }
            let h = Histogram::analyze(&tree);
            let chunks = rows.chunks(n.div_ceil(64).max(1));
            assert_eq!(h.entries, n as u64);
            assert_eq!(h.buckets.len(), chunks.len());
            for (b, chunk) in h.buckets.iter().zip(chunks) {
                assert_eq!(
                    (b.first, b.last, b.count),
                    (chunk[0].0, chunk.last().unwrap().0, chunk.len() as u64)
                );
                let mut counts = std::collections::BTreeMap::new();
                for (_, text) in chunk {
                    *counts.entry(text.clone()).or_insert(0u64) += 1;
                }
                let mut sorted: Vec<_> = counts.into_iter().collect();
                sorted.sort_by_key(|(text, n)| (std::cmp::Reverse(*n), text.clone()));
                let tail = &sorted[16.min(sorted.len())..];
                let avg = tail
                    .iter()
                    .map(|(_, n)| n)
                    .sum::<u64>()
                    .div_ceil(tail.len().max(1) as u64);
                assert_eq!(b.other_average, avg);
                assert_eq!(b.frequent, sorted.into_iter().take(16).collect::<Vec<_>>());
            }
        }
        Ok(())
    }
}
