//! Batches of inclusive key ranges, and three ways to answer one batch.
//!
//! The library has its own schedules for a batch, `try_visit_ranges`. The
//! three strategies here are built from single-range scans and stay as the
//! reference it is measured against and checked with.
//!
//! A caller holds several ranges at once: the blocks of a report, the
//! neighbourhoods of a set of points, the intervals of a filter. The batch is
//! a function of a seed and a [`Shape`], so every strategy receives the same
//! ranges in the same order.
//!
//! The logical result of a batch is, for each range in the order given, its
//! rows in ascending key order. A range that overlaps another receives the
//! shared rows too: multiplicity is part of the result. The strategies differ
//! only in how they read:
//!
//! | strategy | scans | stored rows read |
//! |---|---|---|
//! | [`each`] | one per range, in the order given | every row once per range that holds it |
//! | [`ascending`] | one per range, by first key | the same |
//! | [`coalesced`] | one per run of touching ranges | every row once |
//!
//! All three deliver the same rows to the same ranges, each range in key
//! order. They do not promise an order between rows of different ranges.
use crate::{cast, pyrandom::PyRandom};

/// An inclusive range: first and last key.
pub type Range = (u64, u64);

/// Where the ranges of a batch lie in the key space.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Layout {
    /// One run: every range starts a fixed step after the one before.
    Dense,
    /// Runs of `degree` ranges, each run in its own stratum of the key space.
    Scattered,
}

impl Layout {
    pub const ALL: [Self; 2] = [Self::Dense, Self::Scattered];

    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Dense => "dense",
            Self::Scattered => "scattered",
        }
    }
}

/// The shape of a batch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// Keys are `0..keys`.
    pub keys: u64,
    /// Ranges in the batch.
    pub ranges: usize,
    /// Keys in every range.
    pub len: u64,
    /// Overlap: a range starts `len / degree` keys after the one before it
    /// in its run, so a key inside a long run lies in `degree` ranges. One
    /// means that ranges touch without sharing a key.
    pub degree: u64,
    pub layout: Layout,
}

impl Shape {
    /// Keys between the starts of two neighbours in a run.
    const fn step(&self) -> u64 {
        self.len / self.degree
    }

    /// Ranges in one run.
    fn run(&self) -> usize {
        match self.layout {
            Layout::Dense => self.ranges,
            Layout::Scattered => cast::to_usize(self.degree),
        }
    }

    /// Keys from the first key of a run to its last.
    fn span(&self) -> u64 {
        (cast::to_u64(self.run()) - 1) * self.step() + self.len
    }
}

/// The ranges of one batch, in the order a caller would hand them over:
/// shuffled, so that no strategy is given a sorted list for free.
///
/// # Panics
///
/// When `len` is not a positive multiple of `degree`, the batch is not whole
/// runs, or the runs do not fit the key space with a gap between them.
#[must_use]
pub fn batch(seed: u64, shape: &Shape) -> Vec<Range> {
    let run = shape.run();
    assert!(shape.degree > 0 && shape.len > 0 && shape.len.is_multiple_of(shape.degree));
    assert!(run > 0 && shape.ranges.is_multiple_of(run));
    let runs = cast::to_u64(shape.ranges / run);
    // A stratum holds one run and at least one key that no range covers, so
    // two runs never touch.
    let stratum = shape.keys / runs;
    assert!(
        stratum > shape.span(),
        "the runs do not fit {} keys",
        shape.keys
    );
    let mut rng = PyRandom::new(seed);
    let mut out = Vec::with_capacity(shape.ranges);
    for r in 0..runs {
        let origin = r * stratum + rng.below(stratum - shape.span());
        for i in 0..cast::to_u64(run) {
            let first = origin + i * shape.step();
            out.push((first, first + shape.len - 1));
        }
    }
    rng.shuffle(&mut out);
    out
}

/// Rows the batch delivers, and distinct keys among them. Their quotient is
/// the measured overlap: how many ranges hold a key on average.
#[must_use]
pub fn coverage(ranges: &[Range]) -> (u64, u64) {
    let rows = ranges.iter().map(|(first, last)| last - first + 1).sum();
    let distinct = runs(ranges)
        .iter()
        .map(|run| run.last - run.first + 1)
        .sum();
    (rows, distinct)
}

/// Ranges that touch or overlap, as one scan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Run {
    pub first: u64,
    pub last: u64,
    /// Positions in the batch of the ranges inside, by first key.
    pub members: Vec<usize>,
}

/// Positions of the ranges by first key, then by last key.
fn by_first(ranges: &[Range]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..ranges.len()).collect();
    order.sort_unstable_by_key(|&i| ranges[i]);
    order
}

/// The batch as maximal runs of touching ranges, in key order. Two ranges
/// touch when no key lies between them.
#[must_use]
pub fn runs(ranges: &[Range]) -> Vec<Run> {
    let mut out: Vec<Run> = Vec::new();
    for i in by_first(ranges) {
        let (first, last) = ranges[i];
        match out.last_mut() {
            Some(run) if first <= run.last.saturating_add(1) => {
                run.last = run.last.max(last);
                run.members.push(i);
            }
            _ => out.push(Run {
                first,
                last,
                members: vec![i],
            }),
        }
    }
    out
}

/// One scan per range, in the order given. `scan` delivers the rows of an
/// inclusive range in key order; `emit` receives the position of the range
/// in the batch with each row.
///
/// # Errors
///
/// With the first error of `scan`.
pub fn each<V, E>(
    ranges: &[Range],
    mut scan: impl FnMut(u64, u64, &mut dyn FnMut(u64, V)) -> Result<(), E>,
    mut emit: impl FnMut(usize, u64, V),
) -> Result<(), E> {
    for (i, &(first, last)) in ranges.iter().enumerate() {
        scan(first, last, &mut |key, value| emit(i, key, value))?;
    }
    Ok(())
}

/// One scan per range, by ascending first key, so that consecutive scans
/// start where the previous one was reading.
///
/// # Errors
///
/// With the first error of `scan`.
pub fn ascending<V, E>(
    ranges: &[Range],
    mut scan: impl FnMut(u64, u64, &mut dyn FnMut(u64, V)) -> Result<(), E>,
    mut emit: impl FnMut(usize, u64, V),
) -> Result<(), E> {
    for i in by_first(ranges) {
        let (first, last) = ranges[i];
        scan(first, last, &mut |key, value| emit(i, key, value))?;
    }
    Ok(())
}

/// One scan per run of touching ranges. Each stored row is read once and
/// handed to every range that holds its key, which is why a row must be
/// `Clone`.
///
/// # Errors
///
/// With the first error of `scan`.
pub fn coalesced<V: Clone, E>(
    ranges: &[Range],
    mut scan: impl FnMut(u64, u64, &mut dyn FnMut(u64, V)) -> Result<(), E>,
    mut emit: impl FnMut(usize, u64, V),
) -> Result<(), E> {
    let mut open: Vec<usize> = Vec::new();
    for run in runs(ranges) {
        open.clear();
        // Members start in key order, so the next one to open is a cursor.
        let mut next = 0;
        scan(run.first, run.last, &mut |key, value: V| {
            while next < run.members.len() && ranges[run.members[next]].0 <= key {
                open.push(run.members[next]);
                next += 1;
            }
            open.retain(|&i| ranges[i].1 >= key);
            let Some((&last, others)) = open.split_last() else {
                return;
            };
            for &i in others {
                emit(i, key, value.clone());
            }
            emit(last, key, value);
        })?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{collections::BTreeMap, convert::Infallible};

    const KEYS: u64 = 1 << 16;

    fn shape(layout: Layout, len: u64, degree: u64) -> Shape {
        Shape {
            keys: KEYS,
            ranges: 64,
            len,
            degree,
            layout,
        }
    }

    fn shapes() -> impl Iterator<Item = Shape> {
        Layout::ALL.into_iter().flat_map(|layout| {
            [(16, 1), (16, 4), (16, 16), (256, 1), (256, 4), (256, 16)]
                .into_iter()
                .map(move |(len, degree)| shape(layout, len, degree))
        })
    }

    #[test]
    fn a_batch_is_a_function_of_its_seed_and_shape() {
        for shape in shapes() {
            let ranges = batch(7, &shape);
            assert_eq!(ranges, batch(7, &shape));
            assert_ne!(ranges, batch(8, &shape));
            assert_eq!(ranges.len(), shape.ranges);
            assert!(
                ranges
                    .iter()
                    .all(|&(first, last)| last - first + 1 == shape.len && last < KEYS)
            );
        }
    }

    #[test]
    fn a_dense_batch_is_one_run_and_a_scattered_batch_one_run_per_group() {
        for shape in shapes() {
            let found = runs(&batch(3, &shape));
            let expected = match shape.layout {
                Layout::Dense => 1,
                Layout::Scattered => shape.ranges / cast::to_usize(shape.degree),
            };
            assert_eq!(found.len(), expected, "{shape:?}");
            assert!(
                found
                    .windows(2)
                    .all(|pair| pair[0].last + 1 < pair[1].first)
            );
        }
    }

    #[test]
    fn overlap_follows_the_degree() {
        // Ranges that only touch deliver every key once.
        for layout in Layout::ALL {
            let (rows, distinct) = coverage(&batch(1, &shape(layout, 256, 1)));
            assert_eq!((rows, distinct), (64 * 256, 64 * 256));
        }
        // One run of 64 ranges, 16 keys apart: 63 steps and one full range.
        let (rows, distinct) = coverage(&batch(1, &shape(Layout::Dense, 256, 16)));
        assert_eq!((rows, distinct), (64 * 256, 63 * 16 + 256));
        // Four runs of 16 ranges: 15 steps and one full range each.
        let (rows, distinct) = coverage(&batch(1, &shape(Layout::Scattered, 256, 16)));
        assert_eq!((rows, distinct), (64 * 256, 4 * (15 * 16 + 256)));
    }

    #[test]
    fn runs_join_ranges_that_touch_and_keep_apart_ranges_with_a_gap() {
        let ranges = [(10, 19), (40, 49), (20, 29), (15, 17), (31, 35)];
        assert_eq!(
            runs(&ranges),
            [
                Run {
                    first: 10,
                    last: 29,
                    members: vec![0, 3, 2]
                },
                Run {
                    first: 31,
                    last: 35,
                    members: vec![4]
                },
                Run {
                    first: 40,
                    last: 49,
                    members: vec![1]
                },
            ]
        );
        assert_eq!(runs(&[(0, u64::MAX), (5, 6)]).len(), 1);
    }

    /// The rows each range received, in the order they arrived.
    type Delivered = Vec<Vec<(u64, u64)>>;

    fn answer(
        ranges: &[Range],
        strategy: impl Fn(
            &[Range],
            &mut dyn FnMut(u64, u64, &mut dyn FnMut(u64, u64)) -> Result<(), Infallible>,
            &mut dyn FnMut(usize, u64, u64),
        ) -> Result<(), Infallible>,
    ) -> (Delivered, u64) {
        // Every third key is absent, so a range may start or end in a gap.
        let stored: BTreeMap<u64, u64> = (0..KEYS)
            .filter(|key| key % 3 != 0)
            .map(|key| (key, key * 31 + 7))
            .collect();
        let mut read = 0;
        let mut delivered = vec![Vec::new(); ranges.len()];
        let Ok(()) = strategy(
            ranges,
            &mut |first, last, row| {
                for (&key, &value) in stored.range(first..=last) {
                    read += 1;
                    row(key, value);
                }
                Ok(())
            },
            &mut |i, key, value| delivered[i].push((key, value)),
        );
        (delivered, read)
    }

    #[test]
    fn every_strategy_delivers_the_same_rows_to_the_same_ranges() {
        for shape in shapes() {
            let ranges = batch(11, &shape);
            let (expected, read) = answer(&ranges, |r, scan, emit| each(r, scan, emit));
            for (i, &(first, last)) in ranges.iter().enumerate() {
                let keys: Vec<u64> = (first..=last).filter(|key| key % 3 != 0).collect();
                assert!(expected[i].iter().map(|row| row.0).eq(keys), "{shape:?}");
            }
            let (sorted, sorted_read) = answer(&ranges, |r, scan, emit| ascending(r, scan, emit));
            let (swept, swept_read) = answer(&ranges, |r, scan, emit| coalesced(r, scan, emit));
            assert_eq!(sorted, expected, "{shape:?}");
            assert_eq!(swept, expected, "{shape:?}");
            // Reading once per range against reading once per key.
            let delivered: u64 = expected.iter().map(|rows| cast::to_u64(rows.len())).sum();
            assert_eq!((read, sorted_read), (delivered, delivered));
            assert!(swept_read <= delivered);
            assert_eq!(swept_read == delivered, shape.degree == 1, "{shape:?}");
        }
    }

    #[test]
    fn a_coalesced_scan_serves_nested_and_repeated_ranges() {
        let ranges = [(100, 199), (120, 129), (100, 199), (150, 260), (130, 130)];
        let (expected, _) = answer(&ranges, |r, scan, emit| each(r, scan, emit));
        let (swept, read) = answer(&ranges, |r, scan, emit| coalesced(r, scan, emit));
        assert_eq!(swept, expected);
        assert_eq!(read, (100..=260).filter(|key| key % 3 != 0).count() as u64);
    }
}
