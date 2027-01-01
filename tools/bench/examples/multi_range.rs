//! Batches of ranges against one pinned B+ tree session: the ranges lie
//! densely or scattered, overlap to a chosen degree, and are answered by the
//! three strategies of `persist_bench::ranges`.
//!
//! `multi_range <directory> build` loads generated rows; `multi_range
//! <directory> measure` prints one CSV row per batch and strategy. Every
//! strategy receives the same batch, in a rotated position, and its result
//! is checked against the generated rows after the clock has stopped.
//!
//! The data is synthetic: keys `0..KEYS` and a value computed from the key.
//! The operating system's page cache is warm, and the session keeps no pages
//! of its own, so the times compare the reading strategies and not a cache.
use persist_bench::{
    cast,
    ranges::{self, Layout, Range, Shape},
    schedule::rotated,
};
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
use std::{
    env,
    io::{self, Write as _},
    time::Instant,
};

const KEYS: u64 = 1 << 22;
const RANGES: usize = 256;
const LENS: [u64; 2] = [16, 1024];
const DEGREES: [u64; 3] = [1, 4, 16];
const ROUNDS: u64 = 9;
const SEED: u64 = 0x6d75_6c74_6972;
const STRATEGIES: [&str; 3] = ["each", "ascending", "coalesced"];

const fn value(key: u64) -> u64 {
    key.wrapping_mul(31).wrapping_add(7)
}

/// What a range folds its rows into: how many, and the sum of their values.
type Fold = (u64, u64);

fn expected((first, last): Range) -> Fold {
    (first..=last).fold((0, 0), |(count, sum), key| {
        (count + 1, sum.wrapping_add(value(key)))
    })
}

fn main() -> io::Result<()> {
    let args: Vec<String> = env::args().collect();
    let [_, directory, mode] = args.as_slice() else {
        return Err(io::Error::other(
            "usage: multi_range <directory> build|measure",
        ));
    };
    let mut db = DurableBPlusTree::<u64, u64, Postcard>::open(directory, 1)?;
    if mode == "build" {
        return db
            .load_sorted(0, (0..KEYS).map(|key| (key, value(key))))
            .map(|_| ());
    }
    if mode != "measure" || db.len() != KEYS {
        return Err(io::Error::other("build the store first, then measure"));
    }
    // One pass over the file, so that no batch is the first to read a page.
    let mut rows = 0;
    db.read_session(CachePolicy::Disabled)?
        .try_visit_range(&0, &(KEYS - 1), |_, _| {
            rows += 1;
            Ok(())
        })?;
    assert_eq!(rows, KEYS);

    let mut out = io::stdout().lock();
    writeln!(
        out,
        "round,layout,len,degree,ranges,rows,distinct,strategy,ns"
    )?;
    let mut trial = 0;
    for round in 0..ROUNDS {
        for layout in Layout::ALL {
            for len in LENS {
                for degree in DEGREES {
                    let shape = Shape {
                        keys: KEYS,
                        ranges: RANGES,
                        len,
                        degree,
                        layout,
                    };
                    let batch = ranges::batch(SEED + round, &shape);
                    let (rows, distinct) = ranges::coverage(&batch);
                    let answers: Vec<Fold> = batch.iter().copied().map(expected).collect();
                    for strategy in rotated(&STRATEGIES, trial) {
                        let ns = measure(&db, &batch, strategy, &answers)?;
                        writeln!(
                            out,
                            "{round},{},{len},{degree},{RANGES},{rows},{distinct},{strategy},{ns}",
                            layout.name()
                        )?;
                    }
                    trial += 1;
                }
            }
        }
    }
    Ok(())
}

/// Nanoseconds one strategy takes for the batch in a fresh session.
fn measure(
    db: &DurableBPlusTree<u64, u64, Postcard>,
    batch: &[Range],
    strategy: &str,
    answers: &[Fold],
) -> io::Result<u64> {
    let mut session = db.read_session(CachePolicy::Disabled)?;
    let mut folds: Vec<Fold> = vec![(0, 0); batch.len()];
    let scan = |first: u64, last: u64, row: &mut dyn FnMut(u64, u64)| {
        session.try_visit_range(&first, &last, |key, value| {
            row(key, value);
            Ok(())
        })
    };
    let emit = |i: usize, _key: u64, value: u64| {
        let fold = &mut folds[i];
        *fold = (fold.0 + 1, fold.1.wrapping_add(value));
    };
    let start = Instant::now();
    match strategy {
        "each" => ranges::each(batch, scan, emit),
        "ascending" => ranges::ascending(batch, scan, emit),
        "coalesced" => ranges::coalesced(batch, scan, emit),
        other => return Err(io::Error::other(format!("no strategy {other:?}"))),
    }?;
    let ns = cast::to_u64(start.elapsed().as_nanos());
    if folds != answers {
        return Err(io::Error::other(format!(
            "{strategy} delivered other rows than the store holds"
        )));
    }
    Ok(ns)
}
