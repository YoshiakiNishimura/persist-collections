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
//! Every case runs twice. Warm, the whole store is in the operating system's
//! page cache. Cold, the files of the store, and no other file, are dropped
//! from the page cache before each trial, and the trial is rejected unless
//! none of their pages is left. The session keeps no pages of its own in
//! either state, so the times compare reading strategies and not a cache.
use persist_bench::{
    cast,
    host::cache::{evict, resident},
    process::files,
    ranges::{self, Layout, Range, Shape},
    schedule::rotated,
};
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
use std::{
    env,
    fs::File,
    io::{self, Write as _},
    path::Path,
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
    let directory = Path::new(directory);
    let mut out = io::stdout().lock();
    writeln!(
        out,
        "cache,round,layout,len,degree,ranges,rows,distinct,strategy,ns,pages_read"
    )?;
    for cold in [false, true] {
        if !cold {
            // One pass over the file, so that no warm batch is the first to
            // read a page.
            let mut rows = 0;
            db.read_session(CachePolicy::Disabled)?
                .try_visit_range(&0, &(KEYS - 1), |_, _| {
                    rows += 1;
                    Ok(())
                })?;
            assert_eq!(rows, KEYS);
        }
        let cache = if cold { "cold" } else { "warm" };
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
                            let (ns, pages) =
                                measure(&db, directory, cold, &batch, strategy, &answers)?;
                            writeln!(
                                out,
                                "{cache},{round},{},{len},{degree},{RANGES},{rows},{distinct},{strategy},{ns},{pages}",
                                layout.name()
                            )?;
                        }
                        trial += 1;
                    }
                }
            }
        }
    }
    Ok(())
}

/// Pages of the store's files now in the page cache.
fn resident_pages(directory: &Path) -> io::Result<u64> {
    files(directory)?.iter().try_fold(0, |total, path| {
        let file = File::open(path)?;
        Ok(total
            + if file.metadata()?.len() == 0 {
                0
            } else {
                resident(&file)?
            })
    })
}

/// Nanoseconds one strategy takes for the batch in a fresh session, and the
/// pages of the store that entered the page cache meanwhile. A cold trial
/// starts with none of the store's pages cached except those that opening
/// the session reads.
fn measure(
    db: &DurableBPlusTree<u64, u64, Postcard>,
    directory: &Path,
    cold: bool,
    batch: &[Range],
    strategy: &str,
    answers: &[Fold],
) -> io::Result<(u64, u64)> {
    if cold && evict(directory)?.after != 0 {
        return Err(io::Error::other(
            "pages of the store stayed in the page cache",
        ));
    }
    let mut session = db.read_session(CachePolicy::Disabled)?;
    let before = resident_pages(directory)?;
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
    let pages = resident_pages(directory)?.saturating_sub(before);
    if folds != answers {
        return Err(io::Error::other(format!(
            "{strategy} delivered other rows than the store holds"
        )));
    }
    Ok((ns, pages))
}
