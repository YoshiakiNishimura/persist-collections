//! Batches of ranges against one pinned B+ tree session: the ranges lie
//! densely or scattered, overlap to a chosen degree, and are answered in
//! seven ways. Three are the strategies of `persist_bench::ranges`, built
//! from single-range scans; they are the reference. Four are the schedules
//! of the library's own `try_visit_ranges`: `Given`, `Ascending`, `Auto`,
//! and `Auto` with a bridge that joins ranges of adjacent integer keys.
//!
//! `multi_range <directory> build` loads generated rows; `multi_range
//! <directory> measure` prints one CSV row per batch and strategy. Every
//! strategy receives the same batch, and over the rounds of a case it takes
//! every position once. After the clock has stopped, what each range
//! received is compared with the generated rows: how many, and a digest that
//! depends on their order. A strategy that delivers a different row, or the
//! same rows in another order within a range, fails the run.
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
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard, RangeBatch};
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
/// As many rounds as strategies: the position of a strategy moves by one
/// from trial to trial, so every strategy takes every position in a case.
const ROUNDS: u64 = 7;
const SEED: u64 = 0x6d75_6c74_6972;
const STRATEGIES: [&str; 7] = [
    "each",
    "ascending",
    "coalesced",
    "api-given",
    "api-ascending",
    "api-auto",
    "api-auto-bridge",
];

const fn value(key: u64) -> u64 {
    key.wrapping_mul(31).wrapping_add(7)
}

/// What a range folds its rows into: how many, and a digest of their keys
/// and values that changes when two rows swap places.
type Fold = (u64, u64);

const fn folded((count, digest): Fold, key: u64, value: u64) -> Fold {
    (
        count + 1,
        digest
            .wrapping_mul(0x9e37_79b9_7f4a_7c15)
            .wrapping_add(key ^ value.rotate_left(32)),
    )
}

fn expected((first, last): Range) -> Fold {
    (first..=last).fold((0, 0), |fold, key| folded(fold, key, value(key)))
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
    let emit = |i: usize, key: u64, value: u64| folds[i] = folded(folds[i], key, value);
    let start = Instant::now();
    match strategy {
        "each" => ranges::each(batch, scan, emit),
        "ascending" => ranges::ascending(batch, scan, emit),
        "coalesced" => ranges::coalesced(batch, scan, emit),
        _ => {
            // The closures above borrow the session and the folds; the
            // library's schedules take both directly.
            drop((scan, emit));
            let deliver = |slot: usize, key: &u64, value: &u64| {
                folds[slot] = folded(folds[slot], *key, *value);
                Ok(())
            };
            match strategy {
                "api-given" => session.try_visit_ranges(batch, RangeBatch::Given, deliver),
                "api-ascending" => session.try_visit_ranges(batch, RangeBatch::Ascending, deliver),
                "api-auto" => session.try_visit_ranges(batch, RangeBatch::Auto, deliver),
                "api-auto-bridge" => session.try_visit_ranges_by(
                    batch,
                    RangeBatch::Auto,
                    |last: &u64, first: &u64| last.checked_add(1) == Some(*first),
                    deliver,
                ),
                other => return Err(io::Error::other(format!("no strategy {other:?}"))),
            }
        }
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
