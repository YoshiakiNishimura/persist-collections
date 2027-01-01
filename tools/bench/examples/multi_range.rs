//! Batches of ranges against one pinned B+ tree session: the ranges lie
//! densely or scattered, overlap to a chosen degree, and are answered in
//! seven ways. Three are the strategies of `persist_bench::ranges`, built
//! from single-range scans; they are the reference. Four are the schedules
//! of the library's own `try_visit_ranges`: `Given`, `Ascending`, `Auto`,
//! and `Auto` with a bridge that joins ranges of adjacent integer keys.
//!
//! `multi_range <directory> build <value-bytes>` loads generated rows.
//! `multi_range <directory> measure <value-bytes> plain|sessions` prints one
//! CSV row per batch and strategy: `plain` with a session that caches
//! nothing, `sessions` with every session of [`SESSIONS`] in turn.
//!
//! Every strategy receives the same batch, and over the rounds of a case it
//! takes every position once. After the clock has stopped, what each range
//! received is compared with the generated rows: how many, and a digest of
//! their keys and values that depends on their order. A strategy that
//! delivers a different row, or the same rows in another order within a
//! range, fails the run. The digest of a byte value takes its length and
//! its first and last eight bytes.
//!
//! The data is synthetic: keys `0..keys` and a value computed from the key,
//! a `u64` for eight bytes and a byte string for a larger size. Every case
//! runs twice. Warm, the whole store is in the operating system's page
//! cache. Cold, the files of the store, and no other file, are dropped from
//! the page cache before each trial, and the trial is rejected unless none
//! of their pages is left. Every trial opens a new session, so a session's
//! own cache starts empty and holds what the batch itself brought in.
use persist_bench::{
    cast,
    host::cache::{evict, resident},
    process::files,
    ranges::{self, Layout, Range, Shape},
    schedule::rotated,
};
use persist_collections::{
    CachePolicy, DurableBPlusTree, Postcard, RangeBatch, ReadSession, ScanBuffers,
};
use serde::{Serialize, de::DeserializeOwned};
use std::{
    env,
    fs::File,
    io::{self, Write as _},
    path::Path,
    time::Instant,
};

const RANGES: usize = 256;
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
/// The read window of `try_visit_range`, for the scans that bring their own.
const WINDOW: usize = 16 * 1024;
const PAGES: usize = 1 << 20;
const KIB: usize = 1024;

/// The sessions of a `sessions` run: a name, what the session may cache,
/// and whether the reference strategies scan through `try_visit_range_cached`
/// with one set of buffers for the batch. Only that call consults a cache,
/// and only the branch cache, for the descent to the first leaf of a scan.
/// `try_visit_ranges` does not use it, so the four schedules of the library
/// read the same way in every session.
///
/// `reuse` admits nothing: it differs from `none` by the reused buffers
/// alone, and from the `branches` sessions by the cache alone.
const SESSIONS: [(&str, CachePolicy, bool); 5] = [
    ("none", CachePolicy::Disabled, false),
    (
        "all",
        CachePolicy::All {
            pages: PAGES,
            bytes: 64 * KIB * KIB,
        },
        false,
    ),
    (
        "reuse",
        CachePolicy::Branches {
            pages: PAGES,
            bytes: 0,
        },
        true,
    ),
    (
        "branches-small",
        CachePolicy::Branches {
            pages: PAGES,
            bytes: 64 * KIB,
        },
        true,
    ),
    (
        "branches-large",
        CachePolicy::Branches {
            pages: PAGES,
            bytes: 64 * KIB * KIB,
        },
        true,
    ),
];

const fn limit(policy: CachePolicy) -> usize {
    match policy {
        CachePolicy::Disabled => 0,
        CachePolicy::Branches { bytes, .. } | CachePolicy::All { bytes, .. } => bytes,
    }
}

/// The value of a key: generated from the key, and cheap to recognize.
trait Cell: Clone + Serialize + DeserializeOwned {
    fn of(key: u64, bytes: usize) -> Self;
    /// What the check folds: for the value [`Cell::of`] makes, it equals
    /// [`Cell::mark`].
    fn seen(&self) -> u64;
    /// [`Cell::seen`] of the generated value, without building the value.
    fn mark(key: u64, bytes: usize) -> u64;
}

const fn word(key: u64, index: usize) -> u64 {
    (key.wrapping_mul(31).wrapping_add(7) ^ (index as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15))
        .rotate_left(17)
}

impl Cell for u64 {
    fn of(key: u64, _: usize) -> Self {
        key.wrapping_mul(31).wrapping_add(7)
    }
    fn seen(&self) -> u64 {
        *self
    }
    fn mark(key: u64, _: usize) -> u64 {
        Self::of(key, 0)
    }
}

impl Cell for Vec<u8> {
    fn of(key: u64, bytes: usize) -> Self {
        (0..bytes / 8)
            .flat_map(|index| word(key, index).to_le_bytes())
            .collect()
    }
    fn seen(&self) -> u64 {
        let word = |at: usize| u64::from_le_bytes(self[at..at + 8].try_into().expect("8 bytes"));
        word(0) ^ word(self.len() - 8).rotate_left(1) ^ cast::to_u64(self.len())
    }
    fn mark(key: u64, bytes: usize) -> u64 {
        word(key, 0) ^ word(key, bytes / 8 - 1).rotate_left(1) ^ cast::to_u64(bytes)
    }
}

/// What a range folds its rows into: how many, and a digest of their keys
/// and values that changes when two rows swap places.
type Fold = (u64, u64);

const fn folded((count, digest): Fold, key: u64, seen: u64) -> Fold {
    (
        count + 1,
        digest
            .wrapping_mul(0x9e37_79b9_7f4a_7c15)
            .wrapping_add(key ^ seen.rotate_left(32)),
    )
}

/// The rows and the range lengths of a value size. Larger values get fewer
/// rows and shorter ranges, so that a store stays near a gibibyte at most
/// and a cold trial reads a quarter of it at most.
const fn plan(bytes: usize) -> (u64, [u64; 2]) {
    if bytes == 8 {
        (1 << 22, [16, 1024])
    } else {
        (1 << 18, [16, 256])
    }
}

fn main() -> io::Result<()> {
    let args: Vec<String> = env::args().collect();
    let usage = || {
        io::Error::other(
            "usage: multi_range <directory> build <value-bytes> | measure <value-bytes> plain|sessions",
        )
    };
    let (directory, mode, bytes, sessions) = match args.as_slice() {
        [_, directory, mode, bytes] if mode == "build" => (directory, mode, bytes, 0),
        [_, directory, mode, bytes, which] if mode == "measure" && which == "plain" => {
            (directory, mode, bytes, 1)
        }
        [_, directory, mode, bytes, which] if mode == "measure" && which == "sessions" => {
            (directory, mode, bytes, SESSIONS.len())
        }
        _ => return Err(usage()),
    };
    let bytes: usize = bytes.parse().map_err(|_| usage())?;
    if bytes == 0 || !bytes.is_multiple_of(8) {
        return Err(io::Error::other(
            "the value size is a positive multiple of 8",
        ));
    }
    let build = mode == "build";
    if bytes == 8 {
        run::<u64>(Path::new(directory), build, bytes, sessions)
    } else {
        run::<Vec<u8>>(Path::new(directory), build, bytes, sessions)
    }
}

fn run<V: Cell>(directory: &Path, build: bool, bytes: usize, sessions: usize) -> io::Result<()> {
    let (keys, lens) = plan(bytes);
    let mut db = DurableBPlusTree::<u64, V, Postcard>::open(directory, 1)?;
    if build {
        return db
            .load_sorted(0, (0..keys).map(|key| (key, V::of(key, bytes))))
            .map(|_| ());
    }
    if db.len() != keys {
        return Err(io::Error::other("build the store first, then measure"));
    }
    let mut store_bytes = 0;
    for path in files(directory)? {
        store_bytes += path.metadata()?.len();
    }
    let mut out = io::stdout().lock();
    writeln!(
        out,
        "value_bytes,store_bytes,session,cache_limit,cache,round,layout,len,degree,ranges,rows,distinct,strategy,ns,pages_read,cached_pages,cached_bytes"
    )?;
    for &(name, policy, cached) in &SESSIONS[..sessions] {
        for cold in [false, true] {
            if !cold {
                // One pass over the file, so that no warm batch is the first
                // to read a page.
                let mut rows = 0;
                db.read_session(CachePolicy::Disabled)?.try_visit_range(
                    &0,
                    &(keys - 1),
                    |_, _| {
                        rows += 1;
                        Ok(())
                    },
                )?;
                assert_eq!(rows, keys);
            }
            let cache = if cold { "cold" } else { "warm" };
            let mut trial = 0;
            for round in 0..ROUNDS {
                for layout in Layout::ALL {
                    for len in lens {
                        for degree in DEGREES {
                            let shape = Shape {
                                keys,
                                ranges: RANGES,
                                len,
                                degree,
                                layout,
                            };
                            let batch = ranges::batch(SEED + round, &shape);
                            let (rows, distinct) = ranges::coverage(&batch);
                            let answers: Vec<Fold> = batch
                                .iter()
                                .map(|&(first, last)| {
                                    (first..=last).fold((0, 0), |fold, key| {
                                        folded(fold, key, V::mark(key, bytes))
                                    })
                                })
                                .collect();
                            for strategy in rotated(&STRATEGIES, trial) {
                                if cold && evict(directory)?.after != 0 {
                                    return Err(io::Error::other(
                                        "pages of the store stayed in the page cache",
                                    ));
                                }
                                let mut session = db.read_session(policy)?;
                                let found =
                                    measure(&mut session, directory, cached, &batch, strategy)?;
                                if found.folds != answers {
                                    return Err(io::Error::other(format!(
                                        "{strategy} delivered other rows than the store holds"
                                    )));
                                }
                                let stats = session.stats();
                                writeln!(
                                    out,
                                    "{bytes},{store_bytes},{name},{},{cache},{round},{},{len},{degree},{RANGES},{rows},{distinct},{strategy},{},{},{},{}",
                                    limit(policy),
                                    layout.name(),
                                    found.ns,
                                    found.pages,
                                    stats.pages,
                                    stats.bytes
                                )?;
                            }
                            trial += 1;
                        }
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

/// What one trial found: the time of the batch, the pages of the store that
/// entered the page cache meanwhile, and what every range received.
struct Found {
    ns: u64,
    pages: u64,
    folds: Vec<Fold>,
}

/// One strategy over the batch in a session that has read nothing yet.
/// With `cached`, the reference strategies scan through the session's
/// branch cache and share one set of buffers.
fn measure<V: Cell>(
    session: &mut ReadSession<u64, V, Postcard>,
    directory: &Path,
    cached: bool,
    batch: &[Range],
    strategy: &str,
) -> io::Result<Found> {
    let before = resident_pages(directory)?;
    let mut folds: Vec<Fold> = vec![(0, 0); batch.len()];
    let start = Instant::now();
    if let Some(schedule) = strategy.strip_prefix("api-") {
        let deliver = |slot: usize, key: &u64, value: &V| {
            folds[slot] = folded(folds[slot], *key, value.seen());
            Ok(())
        };
        match schedule {
            "given" => session.try_visit_ranges(batch, RangeBatch::Given, deliver),
            "ascending" => session.try_visit_ranges(batch, RangeBatch::Ascending, deliver),
            "auto" => session.try_visit_ranges(batch, RangeBatch::Auto, deliver),
            "auto-bridge" => session.try_visit_ranges_by(
                batch,
                RangeBatch::Auto,
                |last: &u64, first: &u64| last.checked_add(1) == Some(*first),
                deliver,
            ),
            other => return Err(io::Error::other(format!("no schedule {other:?}"))),
        }?;
    } else {
        let mut buffers = ScanBuffers::<false>::dual(WINDOW, 0)?;
        let scan = |first: u64, last: u64, row: &mut dyn FnMut(u64, V)| {
            let emit = |key, value| {
                row(key, value);
                Ok(())
            };
            if cached {
                session.try_visit_range_cached(&first, &last, &mut buffers, emit)
            } else {
                session.try_visit_range(&first, &last, emit)
            }
        };
        let emit = |i: usize, key: u64, value: V| folds[i] = folded(folds[i], key, value.seen());
        match strategy {
            "each" => ranges::each(batch, scan, emit),
            "ascending" => ranges::ascending(batch, scan, emit),
            "coalesced" => ranges::coalesced(batch, scan, emit),
            other => return Err(io::Error::other(format!("no strategy {other:?}"))),
        }?;
    }
    let ns = cast::to_u64(start.elapsed().as_nanos());
    let pages = resident_pages(directory)?.saturating_sub(before);
    Ok(Found { ns, pages, folds })
}
