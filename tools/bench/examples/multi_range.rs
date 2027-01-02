//! Batches of ranges against one pinned B+ tree session: the ranges lie
//! densely or scattered, overlap to a chosen degree, and are answered in
//! eleven ways. Three are the strategies of `persist_bench::ranges`, built
//! from single-range scans; they are the reference. Four are the schedules
//! of the library's `try_visit_ranges`: `Given`, `Ascending`, `Auto`, and
//! `Auto` with a bridge that joins ranges of adjacent integer keys. Four
//! more are the same schedules through `try_visit_ranges_cached`, which
//! reuses the caller's buffers and, in a `Branches` session, the branches
//! the session has cached.
//!
//! `multi_range <directory> build <value-bytes>` loads generated rows.
//! `multi_range <directory> measure <value-bytes> <mode>` prints one CSV row
//! per batch and strategy:
//!
//! - `plain`: a new session for every trial, which caches nothing.
//! - `sessions`: a new session for every trial, of every kind in
//!   [`SESSIONS`], interleaved with the strategies in one rotation.
//! - `kept`: one session per arm, kept over the batches of a case, as a
//!   long-lived reader would hold it. See [`kept`].
//! - `steady`: kept sessions over many more batches of scattered ranges,
//!   until their caches have stopped growing.
//! - `memo`: kept sessions that read every range through
//!   `try_visit_range_memoized` with leaf memos of several limits, over
//!   batches that recur. See [`memo`].
//!
//! Every strategy receives the same batch. After the clock has stopped, what
//! each range received is compared with the generated rows: how many, and a
//! digest of their keys and values that depends on their order. A strategy
//! that delivers a different row, or the same rows in another order within a
//! range, fails the run. The digest of a byte value takes its length and
//! its first and last eight bytes.
//!
//! The data is synthetic: keys `0..keys` and a value computed from the key,
//! a `u64` for eight bytes and a byte string for a larger size. Every case
//! runs twice. Warm, the whole store is in the operating system's page
//! cache. Cold, the files of the store, and no other file, are dropped from
//! the page cache before each trial, and the trial starts only when none of
//! their pages is left. A session's own cache is not the page cache: a
//! kept session goes into a cold trial with the branches it holds.
use persist_bench::{
    cast,
    host::cache::{evict, resident},
    process::files,
    ranges::{self, Layout, Range, Shape},
    schedule::rotated,
};
use persist_collections::{
    CachePolicy, DurableBPlusTree, Postcard, RangeBatch, ReadSession, ScanBuffers, ScanMemo,
};
use serde::{Serialize, de::DeserializeOwned};
use std::{
    env,
    fs::File,
    io::{self, Write as _},
    path::Path,
    thread,
    time::{Duration, Instant},
};

const RANGES: usize = 256;
const DEGREES: [u64; 3] = [1, 4, 16];
/// Rounds of a case with one session: as many as strategies. The first arm
/// moves by one from trial to trial, so every strategy takes every position
/// in a case.
const ROUNDS: u64 = 11;
/// Rounds of a case with five sessions. There are 55 arms, and the 84
/// trials of a cache state take the first position through all of them.
const SESSION_ROUNDS: u64 = 7;
const SEED: u64 = 0x6d75_6c74_6972;
const STRATEGIES: [&str; 11] = [
    "each",
    "ascending",
    "coalesced",
    "api-given",
    "api-ascending",
    "api-auto",
    "api-auto-bridge",
    "cached-given",
    "cached-ascending",
    "cached-auto",
    "cached-auto-bridge",
];
/// The read window of `try_visit_range`, for the scans that bring their own.
const WINDOW: usize = 16 * 1024;
const HEADER: &str = "value_bytes,store_bytes,session,cache_limit,cache,round,layout,len,degree,ranges,rows,distinct,strategy,ns,pages_read,cached_pages,cached_bytes,scans,admitted,levels,hits,misses,pool";
const PAGES: usize = 1 << 20;
const KIB: usize = 1024;

/// The sessions of a `sessions` run: a name, what the session may cache,
/// and whether the reference strategies scan through `try_visit_range_cached`
/// with one set of buffers for the batch. Only that call and
/// `try_visit_ranges_cached`, which is built on it, consult a cache, and
/// only the branch cache, for the descent to the first leaf of a scan.
/// `try_visit_ranges` does not use it, so its four schedules read the same
/// way in every session.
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
            "usage: multi_range <directory> build <value-bytes> | measure <value-bytes> plain|sessions|kept|steady|memo",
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
        [_, directory, mode, bytes, which] if mode == "measure" && which == "kept" => {
            (directory, mode, bytes, usize::MAX)
        }
        [_, directory, mode, bytes, which] if mode == "measure" && which == "steady" => {
            (directory, mode, bytes, usize::MAX - 1)
        }
        [_, directory, mode, bytes, which] if mode == "measure" && which == "memo" => {
            (directory, mode, bytes, usize::MAX - 2)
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
    writeln!(out, "{HEADER}")?;
    let store = Store {
        db: &db,
        directory,
        bytes,
        size: store_bytes,
        levels: levels(&db)?,
    };
    if sessions == usize::MAX - 2 {
        return memo(&store, keys, lens, &mut out);
    }
    if sessions >= usize::MAX - 1 {
        let plan = if sessions == usize::MAX {
            Plan::kept(bytes)
        } else {
            Plan::STEADY
        };
        return kept(&store, keys, lens, &plan, &mut out);
    }
    // Every session with every strategy is one arm. The arms of a case run
    // one after the other on the same batch, and the first arm moves by one
    // from trial to trial, so no session has a time of its own.
    let arms: Vec<(usize, &str)> = (0..sessions)
        .flat_map(|session| STRATEGIES.map(|strategy| (session, strategy)))
        .collect();
    let rounds = if sessions == 1 {
        ROUNDS
    } else {
        SESSION_ROUNDS
    };
    for cold in [false, true] {
        store.warm(cold, keys)?;
        let mut trial = 0;
        for round in 0..rounds {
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
                        let case = Case::new(&store, SEED + round, shape);
                        for (session, strategy) in rotated(&arms, trial) {
                            let (name, policy, cached) = SESSIONS[session];
                            let mut arm = Arm {
                                name,
                                policy,
                                cached,
                                session: db.read_session(policy)?,
                                buffers: ScanBuffers::dual(WINDOW, 0)?,
                                memo: None,
                                leaf_limit: 0,
                            };
                            store.trial(&mut out, cold, round, &case, &mut arm, strategy)?;
                        }
                        trial += 1;
                    }
                }
            }
        }
    }
    Ok(())
}

/// What the kept sessions of a run go through.
struct Plan {
    /// Batches of a case.
    batches: u64,
    layouts: &'static [Layout],
    degrees: &'static [u64],
    ranges: &'static [usize],
    /// Whether the cold trials are for the shorter ranges only.
    cold_short_only: bool,
}

impl Plan {
    /// `kept`: every layout, touching and overlapping ranges, 50 batches.
    /// With values of 4 KiB and above the largest batch is left out, which
    /// alone would read a quarter of a gibibyte in every cold trial.
    const fn kept(bytes: usize) -> Self {
        Self {
            batches: 50,
            layouts: &Layout::ALL,
            degrees: &[1, 16],
            ranges: if bytes >= 4 * KIB {
                &[16, 64]
            } else {
                &[16, 64, 256]
            },
            cold_short_only: false,
        }
    }

    /// `steady`: scattered ranges that share nothing, where a cache fills
    /// slowest, for 400 batches, so that the later ones show a cache that
    /// has stopped growing. Cold, a long range reads for most of a second;
    /// the cold trials keep to the short ranges.
    const STEADY: Self = Self {
        batches: 400,
        layouts: &[Layout::Scattered],
        degrees: &[1],
        ranges: &[16, 256],
        cold_short_only: true,
    };
}
/// The byte limits of the kept `Branches` sessions.
const LIMITS: [(&str, usize); 5] = [
    ("kept-4k", 4 * KIB),
    ("kept-16k", 16 * KIB),
    ("kept-64k", 64 * KIB),
    ("kept-1m", KIB * KIB),
    ("kept-16m", 16 * KIB * KIB),
];
/// The schedules of a kept session: one scan per range, and as few scans as
/// the batch allows.
const KEPT: [&str; 2] = ["given", "auto-bridge"];

/// The limits of the leaf memos in `memo` mode.
const MEMOS: [(&str, usize); 3] = [
    ("memo-1m", KIB * KIB),
    ("memo-16m", 16 * KIB * KIB),
    ("memo-256m", 256 * KIB * KIB),
];
/// How many batches recur in a case of `memo` mode: the same batch every
/// time, one of eight in turn, or a new one every time (0).
const POOLS: [u64; 3] = [1, 8, 0];
const MEMO_RANGES: usize = 64;
const MEMO_BATCHES: u64 = 48;

/// Leaf memos. A memo saves the decoding of a leaf it has seen with the
/// same bytes, so it can only pay when ranges come again: a case runs its
/// batches out of a pool of one, of eight, or without a pool. The arms are
/// kept over the batches of a case and answer each batch one after the
/// other, rotated: a session without a cache and a session with a branch
/// cache, both through the library's `Given` schedule, which lends the rows
/// as the memo does; and one session per memo limit.
fn memo<V: Cell>(
    store: &Store<'_, V>,
    keys: u64,
    lens: [u64; 2],
    out: &mut impl io::Write,
) -> io::Result<()> {
    let branches = CachePolicy::Branches {
        pages: PAGES,
        bytes: 16 * KIB * KIB,
    };
    for cold in [false, true] {
        store.warm(cold, keys)?;
        for layout in Layout::ALL {
            for len in lens {
                // Cold, a long range reads for most of a second.
                if cold && len != lens[0] {
                    continue;
                }
                for pool in POOLS {
                    let shape = Shape {
                        keys,
                        ranges: MEMO_RANGES,
                        len,
                        degree: 1,
                        layout,
                    };
                    let arm = |name, policy, leaf_limit: Option<usize>| -> io::Result<_> {
                        Ok(Arm {
                            name,
                            policy,
                            cached: policy != CachePolicy::Disabled,
                            session: store.db.read_session(policy)?,
                            buffers: ScanBuffers::dual(WINDOW, 0)?,
                            memo: leaf_limit.map(ScanMemo::new),
                            leaf_limit: leaf_limit.unwrap_or(0),
                        })
                    };
                    let mut arms = vec![
                        (arm("memo-none", CachePolicy::Disabled, None)?, "api-given"),
                        (arm("memo-branches", branches, None)?, "cached-given"),
                    ];
                    for (name, limit) in MEMOS {
                        arms.push((arm(name, CachePolicy::Disabled, Some(limit))?, "memo-each"));
                    }
                    let order: Vec<usize> = (0..arms.len()).collect();
                    for batch in 0..MEMO_BATCHES {
                        let seed = if pool == 0 { batch } else { batch % pool };
                        let mut case = Case::new(store, SEED + seed, shape);
                        case.pool = pool;
                        for at in rotated(&order, cast::to_usize(batch)) {
                            let (arm, strategy) = &mut arms[at];
                            store.trial(out, cold, batch, &case, arm, strategy)?;
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// Long-lived sessions. A case is a layout, a range length, a degree and a
/// number of ranges; it runs the batches of the [`Plan`], each with new
/// ranges. An
/// arm is a session and a schedule, and it keeps its session and its buffers
/// for all batches of the case: `kept-none` caches nothing and reads through
/// `try_visit_ranges`, the others hold a branch cache of a byte limit and
/// read through `try_visit_ranges_cached`. All arms answer the same batch,
/// one after the other, and the first arm moves by one from batch to batch.
///
/// The round of a row is the number of the batch, so the first rows of an
/// arm show its cache filling.
fn kept<V: Cell>(
    store: &Store<'_, V>,
    keys: u64,
    lens: [u64; 2],
    plan: &Plan,
    out: &mut impl io::Write,
) -> io::Result<()> {
    let sessions: Vec<(&str, CachePolicy)> = [("kept-none", CachePolicy::Disabled)]
        .into_iter()
        .chain(LIMITS.map(|(name, bytes)| {
            (
                name,
                CachePolicy::Branches {
                    pages: PAGES,
                    bytes,
                },
            )
        }))
        .collect();
    for cold in [false, true] {
        store.warm(cold, keys)?;
        for &layout in plan.layouts {
            for len in lens {
                if cold && plan.cold_short_only && len != lens[0] {
                    continue;
                }
                for &degree in plan.degrees {
                    for &ranges in plan.ranges {
                        let shape = Shape {
                            keys,
                            ranges,
                            len,
                            degree,
                            layout,
                        };
                        let mut arms = Vec::new();
                        for &(name, policy) in &sessions {
                            for schedule in KEPT {
                                let cached = policy != CachePolicy::Disabled;
                                let strategy = if cached {
                                    format!("cached-{schedule}")
                                } else {
                                    format!("api-{schedule}")
                                };
                                arms.push((
                                    Arm {
                                        name,
                                        policy,
                                        cached,
                                        session: store.db.read_session(policy)?,
                                        buffers: ScanBuffers::dual(WINDOW, 0)?,
                                        memo: None,
                                        leaf_limit: 0,
                                    },
                                    strategy,
                                ));
                            }
                        }
                        let order: Vec<usize> = (0..arms.len()).collect();
                        for batch in 0..plan.batches {
                            let case = Case::new(store, SEED + batch, shape);
                            for at in rotated(&order, cast::to_usize(batch)) {
                                let (arm, strategy) = &mut arms[at];
                                store.trial(out, cold, batch, &case, arm, strategy)?;
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// The store under measurement and what every row says about it.
struct Store<'a, V> {
    db: &'a DurableBPlusTree<u64, V, Postcard>,
    directory: &'a Path,
    bytes: usize,
    /// Bytes of the store's files.
    size: u64,
    /// Branch pages that the descent of one scan admits to an empty cache.
    levels: u64,
}

/// One batch with what every range must receive.
struct Case {
    shape: Shape,
    batch: Vec<Range>,
    rows: u64,
    distinct: u64,
    answers: Vec<Fold>,
    /// The batches this one recurs among, in `memo` mode; 0 where every
    /// batch is new.
    pool: u64,
}

impl Case {
    fn new<V: Cell>(store: &Store<'_, V>, seed: u64, shape: Shape) -> Self {
        let batch = ranges::batch(seed, &shape);
        let (rows, distinct) = ranges::coverage(&batch);
        let answers = batch
            .iter()
            .map(|&(first, last)| {
                (first..=last).fold((0, 0), |fold, key| {
                    folded(fold, key, V::mark(key, store.bytes))
                })
            })
            .collect();
        Self {
            shape,
            batch,
            rows,
            distinct,
            answers,
            pool: 0,
        }
    }

    /// Scans the strategy makes for this batch: one per range, or one per
    /// run of ranges that it joins.
    fn scans(&self, strategy: &str) -> usize {
        let joins_touching = strategy == "coalesced" || strategy.ends_with("auto-bridge");
        let joins_overlap = strategy.ends_with("auto") && self.shape.degree > 1;
        if joins_touching || joins_overlap {
            ranges::runs(&self.batch).len()
        } else {
            self.batch.len()
        }
    }
}

/// A session with the buffers its cached scans use.
struct Arm<'a, V> {
    name: &'a str,
    policy: CachePolicy,
    /// Whether the reference strategies scan through the session's cache.
    cached: bool,
    session: ReadSession<u64, V, Postcard>,
    buffers: ScanBuffers<false>,
    /// The decoded leaves the `memo-each` strategy reuses.
    memo: Option<ScanMemo<u64, V, Postcard>>,
    /// The limit `memo` was made with.
    leaf_limit: usize,
}

impl<V: Cell> Store<'_, V> {
    /// Before the warm trials: one pass over the file, so that no warm batch
    /// is the first to read a page.
    fn warm(&self, cold: bool, keys: u64) -> io::Result<()> {
        if cold {
            return Ok(());
        }
        let mut rows = 0;
        self.db
            .read_session(CachePolicy::Disabled)?
            .try_visit_range(&0, &(keys - 1), |_, _| {
                rows += 1;
                Ok(())
            })?;
        assert_eq!(rows, keys);
        Ok(())
    }

    /// One strategy over one batch in one session: evict when cold, measure,
    /// check the rows and print the CSV row.
    fn trial(
        &self,
        out: &mut impl io::Write,
        cold: bool,
        round: u64,
        case: &Case,
        arm: &mut Arm<'_, V>,
        strategy: &str,
    ) -> io::Result<()> {
        if cold {
            drop_store(self.directory)?;
        }
        let before = arm.session.stats();
        let probed = arm.session.scan_cache_stats();
        let reused = arm.memo.as_ref().map_or(0, ScanMemo::hits);
        let found = measure(arm, self.directory, &case.batch, strategy)?;
        if found.folds != case.answers {
            return Err(io::Error::other(format!(
                "{strategy} delivered other rows than the store holds"
            )));
        }
        let stats = arm.session.stats();
        // The branch probes of this trial's descents, as the session counts
        // them; `admitted` below is what the hit rate was derived from
        // before the session counted.
        let probes = arm.session.scan_cache_stats();
        // A page enters the cache by an admission and leaves it by an
        // eviction, so the two counters give the admissions of this trial.
        let admitted = (cast::to_u64(stats.pages) + stats.evictions)
            .saturating_sub(cast::to_u64(before.pages) + before.evictions);
        let Shape {
            ranges,
            len,
            degree,
            layout,
            ..
        } = case.shape;
        // For a memo arm the limit and the bytes held are the memo's.
        let held = arm
            .memo
            .as_ref()
            .map(|memo| (arm.leaf_limit, memo.encoded_bytes()));
        writeln!(
            out,
            "{},{},{},{},{},{round},{},{len},{degree},{ranges},{},{},{strategy},{},{},{},{},{},{admitted},{},{},{},{}",
            self.bytes,
            self.size,
            arm.name,
            held.map_or(limit(arm.policy), |(limit, _)| limit),
            if cold { "cold" } else { "warm" },
            layout.name(),
            case.rows,
            case.distinct,
            found.ns,
            found.pages,
            stats.pages,
            held.map_or(stats.bytes, |(_, bytes)| bytes),
            case.scans(strategy),
            self.levels,
            // A memo counts the leaves it did not decode again, and no
            // misses; a session counts the branch probes of its descents.
            arm.memo
                .as_ref()
                .map_or(probes.hits - probed.hits, |memo| memo.hits() - reused),
            probes.misses - probed.misses,
            case.pool
        )
    }
}

/// Drop the files of the store from the page cache, and no other file.
/// Read-ahead that the previous trial left in flight can bring pages in
/// after the request, so it is repeated until none is left.
fn drop_store(directory: &Path) -> io::Result<()> {
    for _ in 0..1000 {
        if evict(directory)?.after == 0 {
            return Ok(());
        }
        thread::sleep(Duration::from_millis(1));
    }
    Err(io::Error::other(
        "pages of the store stayed in the page cache",
    ))
}

/// Branch pages that one descent admits to an empty branch cache with room
/// for all of them: the most a scan can miss.
fn levels<V: Cell>(db: &DurableBPlusTree<u64, V, Postcard>) -> io::Result<u64> {
    let mut session = db.read_session(CachePolicy::Branches {
        pages: PAGES,
        bytes: KIB * KIB,
    })?;
    let before = session.stats().pages;
    let mut buffers = ScanBuffers::<false>::dual(WINDOW, 0)?;
    session.try_visit_range_cached(&0, &0, &mut buffers, |_, _| Ok(()))?;
    Ok(cast::to_u64(session.stats().pages - before))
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

/// One strategy over the batch in the arm's session.
fn measure<V: Cell>(
    arm: &mut Arm<'_, V>,
    directory: &Path,
    batch: &[Range],
    strategy: &str,
) -> io::Result<Found> {
    let Arm {
        session,
        buffers,
        cached,
        memo,
        ..
    } = arm;
    let before = resident_pages(directory)?;
    let mut folds: Vec<Fold> = vec![(0, 0); batch.len()];
    let deliver = |folds: &mut Vec<Fold>, slot: usize, key: u64, seen: u64| {
        folds[slot] = folded(folds[slot], key, seen);
    };
    let start = Instant::now();
    if let Some(schedule) = strategy.strip_prefix("api-") {
        let emit = |slot: usize, key: &u64, value: &V| {
            deliver(&mut folds, slot, *key, value.seen());
            Ok(())
        };
        match schedule {
            "given" => session.try_visit_ranges(batch, RangeBatch::Given, emit),
            "ascending" => session.try_visit_ranges(batch, RangeBatch::Ascending, emit),
            "auto" => session.try_visit_ranges(batch, RangeBatch::Auto, emit),
            "auto-bridge" => session.try_visit_ranges_by(
                batch,
                RangeBatch::Auto,
                |last: &u64, first: &u64| last.checked_add(1) == Some(*first),
                emit,
            ),
            other => return Err(io::Error::other(format!("no schedule {other:?}"))),
        }?;
    } else if let Some(schedule) = strategy.strip_prefix("cached-") {
        let emit = |slot: usize, key: &u64, value: &V| {
            deliver(&mut folds, slot, *key, value.seen());
            Ok(())
        };
        match schedule {
            "given" => session.try_visit_ranges_cached(batch, RangeBatch::Given, buffers, emit),
            "ascending" => {
                session.try_visit_ranges_cached(batch, RangeBatch::Ascending, buffers, emit)
            }
            "auto" => session.try_visit_ranges_cached(batch, RangeBatch::Auto, buffers, emit),
            "auto-bridge" => session.try_visit_ranges_cached_by(
                batch,
                RangeBatch::Auto,
                buffers,
                |last: &u64, first: &u64| last.checked_add(1) == Some(*first),
                emit,
            ),
            other => return Err(io::Error::other(format!("no schedule {other:?}"))),
        }?;
    } else if strategy == "memo-each" {
        let memo = memo
            .as_mut()
            .ok_or_else(|| io::Error::other("memo-each without a memo"))?;
        for (slot, (first, last)) in batch.iter().enumerate() {
            session.try_visit_range_memoized(first, last, memo, |key, value| {
                deliver(&mut folds, slot, *key, value.seen());
                Ok(())
            })?;
        }
    } else {
        let scan = |first: u64, last: u64, row: &mut dyn FnMut(u64, V)| {
            let emit = |key, value| {
                row(key, value);
                Ok(())
            };
            if *cached {
                session.try_visit_range_cached(&first, &last, buffers, emit)
            } else {
                session.try_visit_range(&first, &last, emit)
            }
        };
        let emit = |i: usize, key: u64, value: V| deliver(&mut folds, i, key, value.seen());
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
