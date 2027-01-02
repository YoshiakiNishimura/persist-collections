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
//! - `pool`: the same batches as `memo`, read through
//!   `try_visit_range_borrowed` in sessions whose pool holds leaves, and
//!   through `AdaptiveRanges`, which picks a path for every range. See
//!   [`pool`].
//! - `shift`: kept sessions and adaptive dispatchers over batches whose
//!   ranges change on the way: a hot batch, then new ranges, then the hot
//!   batch again; and batches that mix a hot set with new ranges. See
//!   [`shift`].
//!
//! - `adapt`: no cache, a fixed branch cache, a fixed pool of leaves and
//!   adaptive dispatchers as the library had them and with the pool kept
//!   across paths, over batches that mix a hot set with new ranges, by the
//!   share of hot ranges, the size of the hot set and the budget of
//!   decoded bytes. See [`adapt`].
//! - `costs`: the four combinations of keeping the pool and of the window
//!   evaluation, given probe and fill costs measured at the start of the
//!   run, warm and cold. See [`costed`].
//! - `gauge`: the dispatcher measuring its own probe and fill costs,
//!   beside one told them and one told nothing. See [`gauged`].
//! - `slide`: ranges that share only a part with the one before, where
//!   probing every page can cost more than the shared part saves. See
//!   [`sliding`].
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
    CachePolicy, DurableBPlusTree, PageEviction, Postcard, RangeBatch, ReadSession, ScanBuffers,
    ScanMemo,
    cache_capacity::{
        AdaptiveRanges, Evaluation, MeasuredCost, MemoryBudget, Plan as CachePlan, RangeCosts,
        RangeStrategy, Retention, Sizing,
    },
};
use serde::{Serialize, de::DeserializeOwned};
use std::{
    env,
    fs::File,
    io::{self, Write as _},
    num::{NonZeroU32, NonZeroU64, NonZeroUsize},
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
const HEADER: &str = "value_bytes,store_bytes,session,cache_limit,cache,round,layout,len,degree,ranges,rows,distinct,strategy,ns,pages_read,cached_pages,cached_bytes,scans,admitted,levels,hits,misses,pool,by_branches,by_leaves,scenario,switches,resident,budget";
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
    /// The heap a decoded value holds beside its own size, as a session's
    /// budget of decoded bytes is to count it.
    fn heap(&self) -> Option<usize>;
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
    fn heap(&self) -> Option<usize> {
        Some(0)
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
    fn heap(&self) -> Option<usize> {
        Some(self.capacity())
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
            "usage: multi_range <directory> build <value-bytes> | measure <value-bytes> plain|sessions|kept|steady|memo|pool|shift|adapt|costs|gauge|slide",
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
        [_, directory, mode, bytes, which] if mode == "measure" && which == "pool" => {
            (directory, mode, bytes, usize::MAX - 3)
        }
        [_, directory, mode, bytes, which] if mode == "measure" && which == "shift" => {
            (directory, mode, bytes, usize::MAX - 4)
        }
        [_, directory, mode, bytes, which] if mode == "measure" && which == "adapt" => {
            (directory, mode, bytes, usize::MAX - 5)
        }
        [_, directory, mode, bytes, which] if mode == "measure" && which == "costs" => {
            (directory, mode, bytes, usize::MAX - 6)
        }
        [_, directory, mode, bytes, which] if mode == "measure" && which == "gauge" => {
            (directory, mode, bytes, usize::MAX - 7)
        }
        [_, directory, mode, bytes, which] if mode == "measure" && which == "slide" => {
            (directory, mode, bytes, usize::MAX - 8)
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
        return recurring(&store, keys, lens, &mut out, memo);
    }
    if sessions == usize::MAX - 3 {
        return recurring(&store, keys, lens, &mut out, pool);
    }
    if sessions == usize::MAX - 4 {
        return shift(&store, keys, lens, &mut out);
    }
    if sessions == usize::MAX - 8 {
        return sliding(&store, keys, &mut out);
    }
    if sessions == usize::MAX - 7 {
        return gauged(&store, keys, lens[0], &mut out);
    }
    if sessions == usize::MAX - 6 {
        return costed(&store, keys, lens[0], &mut out);
    }
    if sessions == usize::MAX - 5 {
        return adapt(&store, keys, lens[0], &mut out);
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
                                adaptive: None,
                                costs: UNKNOWN,
                                last: RangeStrategy::Buffered,
                                budget: 0,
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

/// The arms of a case in the modes whose batches recur, each with the
/// strategy it reads by.
type Arms<'a, V> = Vec<(Arm<'a, V>, &'static str)>;

fn arm<'a, V: Cell>(
    store: &Store<'_, V>,
    name: &'a str,
    policy: CachePolicy,
    leaf_limit: Option<usize>,
) -> io::Result<Arm<'a, V>> {
    Ok(Arm {
        name,
        policy,
        cached: policy != CachePolicy::Disabled,
        session: store.db.read_session(policy)?,
        buffers: ScanBuffers::dual(WINDOW, 0)?,
        memo: leaf_limit.map(ScanMemo::new),
        leaf_limit: leaf_limit.unwrap_or(0),
        adaptive: None,
        costs: UNKNOWN,
        last: RangeStrategy::Buffered,
        budget: 0,
    })
}

const BRANCHES: CachePolicy = CachePolicy::Branches {
    pages: PAGES,
    bytes: 16 * KIB * KIB,
};

/// Leaf memos. A memo saves the decoding of a leaf it has seen with the
/// same bytes, so it can only pay when ranges come again. The arms: a
/// session without a cache and a session with a branch cache, both through
/// the library's `Given` schedule, which lends the rows as the memo does;
/// and one session per memo limit.
fn memo<'a, V: Cell>(store: &Store<'_, V>) -> io::Result<Arms<'a, V>> {
    let mut arms = vec![
        (
            arm(store, "memo-none", CachePolicy::Disabled, None)?,
            "api-given",
        ),
        (arm(store, "memo-branches", BRANCHES, None)?, "cached-given"),
    ];
    for (name, limit) in MEMOS {
        arms.push((
            arm(store, name, CachePolicy::Disabled, Some(limit))?,
            "memo-each",
        ));
    }
    Ok(arms)
}

/// The sessions of `pool` mode whose pool holds leaves, by the limit of
/// encoded bytes.
const POOLED: [(&str, usize); 3] = [
    ("pool-all-1m", KIB * KIB),
    ("pool-all-16m", 16 * KIB * KIB),
    ("pool-all-256m", 256 * KIB * KIB),
];
/// The adaptive arms of `pool` mode: how many ranges the history holds,
/// and how often a scan is measured.
const ADAPTIVE: [(&str, usize, usize); 3] = [
    ("pool-adaptive-64", 64, 1),
    ("pool-adaptive-512", 512, 1),
    ("pool-adaptive-512-s8", 512, 8),
];
/// The decoded bytes an adaptive arm may hold.
const BUDGET: usize = 256 * KIB * KIB;
/// What the adaptive arms are told about costs: nothing. The decoding time
/// and the sizes then come from the controller's own calibration, so no
/// time measured on one host goes in. The costs of a descent, of a probe
/// and of filling are not calibrated by the library and stay zero here,
/// which leaves the branch path without a reason to be chosen.
const UNKNOWN: RangeCosts = RangeCosts {
    descent_ns: 0,
    decode_ns: 0,
    branch_probe_ns: 0,
    full_probe_ns: 0,
    branch_fill_ns: 0,
    full_fill_ns: 0,
    branch_bytes: 0,
    full_bytes: 0,
};

/// Leaves in the session's pool. The arms: the two references of [`memo`];
/// the largest memo; one `All` session per limit, read through
/// `try_visit_range_borrowed`; and the adaptive dispatcher with a history
/// of one batch and of eight.
fn pool<'a, V: Cell>(store: &Store<'_, V>) -> io::Result<Arms<'a, V>> {
    let (memo_name, memo_limit) = MEMOS[2];
    let mut arms = vec![
        (
            arm(store, "pool-none", CachePolicy::Disabled, None)?,
            "api-given",
        ),
        (arm(store, "pool-branches", BRANCHES, None)?, "cached-given"),
        (
            arm(store, memo_name, CachePolicy::Disabled, Some(memo_limit))?,
            "memo-each",
        ),
        (
            arm(store, "pool-borrowed-branches", BRANCHES, None)?,
            "borrowed-each",
        ),
    ];
    for (name, bytes) in POOLED {
        let policy = CachePolicy::All {
            pages: PAGES,
            bytes,
        };
        arms.push((arm(store, name, policy, None)?, "borrowed-each"));
    }
    for (name, history, interval) in ADAPTIVE {
        arms.push((
            adaptive(store, name, history, interval, None)?,
            "adaptive-each",
        ));
    }
    Ok(arms)
}

/// An arm that reads through `AdaptiveRanges` with calibration: a history
/// of `history` ranges, one scan in `interval` measured, and new samples
/// weighted by a quarter. With `prior`, the cost of a descent and the
/// branch pages per level below the root, the dispatcher also forecasts
/// branch hits from its capacity.
fn adaptive<'a, V: Cell>(
    store: &Store<'_, V>,
    name: &'a str,
    history: usize,
    interval: usize,
    prior: Option<(u64, &[NonZeroU32])>,
) -> io::Result<Arm<'a, V>> {
    let mut arm = arm(store, name, CachePolicy::Disabled, None)?;
    let sizing = Sizing {
        key: |_| Some(0),
        value: V::heap,
    };
    let none = || io::Error::other("a zero where the dispatcher takes none");
    let mut dispatcher = AdaptiveRanges::new(
        store.db.read_session(CachePolicy::Disabled)?,
        MemoryBudget(BUDGET),
        sizing,
        NonZeroUsize::new(history).ok_or_else(none)?,
    )
    .with_calibration(NonZeroU64::new(4).ok_or_else(none)?)
    .with_sample_interval(NonZeroUsize::new(interval).ok_or_else(none)?);
    if let Some((descent_ns, widths)) = prior {
        dispatcher = dispatcher.with_branch_prior(
            widths,
            NonZeroUsize::new(BRANCH_HEAP).ok_or_else(none)?,
            NonZeroUsize::new(BRANCH_ENCODED).ok_or_else(none)?,
        );
        arm.costs.descent_ns = descent_ns;
    }
    arm.adaptive = Some(dispatcher);
    arm.leaf_limit = BUDGET;
    Ok(arm)
}

/// The sizes of a branch page the prior is told: those of `u64` keys in
/// [Heap of the caches](../README.md#heap-of-the-caches), rounded up. With
/// the budget of this run they only say that every branch fits.
const BRANCH_HEAP: usize = 400;
const BRANCH_ENCODED: usize = 128;
const SHIFT_BATCHES: u64 = 48;
/// Of the 64 ranges of a `hot` batch, those drawn from the hot set.
const HOT: usize = 56;

/// What a branch cache saves a scan of `len` keys on this host, now: the
/// difference of the medians of nine scattered batches read without a cache
/// and with every branch held, per range. It is what the dispatcher with a
/// prior is told a descent costs, since the library does not measure that.
fn descent<V: Cell>(store: &Store<'_, V>, shape: Shape) -> io::Result<u64> {
    let mut none = arm(store, "", CachePolicy::Disabled, None)?;
    let mut held = arm(store, "", BRANCHES, None)?;
    let (mut without, mut with) = (Vec::new(), Vec::new());
    for seed in 0..12 {
        let batch = ranges::batch(SEED ^ 0x5eed ^ seed, &shape);
        let plain = measure(&mut none, store.directory, &batch, "api-given")?.ns;
        let cached = measure(&mut held, store.directory, &batch, "cached-given")?.ns;
        // The first batches fill the cache.
        if seed >= 3 {
            without.push(plain);
            with.push(cached);
        }
    }
    without.sort_unstable();
    with.sort_unstable();
    let middle = without.len() / 2;
    Ok(without[middle].saturating_sub(with[middle]) / cast::to_u64(shape.ranges))
}

/// Ranges that change on the way, warm. Two sequences of 48 batches of 64
/// ranges:
///
/// - `shift`: the same dense batch sixteen times, then sixteen batches of
///   new scattered ranges, then the first batch sixteen times again.
/// - `hot`: every batch holds 56 ranges out of a fixed set of 64 scattered
///   ones, at rotating positions, and 8 new scattered ranges.
///
/// The arms are kept over a sequence and answer each batch one after the
/// other, rotated: no cache; a branch cache; leaves in the pool under two
/// limits; and two adaptive dispatchers, one that is told nothing, one that
/// is told a descent cost measured at the start of the run and the branch
/// pages of every level.
fn shift<V: Cell>(
    store: &Store<'_, V>,
    keys: u64,
    lens: [u64; 2],
    out: &mut impl io::Write,
) -> io::Result<()> {
    store.warm(false, keys)?;
    // Branch pages per level below the root, from the fanout.
    let mut widths = Vec::new();
    let mut pages = keys.div_ceil(16);
    while pages > 16 {
        pages = pages.div_ceil(16);
        widths.push(
            NonZeroU32::new(u32::try_from(pages).map_err(io::Error::other)?)
                .ok_or_else(|| io::Error::other("a level without pages"))?,
        );
    }
    widths.reverse();
    for len in lens {
        let shape = |layout| Shape {
            keys,
            ranges: MEMO_RANGES,
            len,
            degree: 1,
            layout,
        };
        let [dense, scattered] = Layout::ALL.map(shape);
        let descent_ns = descent(store, scattered)?;
        eprintln!(
            "{} bytes, {len} keys: a descent is taken to cost {descent_ns} ns; widths {widths:?}",
            store.bytes
        );
        for scenario in ["shift", "hot"] {
            let mut arms: Arms<'_, V> = vec![
                (
                    arm(store, "pool-none", CachePolicy::Disabled, None)?,
                    "api-given",
                ),
                (arm(store, "pool-branches", BRANCHES, None)?, "cached-given"),
            ];
            for (name, bytes) in [POOLED[0], POOLED[2]] {
                let policy = CachePolicy::All {
                    pages: PAGES,
                    bytes,
                };
                arms.push((arm(store, name, policy, None)?, "borrowed-each"));
            }
            arms.push((
                adaptive(store, "pool-adaptive", 512, 8, None)?,
                "adaptive-each",
            ));
            arms.push((
                adaptive(
                    store,
                    "pool-adaptive-prior",
                    512,
                    8,
                    Some((descent_ns, &widths)),
                )?,
                "adaptive-each",
            ));
            let order: Vec<usize> = (0..arms.len()).collect();
            let hot = ranges::batch(SEED, &scattered);
            for batch in 0..SHIFT_BATCHES {
                let mut case = if scenario == "shift" {
                    if (16..32).contains(&batch) {
                        Case::new(store, SEED + batch, scattered)
                    } else {
                        let mut case = Case::new(store, SEED, dense);
                        case.pool = 1;
                        case
                    }
                } else {
                    let turn = cast::to_usize(batch) * 7;
                    let mut ranges: Vec<Range> =
                        (0..HOT).map(|at| hot[(turn + at) % hot.len()]).collect();
                    ranges.extend(
                        ranges::batch(SEED + 1 + batch, &scattered)
                            .into_iter()
                            .take(MEMO_RANGES - HOT),
                    );
                    let mut case = Case::of(store, scattered, ranges);
                    case.pool = cast::to_u64(hot.len());
                    case
                };
                case.scenario = scenario;
                for at in rotated(&order, cast::to_usize(batch)) {
                    let (arm, strategy) = &mut arms[at];
                    store.trial(out, false, batch, &case, arm, strategy)?;
                }
            }
        }
    }
    Ok(())
}

/// The shares of hot ranges in a batch of 64, the sizes of the hot set and
/// the budgets of decoded bytes that `adapt` mode crosses. A hot range
/// comes again after `set / hot` batches: with 64 ranges per batch and a
/// history of 512, a set of 2048 never recurs within the history.
const ADAPT_HOT: [usize; 4] = [0, 32, 56, 64];
const ADAPT_SETS: [usize; 3] = [64, 256, 2048];
const ADAPT_BUDGETS: [(&str, usize); 4] = [
    ("0", 0),
    ("1m", KIB * KIB),
    ("16m", 16 * KIB * KIB),
    ("256m", 256 * KIB * KIB),
];
const ADAPT_BATCHES: u64 = 96;
/// Branch addresses the improved dispatcher may remember.
const SHADOW_PAGES: usize = 4096;

/// A fixed session under a budget of decoded bytes, as the dispatchers
/// have one.
fn budgeted<'a, V: Cell>(
    store: &Store<'_, V>,
    name: &'a str,
    policy: CachePolicy,
    budget: usize,
) -> io::Result<Arm<'a, V>> {
    let mut arm = arm(store, name, policy, None)?;
    if policy != CachePolicy::Disabled {
        arm.session.configure_cache(
            CachePlan {
                policy,
                eviction: PageEviction::BranchPriority,
            },
            MemoryBudget(budget),
            Sizing {
                key: |_| Some(0),
                value: V::heap,
            },
        );
    }
    arm.budget = budget;
    Ok(arm)
}

/// A dispatcher with a history of 512 ranges, one scan in eight measured
/// and new samples weighted by a quarter, told `costs` with every range.
/// `keep` and `window` choose the two settings apart; with `shadow` it
/// also counts its buffered descents.
fn dispatcher<'a, V: Cell>(
    store: &Store<'_, V>,
    name: &'a str,
    budget: usize,
    costs: RangeCosts,
    (keep, window, shadow): (bool, bool, bool),
) -> io::Result<Arm<'a, V>> {
    let mut arm = arm(store, name, CachePolicy::Disabled, None)?;
    let none = || io::Error::other("a zero where the dispatcher takes none");
    let mut dispatcher = AdaptiveRanges::new(
        store.db.read_session(CachePolicy::Disabled)?,
        MemoryBudget(budget),
        Sizing {
            key: |_| Some(0),
            value: V::heap,
        },
        NonZeroUsize::new(512).ok_or_else(none)?,
    )
    .with_calibration(NonZeroU64::new(4).ok_or_else(none)?)
    .with_sample_interval(NonZeroUsize::new(8).ok_or_else(none)?);
    if keep {
        dispatcher = dispatcher.with_retention(Retention::Keep);
    }
    if window {
        dispatcher = dispatcher.with_evaluation(Evaluation::Window);
    }
    if shadow {
        dispatcher =
            dispatcher.with_shadow_descents(NonZeroUsize::new(SHADOW_PAGES).ok_or_else(none)?);
    }
    arm.costs = costs;
    arm.adaptive = Some(dispatcher);
    arm.budget = budget;
    Ok(arm)
}

/// Seven readers under the same conditions, warm, over 96 batches of 64
/// scattered ranges: no cache; a branch cache; a pool of leaves read
/// through `try_visit_range_borrowed`; the dispatcher as it was; the
/// dispatcher with only the pool kept, with only the window evaluation, and
/// with both and shadow descents. A scenario fixes how many ranges of a
/// batch come from a hot set, spread evenly among new ones, how large that
/// set is, and the budget of decoded bytes every caching reader is held to.
/// A budget of zero leaves a dispatcher nothing to choose: what it then
/// takes longer than the session without a cache is its own cost.
fn adapt<V: Cell>(
    store: &Store<'_, V>,
    keys: u64,
    len: u64,
    out: &mut impl io::Write,
) -> io::Result<()> {
    store.warm(false, keys)?;
    let shape = |ranges| Shape {
        keys,
        ranges,
        len,
        degree: 1,
        layout: Layout::Scattered,
    };
    let batch_shape = shape(MEMO_RANGES);
    let descent_ns = descent(store, batch_shape)?;
    eprintln!(
        "{} bytes, {len} keys: a descent is taken to cost {descent_ns} ns",
        store.bytes
    );
    let all = CachePolicy::All {
        pages: PAGES,
        bytes: usize::MAX,
    };
    let branches = CachePolicy::Branches {
        pages: PAGES,
        bytes: usize::MAX,
    };
    for hot in ADAPT_HOT {
        for set in ADAPT_SETS {
            // Without hot ranges the size of the set means nothing.
            if hot == 0 && set != ADAPT_SETS[0] {
                continue;
            }
            let pool = ranges::batch(SEED ^ 0xad, &shape(set));
            for (label, budget) in ADAPT_BUDGETS {
                let mut arms: Arms<'_, V> = vec![
                    (
                        budgeted(store, "adapt-none", CachePolicy::Disabled, budget)?,
                        "api-given",
                    ),
                    (
                        budgeted(store, "adapt-branches", branches, budget)?,
                        "cached-given",
                    ),
                    (
                        budgeted(store, "adapt-leaves", all, budget)?,
                        "borrowed-each",
                    ),
                ];
                let told = RangeCosts {
                    descent_ns,
                    ..UNKNOWN
                };
                for (name, mode) in [
                    ("adapt-current", (false, false, false)),
                    ("adapt-keep", (true, false, false)),
                    ("adapt-window", (false, true, false)),
                    ("adapt-improved", (true, true, true)),
                ] {
                    arms.push((
                        dispatcher(store, name, budget, told, mode)?,
                        "adaptive-each",
                    ));
                }
                let order: Vec<usize> = (0..arms.len()).collect();
                let scenario: &'static str =
                    Box::leak(format!("hot{hot}-set{set}-{label}").into_boxed_str());
                for batch in 0..ADAPT_BATCHES {
                    let ranges = mixed(&pool, batch, hot, batch_shape);
                    let mut case = Case::of(store, batch_shape, ranges);
                    case.pool = cast::to_u64(set);
                    case.scenario = scenario;
                    for at in rotated(&order, cast::to_usize(batch)) {
                        let (arm, strategy) = &mut arms[at];
                        store.trial(out, false, batch, &case, arm, strategy)?;
                    }
                }
            }
        }
    }
    Ok(())
}

/// The samples behind each measured cost, after three that fill the caches.
const COST_SAMPLES: u64 = 9;

/// What the dispatchers of `costs` mode are told, measured on this host at
/// the start of the run on batches of new scattered ranges, per range, as
/// the median of paired differences between readers of the same batch:
///
/// - a branch probe: a branch cache that may hold nothing, against no
///   cache;
/// - a descent: no cache against a branch cache that holds every branch,
///   plus the probe;
/// - a full probe: a pool of leaves that may hold nothing, against a
///   borrowed scan without a pool;
/// - filling branches and filling leaves: a cache that starts empty with
///   every batch, against the one that may hold nothing.
///
/// A difference below zero is taken as zero. The decoding time and the
/// sizes are left at zero: the library calibrates those. Cold, the files
/// of the store are dropped from the page cache before every reader.
fn measured<V: Cell>(store: &Store<'_, V>, shape: Shape, cold: bool) -> io::Result<RangeCosts> {
    let all = CachePolicy::All {
        pages: PAGES,
        bytes: usize::MAX,
    };
    let branches = CachePolicy::Branches {
        pages: PAGES,
        bytes: usize::MAX,
    };
    let mut none = arm(store, "", CachePolicy::Disabled, None)?;
    let mut plain = arm(store, "", CachePolicy::Disabled, None)?;
    let mut held = arm(store, "", BRANCHES, None)?;
    let mut branch_refused = budgeted(store, "", branches, 0)?;
    let mut full_refused = budgeted(store, "", all, 0)?;
    let mut samples: [Vec<u64>; 5] = Default::default();
    for seed in 0..3 + COST_SAMPLES {
        let batch = ranges::batch(SEED ^ 0xc057 ^ seed, &shape);
        let time = |arm: &mut Arm<'_, V>, strategy| -> io::Result<u64> {
            if cold {
                drop_store(store.directory)?;
            }
            Ok(measure(arm, store.directory, &batch, strategy)?.ns)
        };
        let without = time(&mut none, "api-given")?;
        let borrowed = time(&mut plain, "borrowed-each")?;
        let hit = time(&mut held, "cached-given")?;
        let branch_probe = time(&mut branch_refused, "cached-given")?;
        let full_probe = time(&mut full_refused, "borrowed-each")?;
        let branch_fill = time(&mut budgeted(store, "", branches, BUDGET)?, "cached-given")?;
        let full_fill = time(&mut budgeted(store, "", all, BUDGET)?, "borrowed-each")?;
        if seed >= 3 {
            let probe = branch_probe.saturating_sub(without);
            for (slot, value) in [
                probe,
                without.saturating_sub(hit) + probe,
                full_probe.saturating_sub(borrowed),
                branch_fill.saturating_sub(branch_probe),
                full_fill.saturating_sub(full_probe),
            ]
            .into_iter()
            .enumerate()
            {
                samples[slot].push(value);
            }
        }
    }
    let per_range = |slot: usize| {
        let mut values = samples[slot].clone();
        values.sort_unstable();
        values[values.len() / 2] / cast::to_u64(shape.ranges)
    };
    Ok(RangeCosts {
        branch_probe_ns: per_range(0),
        descent_ns: per_range(1),
        full_probe_ns: per_range(2),
        branch_fill_ns: per_range(3),
        full_fill_ns: per_range(4),
        ..UNKNOWN
    })
}

/// The scenarios of `costs` mode: hot ranges of a batch of 64 and the
/// size of the hot set. All 64 ranges out of 448 is a cycle of seven
/// batches, inside a history of 512 and far above the ratio of decoding
/// to probing.
const COSTED_WARM: [(usize, usize); 7] = [
    (0, 64),
    (32, 64),
    (32, 448),
    (56, 64),
    (56, 448),
    (64, 64),
    (64, 448),
];
const COSTED_COLD: [(usize, usize); 4] = [(0, 64), (56, 64), (64, 64), (64, 448)];
const COSTED_COLD_BATCHES: u64 = 48;

/// The four combinations of `Retention` and `Evaluation`, told the probe
/// and fill costs of [`measured`], beside the three fixed readers of
/// [`adapt`], over the same kind of batches: new ranges, partly hot
/// ranges, and cycles of hot ranges short and long. Warm under budgets of
/// 16 and 256 MiB; then cold, with the costs measured cold, under 256 MiB.
/// The costs go to standard error as a line that starts with `costs,`.
fn costed<V: Cell>(
    store: &Store<'_, V>,
    keys: u64,
    len: u64,
    out: &mut impl io::Write,
) -> io::Result<()> {
    let shape = |ranges| Shape {
        keys,
        ranges,
        len,
        degree: 1,
        layout: Layout::Scattered,
    };
    let batch_shape = shape(MEMO_RANGES);
    let all = CachePolicy::All {
        pages: PAGES,
        bytes: usize::MAX,
    };
    let branches = CachePolicy::Branches {
        pages: PAGES,
        bytes: usize::MAX,
    };
    for cold in [false, true] {
        store.warm(cold, keys)?;
        let told = measured(store, batch_shape, cold)?;
        eprintln!(
            "costs,{},{},{},{},{},{},{}",
            store.bytes,
            if cold { "cold" } else { "warm" },
            told.descent_ns,
            told.branch_probe_ns,
            told.full_probe_ns,
            told.branch_fill_ns,
            told.full_fill_ns
        );
        let grid: &[(usize, usize)] = if cold { &COSTED_COLD } else { &COSTED_WARM };
        let budgets = &ADAPT_BUDGETS[if cold { 3 } else { 2 }..];
        let batches = if cold {
            COSTED_COLD_BATCHES
        } else {
            ADAPT_BATCHES
        };
        for &(hot, set) in grid {
            let pool = ranges::batch(SEED ^ 0xad, &shape(set));
            for &(label, budget) in budgets {
                let mut arms: Arms<'_, V> = vec![
                    (
                        budgeted(store, "adapt-none", CachePolicy::Disabled, budget)?,
                        "api-given",
                    ),
                    (
                        budgeted(store, "adapt-branches", branches, budget)?,
                        "cached-given",
                    ),
                    (
                        budgeted(store, "adapt-leaves", all, budget)?,
                        "borrowed-each",
                    ),
                ];
                for (name, keep, window) in [
                    ("adapt-discard-recurrences", false, false),
                    ("adapt-keep-recurrences", true, false),
                    ("adapt-discard-window", false, true),
                    ("adapt-keep-window", true, true),
                ] {
                    arms.push((
                        dispatcher(store, name, budget, told, (keep, window, false))?,
                        "adaptive-each",
                    ));
                }
                let order: Vec<usize> = (0..arms.len()).collect();
                let scenario: &'static str =
                    Box::leak(format!("hot{hot}-set{set}-{label}").into_boxed_str());
                for batch in 0..batches {
                    let mut case =
                        Case::of(store, batch_shape, mixed(&pool, batch, hot, batch_shape));
                    case.pool = cast::to_u64(set);
                    case.scenario = scenario;
                    for at in rotated(&order, cast::to_usize(batch)) {
                        let (arm, strategy) = &mut arms[at];
                        store.trial(out, cold, batch, &case, arm, strategy)?;
                    }
                }
            }
        }
    }
    Ok(())
}

/// How one measured cost is written: `u` unobserved, `b` and the limit
/// when below it, `o` and the nanoseconds when observed.
fn written(cost: MeasuredCost) -> String {
    match cost {
        MeasuredCost::Unobserved => "u".to_owned(),
        MeasuredCost::BelowLimit { limit_ns } => format!("b{limit_ns}"),
        MeasuredCost::Observed { ns } => format!("o{ns}"),
    }
}

/// The dispatcher with the pool kept and the window evaluation, by where
/// its probe and fill costs come from, beside the fixed readers of
/// [`adapt`] under 256 MiB, warm and then cold as in [`costed`]:
///
/// - `zero`: told that they are nothing, one scan in eight sampled;
/// - `told`: told the costs of [`measured`];
/// - `self`: told nothing and measuring them on one scan in eight;
/// - `zero-every` and `self-every`: the same with every scan sampled, so
///   that the pair differs only in reading the clock around every lookup
///   and admission of every scan.
///
/// All are told the measured descent cost. What each self-measuring
/// dispatcher holds at the end of a scenario goes to standard error as a
/// line that starts with `gauge,`.
fn gauged<V: Cell>(
    store: &Store<'_, V>,
    keys: u64,
    len: u64,
    out: &mut impl io::Write,
) -> io::Result<()> {
    let shape = |ranges| Shape {
        keys,
        ranges,
        len,
        degree: 1,
        layout: Layout::Scattered,
    };
    let batch_shape = shape(MEMO_RANGES);
    let all = CachePolicy::All {
        pages: PAGES,
        bytes: usize::MAX,
    };
    let branches = CachePolicy::Branches {
        pages: PAGES,
        bytes: usize::MAX,
    };
    let (label, budget) = ADAPT_BUDGETS[3];
    let every = NonZeroUsize::MIN;
    for cold in [false, true] {
        store.warm(cold, keys)?;
        let told = measured(store, batch_shape, cold)?;
        let state = if cold { "cold" } else { "warm" };
        eprintln!(
            "costs,{},{state},{},{},{},{},{}",
            store.bytes,
            told.descent_ns,
            told.branch_probe_ns,
            told.full_probe_ns,
            told.branch_fill_ns,
            told.full_fill_ns
        );
        let zero = RangeCosts {
            descent_ns: told.descent_ns,
            ..UNKNOWN
        };
        let grid: &[(usize, usize)] = if cold { &COSTED_COLD } else { &COSTED_WARM };
        let batches = if cold {
            COSTED_COLD_BATCHES
        } else {
            ADAPT_BATCHES
        };
        for &(hot, set) in grid {
            let pool = ranges::batch(SEED ^ 0xad, &shape(set));
            let mut arms: Arms<'_, V> = vec![
                (
                    budgeted(store, "adapt-none", CachePolicy::Disabled, budget)?,
                    "api-given",
                ),
                (
                    budgeted(store, "adapt-branches", branches, budget)?,
                    "cached-given",
                ),
                (
                    budgeted(store, "adapt-leaves", all, budget)?,
                    "borrowed-each",
                ),
            ];
            for (name, costs, gauge, interval) in [
                ("adapt-zero", zero, false, None),
                ("adapt-told", told, false, None),
                ("adapt-self", zero, true, None),
                ("adapt-zero-every", zero, false, Some(every)),
                ("adapt-self-every", zero, true, Some(every)),
            ] {
                let mut arm = dispatcher(store, name, budget, costs, (true, true, false))?;
                arm.adaptive = arm.adaptive.take().map(|mut dispatcher| {
                    if let Some(interval) = interval {
                        dispatcher = dispatcher.with_sample_interval(interval);
                    }
                    if gauge {
                        dispatcher = dispatcher.with_measured_costs();
                    }
                    dispatcher
                });
                arms.push((arm, "adaptive-each"));
            }
            let order: Vec<usize> = (0..arms.len()).collect();
            let scenario: &'static str =
                Box::leak(format!("hot{hot}-set{set}-{label}").into_boxed_str());
            for batch in 0..batches {
                let mut case = Case::of(store, batch_shape, mixed(&pool, batch, hot, batch_shape));
                case.pool = cast::to_u64(set);
                case.scenario = scenario;
                for at in rotated(&order, cast::to_usize(batch)) {
                    let (arm, strategy) = &mut arms[at];
                    store.trial(out, cold, batch, &case, arm, strategy)?;
                }
            }
            for (arm, _) in &arms {
                if let Some(seen) = arm
                    .adaptive
                    .as_ref()
                    .and_then(AdaptiveRanges::measured_costs)
                {
                    eprintln!(
                        "gauge,{},{state},{scenario},{},{},{},{},{},{}",
                        store.bytes,
                        arm.name,
                        seen.clock_ns,
                        written(seen.branch_probe),
                        written(seen.full_probe),
                        written(seen.branch_fill),
                        written(seen.full_fill)
                    );
                }
            }
        }
    }
    Ok(())
}

/// Keys in a range of `slide` mode, and the part of it the range before
/// covered: a half, a sixteenth, or nothing.
const SLIDE_LENS: [u64; 3] = [16, 256, 4096];
const SLIDE_SHARES: [u64; 3] = [2, 16, 0];

/// Ranges that follow one another through the keys, each sharing a fixed
/// part with the one before: the history always holds an overlapping
/// query, so the leaf path has something to save, but a scan finds only
/// that part resident and looks up every page. The dispatcher with the
/// pool kept and the window evaluation, told that probes and fills cost
/// nothing (`zero`) and measuring them (`self`), beside the fixed readers
/// of [`adapt`], warm under 16 MiB: less than the store, so that a range
/// met again after the keys wrap around is no longer resident. The longest
/// ranges are left out where 64 of them do not fit the keys. Both are told the measured descent
/// cost. What `self` holds at the end of a scenario goes to standard
/// error as a line that starts with `gauge,`; the scenario is named
/// `len<keys>-share<n>`, share 0 for ranges that only touch.
fn sliding<V: Cell>(store: &Store<'_, V>, keys: u64, out: &mut impl io::Write) -> io::Result<()> {
    let all = CachePolicy::All {
        pages: PAGES,
        bytes: usize::MAX,
    };
    let branches = CachePolicy::Branches {
        pages: PAGES,
        bytes: usize::MAX,
    };
    let (_, budget) = ADAPT_BUDGETS[2];
    store.warm(false, keys)?;
    for len in SLIDE_LENS {
        if len * cast::to_u64(MEMO_RANGES) * 4 > keys {
            continue;
        }
        let shape = Shape {
            keys,
            ranges: MEMO_RANGES,
            len,
            degree: 1,
            layout: Layout::Scattered,
        };
        let told = measured(store, shape, false)?;
        eprintln!(
            "costs,{},len{len},{},{},{},{},{}",
            store.bytes,
            told.descent_ns,
            told.branch_probe_ns,
            told.full_probe_ns,
            told.branch_fill_ns,
            told.full_fill_ns
        );
        let zero = RangeCosts {
            descent_ns: told.descent_ns,
            ..UNKNOWN
        };
        for share in SLIDE_SHARES {
            let step = len - len.checked_div(share).unwrap_or(0);
            let mut arms: Arms<'_, V> = vec![
                (
                    budgeted(store, "adapt-none", CachePolicy::Disabled, budget)?,
                    "api-given",
                ),
                (
                    budgeted(store, "adapt-branches", branches, budget)?,
                    "cached-given",
                ),
                (
                    budgeted(store, "adapt-leaves", all, budget)?,
                    "borrowed-each",
                ),
            ];
            for (name, gauge) in [("adapt-zero", false), ("adapt-self", true)] {
                let mut arm = dispatcher(store, name, budget, zero, (true, true, false))?;
                if gauge {
                    arm.adaptive = arm.adaptive.take().map(AdaptiveRanges::with_measured_costs);
                }
                arms.push((arm, "adaptive-each"));
            }
            let order: Vec<usize> = (0..arms.len()).collect();
            let scenario: &'static str =
                Box::leak(format!("len{len}-share{share}").into_boxed_str());
            let mut first = 0;
            for batch in 0..ADAPT_BATCHES {
                let ranges = (0..MEMO_RANGES)
                    .map(|_| {
                        if first + len > keys {
                            first = 0;
                        }
                        let range = (first, first + len - 1);
                        first += step;
                        range
                    })
                    .collect();
                let mut case = Case::of(store, shape, ranges);
                case.scenario = scenario;
                for at in rotated(&order, cast::to_usize(batch)) {
                    let (arm, strategy) = &mut arms[at];
                    store.trial(out, false, batch, &case, arm, strategy)?;
                }
            }
            for (arm, _) in &arms {
                if let Some(seen) = arm
                    .adaptive
                    .as_ref()
                    .and_then(AdaptiveRanges::measured_costs)
                {
                    eprintln!(
                        "gauge,{},warm,{scenario},{},{},{},{},{},{}",
                        store.bytes,
                        arm.name,
                        seen.clock_ns,
                        written(seen.branch_probe),
                        written(seen.full_probe),
                        written(seen.branch_fill),
                        written(seen.full_fill)
                    );
                }
            }
        }
    }
    Ok(())
}

/// A batch with `hot` ranges out of `pool`, taken in turn from batch to
/// batch and put at evenly spread positions among new scattered ranges.
fn mixed(pool: &[Range], batch: u64, hot: usize, shape: Shape) -> Vec<Range> {
    let turn = cast::to_usize(batch) * hot;
    let mut fresh = ranges::batch(SEED + 1 + batch, &shape).into_iter();
    let mut taken = 0;
    let mut ranges = Vec::with_capacity(shape.ranges);
    for at in 0..shape.ranges {
        if (at + 1) * hot / shape.ranges > at * hot / shape.ranges {
            ranges.push(pool[(turn + taken) % pool.len()]);
            taken += 1;
        } else if let Some(range) = fresh.next() {
            ranges.push(range);
        }
    }
    ranges
}

/// Batches that recur. A case runs its batches out of a pool of one, of
/// eight, or without a pool. The arms are kept over the batches of a case
/// and answer each batch one after the other, rotated.
fn recurring<'a, V: Cell>(
    store: &Store<'_, V>,
    keys: u64,
    lens: [u64; 2],
    out: &mut impl io::Write,
    arms: impl Fn(&Store<'_, V>) -> io::Result<Arms<'a, V>>,
) -> io::Result<()> {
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
                    let mut arms = arms(store)?;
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
                                        adaptive: None,
                                        costs: UNKNOWN,
                                        last: RangeStrategy::Buffered,
                                        budget: 0,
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
    /// The name of the sequence of batches this one belongs to, in `shift`
    /// mode.
    scenario: &'static str,
}

impl Case {
    fn new<V: Cell>(store: &Store<'_, V>, seed: u64, shape: Shape) -> Self {
        Self::of(store, shape, ranges::batch(seed, &shape))
    }

    fn of<V: Cell>(store: &Store<'_, V>, shape: Shape, batch: Vec<Range>) -> Self {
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
            scenario: "",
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
    /// The limit `memo` was made with, or the budget of `adaptive`.
    leaf_limit: usize,
    /// The dispatcher the `adaptive-each` strategy reads through; it owns
    /// a session of its own, and the arm's counters are that session's.
    adaptive: Option<AdaptiveRanges<u64, V, Postcard>>,
    /// What `adaptive` is told about costs with every range.
    costs: RangeCosts,
    /// The path of the dispatcher's last range, to count its changes.
    last: RangeStrategy,
    /// The decoded bytes the arm may hold, in `adapt` mode.
    budget: usize,
}

impl<V> Arm<'_, V> {
    /// The session whose counters describe this arm.
    fn reader(&self) -> &ReadSession<u64, V, Postcard> {
        self.adaptive
            .as_ref()
            .map_or(&self.session, AdaptiveRanges::session)
    }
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
        let before = arm.reader().stats();
        let probed = arm.reader().scan_cache_stats();
        let reused = arm.memo.as_ref().map_or(0, ScanMemo::hits);
        let found = measure(arm, self.directory, &case.batch, strategy)?;
        if found.folds != case.answers {
            return Err(io::Error::other(format!(
                "{strategy} delivered other rows than the store holds"
            )));
        }
        let stats = arm.reader().stats();
        // The branch probes of this trial's descents, as the session counts
        // them; `admitted` below is what the hit rate was derived from
        // before the session counted.
        let probes = arm.reader().scan_cache_stats();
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
            "{},{},{},{},{},{round},{},{len},{degree},{ranges},{},{},{strategy},{},{},{},{},{},{admitted},{},{},{},{},{},{},{},{},{},{}",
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
            // misses; a session counts the branch probes of its descents,
            // and a borrowed scan counts its probes, of branches and of
            // leaves, with the point lookups.
            arm.memo.as_ref().map_or(
                probes.hits - probed.hits + (stats.hits - before.hits),
                |memo| memo.hits() - reused
            ),
            probes.misses - probed.misses + (stats.misses - before.misses),
            case.pool,
            found.chosen[0],
            found.chosen[1],
            case.scenario,
            found.switches,
            // Decoded bytes charged to the session's budget, where it has one.
            arm.reader().cache_usage().resident.map_or(0, |held| held.0),
            arm.budget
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
    /// Ranges the adaptive dispatcher read by its branch path and by its
    /// leaf path.
    chosen: [u64; 2],
    /// Ranges that the dispatcher read by another path than the one before.
    switches: u64,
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
        adaptive,
        costs,
        last: path,
        ..
    } = arm;
    let mut chosen = [0u64; 2];
    let mut switches = 0u64;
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
    } else if strategy == "borrowed-each" {
        for (slot, (first, last)) in batch.iter().enumerate() {
            session.try_visit_range_borrowed(first, last, buffers, |key, value| {
                deliver(&mut folds, slot, *key, value.seen());
                Ok(())
            })?;
        }
    } else if strategy == "adaptive-each" {
        let adaptive = adaptive
            .as_mut()
            .ok_or_else(|| io::Error::other("adaptive-each without a dispatcher"))?;
        for (slot, (first, last)) in batch.iter().enumerate() {
            let decision = adaptive.try_visit(
                first,
                last,
                buffers,
                *costs,
                |first: &u64, last: &u64| last.saturating_sub(*first).saturating_add(1),
                |key, value| {
                    deliver(&mut folds, slot, *key, value.seen());
                    Ok(())
                },
            )?;
            switches += u64::from(decision.strategy != *path);
            *path = decision.strategy;
            match decision.strategy {
                RangeStrategy::Buffered => {}
                RangeStrategy::Branches => chosen[0] += 1,
                RangeStrategy::Leaves => chosen[1] += 1,
            }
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
    Ok(Found {
        ns,
        pages,
        folds,
        chosen,
        switches,
    })
}
