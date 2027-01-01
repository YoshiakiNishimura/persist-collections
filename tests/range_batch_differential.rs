//! The range batches of a pinned session against an ordered-map model, apart
//! from the tests that came with them: batches with repeated, overlapping,
//! touching and reversed ranges at the ends of the key space, keys without a
//! successor, a callback that fails at every position, and a store damaged
//! under a pin.
//!
//! The model gives, for each input range, its rows in key order. Every
//! schedule must deliver exactly that to every slot, whatever the bridge
//! says; after an error, every slot must hold a prefix of it.
//!
//! Every test runs the three ways to read a batch: `try_visit_ranges_by`,
//! and `try_visit_ranges_cached_by` with fixed and with growing buffers. The
//! sessions differ in what they may cache, down to a branch cache of two
//! pages that evicts on nearly every descent.
#![cfg(feature = "postcard")]
use persist_collections::{
    CachePolicy, DurableBPlusTree, MapChange, Postcard, RangeBatch, ReadSession, ScanBuffers,
    SnapshotFormat,
};
use serde::de::DeserializeOwned;
use std::{
    collections::BTreeMap,
    fmt::Debug,
    fs::OpenOptions,
    io::{self, Seek as _, SeekFrom, Write as _},
    path::{Path, PathBuf},
};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

const ALL: [RangeBatch; 3] = [RangeBatch::Given, RangeBatch::Ascending, RangeBatch::Auto];

/// The three ways to read a batch.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Api {
    Plain,
    Cached,
    Streaming,
}
const APIS: [Api; 3] = [Api::Plain, Api::Cached, Api::Streaming];

/// What a session may cache: nothing, every page, every branch, or two
/// branches, which is fewer than one descent of the larger trees here needs.
const POLICIES: [CachePolicy; 4] = [
    CachePolicy::Disabled,
    CachePolicy::All {
        pages: 64,
        bytes: 1 << 20,
    },
    CachePolicy::Branches {
        pages: 1 << 16,
        bytes: 1 << 24,
    },
    CachePolicy::Branches {
        pages: 2,
        bytes: 1 << 24,
    },
];
const AMPLE: CachePolicy = POLICIES[2];

/// Scratch space for the cached calls, kept across batches as a caller would.
struct Buffers {
    fixed: ScanBuffers<false>,
    growing: ScanBuffers<true>,
}

impl Buffers {
    fn new() -> io::Result<Self> {
        Ok(Self {
            fixed: ScanBuffers::dual(4096, 0)?,
            growing: ScanBuffers::streaming(16 * 1024, 0)?,
        })
    }
}

fn visit<K, V, F>(
    pin: &mut ReadSession<K, V, F>,
    api: Api,
    buffers: &mut Buffers,
    ranges: &[(K, K)],
    strategy: RangeBatch,
    bridge: impl FnMut(&K, &K) -> bool,
    emit: impl FnMut(usize, &K, &V) -> io::Result<()>,
) -> io::Result<()>
where
    K: Clone + Ord + DeserializeOwned,
    V: Clone + DeserializeOwned,
    F: SnapshotFormat,
{
    match api {
        Api::Plain => pin.try_visit_ranges_by(ranges, strategy, bridge, emit),
        Api::Cached => {
            pin.try_visit_ranges_cached_by(ranges, strategy, &mut buffers.fixed, bridge, emit)
        }
        Api::Streaming => {
            pin.try_visit_ranges_cached_by(ranges, strategy, &mut buffers.growing, bridge, emit)
        }
    }
}

fn expect<K: Ord + Clone, V: Clone>(m: &BTreeMap<K, V>, r: &[(K, K)]) -> Vec<Vec<(K, V)>> {
    r.iter()
        .map(|(lo, hi)| {
            if lo > hi {
                vec![]
            } else {
                m.range(lo.clone()..=hi.clone())
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect()
            }
        })
        .collect()
}

fn prefix_of<T: PartialEq + Debug>(got: &[Vec<T>], want: &[Vec<T>]) {
    for (g, w) in got.iter().zip(want) {
        assert!(
            g.len() <= w.len() && g[..] == w[..g.len()],
            "not a prefix: {g:?} of {w:?}"
        );
    }
}

/// u64 keys: random batches with heavy duplication, boundaries, random and
/// adversarial bridges, on pins of thirteen generations. A pin keeps its
/// cache from batch to batch, so later batches descend through branches that
/// earlier ones admitted or evicted.
#[test]
fn integers() -> io::Result<()> {
    let mut rng = Rng(0x00ab_cdef);
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    let mut model: BTreeMap<u64, u64> = (0..6000).map(|k| (k * 3, k)).collect();
    model.insert(u64::MAX, 1);
    model.insert(u64::MAX - 1, 2);
    model.insert(0, 9);
    let mut generation = db.load_sorted(0, model.iter().map(|(k, v)| (*k, *v)))?;
    let mut pins = vec![];
    for round in 0..12 {
        let policy = POLICIES[round % POLICIES.len()];
        pins.push((db.read_session(policy)?, model.clone()));
        let mut changes = vec![];
        for _ in 0..200 {
            let key = rng.below(20000);
            if rng.below(3) == 0 {
                if model.remove(&key).is_some() {
                    changes.push(MapChange::Remove { key });
                }
            } else {
                model.insert(key, round as u64);
                changes.push(MapChange::Associate {
                    key,
                    value: round as u64,
                });
            }
        }
        generation = db.publish(generation, changes)?;
    }
    pins.push((db.read_session(POLICIES[3])?, model.clone()));
    let mut buffers = Buffers::new()?;
    let mut trials = 0;
    for (pin, model) in &mut pins {
        for t in 0..8 {
            let n = rng.below(40) as usize;
            let mut ranges: Vec<(u64, u64)> = (0..n)
                .map(|_| {
                    let lo = match rng.below(6) {
                        0 => u64::MAX - rng.below(3),
                        1 => rng.below(3),
                        _ => rng.below(19000),
                    };
                    let len = match rng.below(5) {
                        0 => 0,
                        1 => rng.below(4),
                        2 => rng.below(3000),
                        3 => u64::MAX,
                        _ => rng.below(200),
                    };
                    if rng.below(12) == 0 {
                        (lo, lo.wrapping_sub(1 + rng.below(5)))
                    } else {
                        (lo, lo.saturating_add(len))
                    }
                })
                .collect();
            // Exact duplicates and touching neighbours.
            for i in 0..n / 3 {
                let (lo, hi) = ranges[i];
                ranges.push((lo, hi));
                if hi < u64::MAX && hi >= lo {
                    ranges.push((hi + 1, hi.saturating_add(5)));
                    ranges.push((hi, hi));
                }
            }
            let want = expect(model, &ranges);
            for api in APIS {
                for strategy in ALL {
                    for mode in 0..5 {
                        let mut seed = Rng(t * 31 + mode + 1);
                        let mut got = vec![Vec::new(); ranges.len()];
                        let mut last_key: Vec<Option<u64>> = vec![None; ranges.len()];
                        visit(
                            pin,
                            api,
                            &mut buffers,
                            &ranges,
                            strategy,
                            |hi: &u64, lo: &u64| match mode {
                                0 => false,
                                1 => true,
                                2 => hi.checked_add(1) == Some(*lo),
                                3 => seed.below(2) == 0,
                                _ => lo - hi < 50,
                            },
                            |slot, k, v| {
                                assert!(last_key[slot].is_none_or(|p| p < *k), "order in slot");
                                last_key[slot] = Some(*k);
                                got[slot].push((*k, *v));
                                Ok(())
                            },
                        )?;
                        assert_eq!(
                            got, want,
                            "{api:?} {strategy:?} mode {mode} ranges {ranges:?}"
                        );
                        trials += 1;
                    }
                }
            }
        }
    }
    assert_eq!(trials, 13 * 8 * 3 * 3 * 5);
    Ok(())
}

/// Order across slots: Given must finish a slot before a later input slot
/// starts.
#[test]
fn given_keeps_caller_order() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    db.load_sorted(0, (0..500u64).map(|k| (k, k)))?;
    let mut buffers = Buffers::new()?;
    let ranges = [(400, 450), (0, 10), (5, 420), (9, 8), (0, 10)];
    for policy in POLICIES {
        let mut pin = db.read_session(policy)?;
        for api in APIS {
            let mut slots = vec![];
            visit(
                &mut pin,
                api,
                &mut buffers,
                &ranges,
                RangeBatch::Given,
                |_, _| true,
                |s, _, _| {
                    slots.push(s);
                    Ok(())
                },
            )?;
            assert!(slots.windows(2).all(|w| w[0] <= w[1]), "{api:?}");
            assert_eq!(slots.len(), 51 + 11 + 416 + 11, "{api:?}");
        }
    }
    Ok(())
}

/// String keys, which have no successor for a bridge to test: overlap and
/// duplicates.
#[test]
fn strings() -> io::Result<()> {
    let mut rng = Rng(77);
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<String, u64, Postcard>::open(dir.path(), 1)?;
    let key = |n: u64| format!("k{:05}{}", n, "x".repeat((n % 7) as usize));
    let model: BTreeMap<String, u64> = (0..3000)
        .map(|n| (key(n * 2), n))
        .chain([(String::new(), 0)])
        .collect();
    db.load_sorted(0, model.iter().map(|(k, v)| (k.clone(), *v)))?;
    let mut buffers = Buffers::new()?;
    let mut pins = Vec::new();
    for policy in POLICIES {
        pins.push(db.read_session(policy)?);
    }
    for batch in 0..40 {
        let mut ranges: Vec<(String, String)> = (0..rng.below(30))
            .map(|_| {
                let a = rng.below(6100);
                let b = a + rng.below(400);
                match rng.below(8) {
                    0 => (String::new(), key(b)),
                    1 => (key(b), key(a)),
                    2 => (format!("k{a:05}"), format!("k{a:05}")),
                    _ => (key(a), key(b)),
                }
            })
            .collect();
        ranges.extend(ranges.clone().into_iter().take(5));
        let want = expect(&model, &ranges);
        let pin = &mut pins[batch % POLICIES.len()];
        for api in APIS {
            for strategy in ALL {
                for bridge in [false, true] {
                    let mut got = vec![Vec::new(); ranges.len()];
                    visit(
                        pin,
                        api,
                        &mut buffers,
                        &ranges,
                        strategy,
                        |_, _| bridge,
                        |s, k, v| {
                            got[s].push((k.clone(), *v));
                            Ok(())
                        },
                    )?;
                    assert_eq!(got, want, "{api:?} {strategy:?} {bridge}");
                }
            }
        }
    }
    Ok(())
}

/// A callback error at every possible position: delivery stops at once, the
/// error is the callback's, and what was delivered is a prefix of every slot.
/// The session and the buffers serve the next batch as if nothing happened.
#[test]
fn callback_errors() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    let model: BTreeMap<u64, u64> = (0..300).map(|k| (k, k * 7)).collect();
    db.load_sorted(0, model.iter().map(|(k, v)| (*k, *v)))?;
    let ranges = [
        (10, 40),
        (30, 60),
        (61, 70),
        (30, 60),
        (200, 210),
        (5, 4),
        (0, 299),
    ];
    let want = expect(&model, &ranges);
    let total: usize = want.iter().map(Vec::len).sum();
    let mut buffers = Buffers::new()?;
    for (api, policy) in [
        (Api::Plain, POLICIES[0]),
        (Api::Cached, POLICIES[2]),
        (Api::Streaming, POLICIES[3]),
        (Api::Cached, POLICIES[1]),
    ] {
        let mut pin = db.read_session(policy)?;
        for strategy in ALL {
            for bridge in [false, true] {
                for stop in 0..=total {
                    let mut got = vec![Vec::new(); ranges.len()];
                    let mut calls = 0;
                    let result = visit(
                        &mut pin,
                        api,
                        &mut buffers,
                        &ranges,
                        strategy,
                        |h, l| bridge && h + 1 == *l,
                        |s, k, v| {
                            if calls == stop {
                                return Err(io::Error::other("stop"));
                            }
                            calls += 1;
                            got[s].push((*k, *v));
                            Ok(())
                        },
                    );
                    if stop == total {
                        result?;
                        assert_eq!(got, want, "{api:?}");
                    } else {
                        assert_eq!(result.unwrap_err().to_string(), "stop");
                        assert_eq!(calls, stop);
                        prefix_of(&got, &want);
                    }
                    assert_eq!(pin.range(&0, &3)?.len(), 4);
                }
            }
        }
    }
    Ok(())
}

/// The page file of a store, which is its largest file.
fn page_file(store: &Path) -> io::Result<PathBuf> {
    let mut files = Vec::new();
    for entry in std::fs::read_dir(store)? {
        let entry = entry?;
        files.push((entry.metadata()?.len(), entry.path()));
    }
    files.sort();
    Ok(files.pop().expect("a store has files").1)
}

/// Overwrite bytes of a file in place, so that open sessions see the change.
fn overwrite(path: &Path, at: u64, bytes: &[u8]) -> io::Result<()> {
    let mut file = OpenOptions::new().write(true).open(path)?;
    file.seek(SeekFrom::Start(at))?;
    file.write_all(bytes)?;
    file.sync_data()
}

/// A storage error in the middle, by whether the damaged page is in the
/// session's cache.
///
/// One spot of the page file is damaged at a time, and the same batch is
/// read in three sessions:
///
/// - `plain` caches nothing, so it fails exactly when the batch needs the
///   damaged page.
/// - `fresh` has a branch cache that is empty, so every page is still to be
///   read. It must agree with `plain`.
/// - `warm` has a branch cache that an earlier, undamaged pass of the same
///   batch filled. It may succeed where `plain` fails, and only there: then
///   the damaged page is a branch it holds, and it must deliver the whole
///   model from its copy. Where it fails, the page was not cached.
///
/// A session that fails delivered prefixes only, and no session ever
/// delivers a wrong row. After the repair, `warm` reads the batch in full
/// again. All three outcomes must occur, or the spots test nothing.
#[test]
fn read_errors_by_cached_and_unread_pages() -> io::Result<()> {
    let mut rng = Rng(5);
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    let model: BTreeMap<u64, u64> = (0..12_000).map(|k| (k, k ^ 0x55)).collect();
    db.load_sorted(0, model.iter().map(|(k, v)| (*k, *v)))?;
    let path = page_file(dir.path())?;
    let pristine = std::fs::read(&path)?;
    let ranges: Vec<(u64, u64)> = (0..30)
        .map(|_| {
            let a = rng.below(12_000);
            (a, a + rng.below(1000))
        })
        .collect();
    let want = expect(&model, &ranges);
    let mut buffers = Buffers::new()?;
    let read = |pin: &mut ReadSession<u64, u64, Postcard>,
                api: Api,
                strategy: RangeBatch,
                buffers: &mut Buffers| {
        let mut got = vec![Vec::new(); ranges.len()];
        let result = visit(
            pin,
            api,
            buffers,
            &ranges,
            strategy,
            |_, _| false,
            |s, k, v| {
                got[s].push((*k, *v));
                Ok(())
            },
        );
        match result {
            Ok(()) => {
                assert_eq!(
                    got, want,
                    "wrong rows without an error, {api:?} {strategy:?}"
                );
                true
            }
            Err(_) => {
                prefix_of(&got, &want);
                false
            }
        }
    };

    let mut warm = db.read_session(AMPLE)?;
    for strategy in ALL {
        assert!(read(&mut warm, Api::Cached, strategy, &mut buffers));
    }
    let held = warm.stats().pages;
    assert!(held > 1, "the warm session holds branches below the root");

    let (mut unread, mut shielded, mut exposed) = (0, 0, 0);
    // Spots over the whole file, and every 64 bytes of its end, where the
    // loader writes the branches.
    let len = pristine.len() as u64;
    let spots = (0..48)
        .map(|_| rng.below(len - 16))
        .chain((0..len.min(4096) / 64).map(|i| len - 16 - i * 64));
    for (round, at) in spots.enumerate() {
        let at_usize = at as usize;
        let damaged: Vec<u8> = pristine[at_usize..at_usize + 16]
            .iter()
            .map(|b| b ^ 0xa5)
            .collect();
        overwrite(&path, at, &damaged)?;
        let strategy = ALL[round % ALL.len()];
        let api = [Api::Cached, Api::Streaming][round % 2];
        // Opening a session reads the root, so damage there fails the open.
        let plain = db
            .read_session(CachePolicy::Disabled)
            .is_ok_and(|mut pin| read(&mut pin, Api::Plain, strategy, &mut buffers));
        let fresh = db
            .read_session(AMPLE)
            .is_ok_and(|mut pin| read(&mut pin, api, strategy, &mut buffers));
        let cached = read(&mut warm, api, strategy, &mut buffers);
        assert_eq!(fresh, plain, "an empty cache hides nothing, at {at}");
        match (plain, cached) {
            (true, true) => unread += 1,
            (false, true) => shielded += 1,
            (false, false) => exposed += 1,
            (true, false) => panic!("the cached read failed alone, at {at}"),
        }
        assert_eq!(warm.stats().pages, held, "a failed read admitted a page");
        overwrite(&path, at, &pristine[at_usize..at_usize + 16])?;
        assert!(read(&mut warm, api, strategy, &mut buffers), "after repair");
    }
    assert!(
        unread > 0 && shielded > 0 && exposed > 0,
        "unread {unread}, cached {shielded}, not cached {exposed}"
    );
    Ok(())
}
