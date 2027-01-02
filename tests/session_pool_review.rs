//! Independent checks of borrowed range scans and of the adaptive range
//! dispatcher against a model: every way to read on one session, failing
//! callbacks, damage under a pin, and estimates that are arbitrary or wrong.
//! Generated keys and values only.
#![cfg(all(feature = "postcard", feature = "checksum"))]
use persist_collections::{
    CachePolicy, Checked, DurableBPlusTree, MapChange, PageEviction, Postcard, RangeBatch,
    ReadSession, ScanBuffers,
    cache_capacity::{
        AdaptiveRanges, Evaluation, MemoryBudget, Plan, RangeCosts, RangeStrategy, Retention,
        Sizing,
    },
};
use std::{
    collections::BTreeMap,
    fs, io,
    io::{Seek, SeekFrom, Write},
    num::{NonZeroU64, NonZeroUsize},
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
type Format = Checked<Postcard>;
type Tree = DurableBPlusTree<u64, u64, Format>;
type Pin = ReadSession<u64, u64, Format>;
/// A pin with the rows it must see and the limits it was opened under.
struct Held {
    pin: Pin,
    model: BTreeMap<u64, u64>,
    pages: usize,
    bytes: usize,
    budget: Option<usize>,
}

fn want(m: &BTreeMap<u64, u64>, lo: u64, hi: u64) -> Vec<(u64, u64)> {
    if lo > hi {
        vec![]
    } else {
        m.range(lo..=hi).map(|(k, v)| (*k, *v)).collect()
    }
}
fn borrowed(
    pin: &mut Pin,
    b: &mut ScanBuffers<false>,
    lo: u64,
    hi: u64,
) -> io::Result<Vec<(u64, u64)>> {
    let mut out = vec![];
    pin.try_visit_range_borrowed(&lo, &hi, b, |k, v| {
        out.push((*k, *v));
        Ok(())
    })?;
    Ok(out)
}
fn range(rng: &mut Rng, span: u64) -> (u64, u64) {
    match rng.below(10) {
        0 => (0, u64::MAX),
        1 => {
            let a = rng.below(span);
            (a, a)
        }
        2 => {
            let a = rng.below(span);
            (a + 5, a)
        }
        3 => (span + 10, span + 500),
        _ => {
            let a = rng.below(span);
            (a, a + rng.below(600))
        }
    }
}
fn sizing() -> Sizing<u64, u64> {
    Sizing {
        key: |_| Some(0),
        value: |_| Some(0),
    }
}

/// Every way to read on one session, mixed, on pins of many generations,
/// under every kind of limit; the pool is shared by all of them.
#[test]
fn borrowed_scans_share_the_pool_with_every_other_read() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    let mut model: BTreeMap<u64, u64> = (0..20_000u64).map(|k| (k * 3, k)).collect();
    let mut generation = db.load_sorted(0, model.iter().map(|(k, v)| (*k, *v)))?;
    let mut rng = Rng(0x51ed);
    let mut buffers = ScanBuffers::<false>::dual(8 * 1024, 0)?;
    let big = (1usize << 20, 1usize << 26);
    let policies = [
        CachePolicy::Disabled,
        CachePolicy::Branches {
            pages: big.0,
            bytes: big.1,
        },
        CachePolicy::Branches {
            pages: 2,
            bytes: big.1,
        },
        CachePolicy::All {
            pages: big.0,
            bytes: big.1,
        },
        CachePolicy::All {
            pages: 3,
            bytes: big.1,
        },
        CachePolicy::All {
            pages: big.0,
            bytes: 300,
        },
        CachePolicy::All {
            pages: big.0,
            bytes: 20_000,
        },
    ];
    let mut pins: Vec<Held> = vec![];
    let (mut checks, mut hits_seen, mut evictions) = (0u64, 0u64, 0u64);
    for round in 0..14u64 {
        let policy = policies[round as usize % policies.len()];
        let (pages, bytes) = match policy {
            CachePolicy::Disabled => (0, 0),
            CachePolicy::Branches { pages, bytes } | CachePolicy::All { pages, bytes } => {
                (pages, bytes)
            }
        };
        let mut pin = db.read_session(policy)?;
        let mut budget = None;
        if round >= 7 {
            // The same policies again, under a budget of decoded bytes.
            let b = [0usize, 200, 4096, 1 << 22][round as usize % 4];
            let eviction = if round % 2 == 0 {
                PageEviction::Fifo
            } else {
                PageEviction::BranchPriority
            };
            pin.configure_cache(Plan { policy, eviction }, MemoryBudget(b), sizing());
            budget = Some(b);
        }
        pins.push(Held {
            pin,
            model: model.clone(),
            pages,
            bytes,
            budget,
        });
        let mut changes = vec![];
        for _ in 0..250 {
            let key = rng.below(60_000);
            if rng.below(3) == 0 {
                if model.remove(&key).is_some() {
                    changes.push(MapChange::Remove { key });
                }
            } else {
                model.insert(key, round * 11);
                changes.push(MapChange::Associate {
                    key,
                    value: round * 11,
                });
            }
        }
        generation = db.publish(generation, changes)?;
        if round % 5 == 4 {
            let _ = db.compact(generation);
            generation = db.generation();
        }
        for Held {
            pin,
            model: old,
            pages,
            bytes,
            budget,
        } in &mut pins
        {
            for _ in 0..12 {
                let (lo, hi) = range(&mut rng, 60_000);
                let expected = want(old, lo, hi);
                match rng.below(5) {
                    0 => assert_eq!(pin.get(&lo)?, old.get(&lo).copied()),
                    1 => {
                        let mut out = vec![];
                        pin.try_visit_range_cached(&lo, &hi, &mut buffers, |k, v| {
                            out.push((k, v));
                            Ok(())
                        })?;
                        assert_eq!(out, expected);
                    }
                    2 => {
                        let mut out = vec![];
                        pin.try_visit_ranges_cached(
                            &[(lo, hi)],
                            RangeBatch::Auto,
                            &mut buffers,
                            |_, k, v| {
                                out.push((*k, *v));
                                Ok(())
                            },
                        )?;
                        assert_eq!(out, expected);
                    }
                    _ => assert_eq!(
                        borrowed(pin, &mut buffers, lo, hi)?,
                        expected,
                        "round {round} {lo}..={hi}"
                    ),
                }
                let stats = pin.stats();
                assert!(
                    stats.pages <= *pages && stats.bytes <= *bytes,
                    "held {}/{} of {pages}/{bytes}",
                    stats.pages,
                    stats.bytes
                );
                if let Some(b) = budget {
                    assert!(pin.cache_usage().resident.unwrap().0 <= *b);
                }
                checks += 1;
            }
            hits_seen += pin.stats().hits;
            evictions += pin.stats().evictions;
        }
    }
    println!("{checks} reads agreed; hits {hits_seen}, evictions {evictions}");
    assert!(hits_seen > 0 && evictions > 0);
    Ok(())
}

/// A callback that fails at every position: a prefix, and a session that
/// reads right afterwards whatever it admitted on the way.
#[test]
fn borrowed_callback_errors() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    let model: BTreeMap<u64, u64> = (0..700u64).map(|k| (k, k * 9)).collect();
    db.load_sorted(0, model.iter().map(|(k, v)| (*k, *v)))?;
    let all = want(&model, 100, 500);
    let mut buffers = ScanBuffers::<false>::dual(4096, 0)?;
    for policy in [
        CachePolicy::Disabled,
        CachePolicy::Branches {
            pages: 64,
            bytes: 1 << 20,
        },
        CachePolicy::All {
            pages: 1 << 20,
            bytes: 1 << 20,
        },
        CachePolicy::All {
            pages: 2,
            bytes: 1 << 20,
        },
    ] {
        let mut pin = db.read_session(policy)?;
        for stop in 0..=all.len() {
            let mut got = vec![];
            let result = pin.try_visit_range_borrowed(&100, &500, &mut buffers, |k, v| {
                if got.len() == stop {
                    return Err(io::Error::other("stop"));
                }
                got.push((*k, *v));
                Ok(())
            });
            assert_eq!(result.is_err(), stop < all.len());
            assert_eq!(got, all[..stop.min(all.len())]);
        }
        assert_eq!(
            borrowed(&mut pin, &mut buffers, 0, u64::MAX)?,
            want(&model, 0, u64::MAX)
        );
    }
    Ok(())
}

/// Damage under a pin, with a checksum so that every damaged page fails to
/// decode. A warm session may answer from what it holds; it must never fail
/// where a session without a cache reads, and whatever it returns in full
/// is the model.
#[test]
fn borrowed_damage_by_held_and_unread_pages() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    let model: BTreeMap<u64, u64> = (0..3000u64).map(|k| (k * 2, k ^ 0x5a5a)).collect();
    db.load_sorted(0, model.iter().map(|(k, v)| (*k, *v)))?;
    let (lo, hi) = (1000, 3000);
    let all = want(&model, lo, hi);
    let mut buffers = ScanBuffers::<false>::dual(4096, 0)?;
    let path = dir.path().join("pages.0");
    let original = fs::read(&path)?;
    for (name, policy) in [
        (
            "all",
            CachePolicy::All {
                pages: 1 << 20,
                bytes: 1 << 24,
            },
        ),
        (
            "branches",
            CachePolicy::Branches {
                pages: 1 << 20,
                bytes: 1 << 24,
            },
        ),
        (
            "two pages",
            CachePolicy::All {
                pages: 2,
                bytes: 1 << 24,
            },
        ),
    ] {
        let mut warm = db.read_session(policy)?;
        assert_eq!(borrowed(&mut warm, &mut buffers, lo, hi)?, all);
        let held = warm.stats().pages;
        let (mut unread, mut shielded, mut exposed) = (0, 0, 0);
        let mut at = 0;
        while at + 8 <= original.len() {
            let mut file = fs::OpenOptions::new().write(true).open(&path)?;
            file.seek(SeekFrom::Start(at as u64))?;
            let mut bytes = original[at..at + 8].to_vec();
            bytes[2] ^= 0x10;
            file.write_all(&bytes)?;
            drop(file);
            let plain = db
                .read_session(CachePolicy::Disabled)
                .and_then(|mut pin| borrowed(&mut pin, &mut buffers, lo, hi));
            let with = borrowed(&mut warm, &mut buffers, lo, hi);
            match (&plain, &with) {
                (Ok(a), Ok(b)) => {
                    assert_eq!(a, &all);
                    assert_eq!(b, &all);
                    unread += 1;
                }
                (Err(_), Ok(b)) => {
                    assert_eq!(b, &all, "{name} at {at}: a held page gave other rows");
                    shielded += 1;
                }
                (Err(_), Err(_)) => exposed += 1,
                (Ok(_), Err(_)) => {
                    panic!("{name} at {at}: the warm session failed where no cache reads")
                }
            }
            let mut file = fs::OpenOptions::new().write(true).open(&path)?;
            file.seek(SeekFrom::Start(at as u64))?;
            file.write_all(&original[at..at + 8])?;
            drop(file);
            assert_eq!(
                borrowed(&mut warm, &mut buffers, lo, hi)?,
                all,
                "{name}: after repairing {at}"
            );
            at += 53;
        }
        println!(
            "{name}: held {held} pages; unread {unread}, shielded {shielded}, exposed {exposed}"
        );
    }
    Ok(())
}

/// The adaptive dispatcher with estimates that are arbitrary, extreme or
/// wrong, mass functions that lie, every budget, with and without
/// calibration: the rows are the model's, the budget holds, and all three
/// paths get chosen somewhere.
#[test]
fn adaptive_rows_do_not_depend_on_the_estimates() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    let model: BTreeMap<u64, u64> = (0..30_000u64).map(|k| (k * 2, k + 1)).collect();
    db.load_sorted(0, model.iter().map(|(k, v)| (*k, *v)))?;
    let mut rng = Rng(0xada9);
    let mut buffers = ScanBuffers::<false>::dual(8 * 1024, 0)?;
    let mut chosen = [0u64; 3];
    let (mut queries, mut failures) = (0u64, 0u64);
    let extremes = [0u64, 1, 50, 5_000, 1 << 40, u64::MAX];
    for trial in 0..240u64 {
        let budget = [0usize, 1, 300, 5_000, 70_000, 1 << 24][rng.below(6) as usize];
        let horizon = NonZeroUsize::new([1usize, 2, 8, 64][rng.below(4) as usize]).unwrap();
        let start = match rng.below(3) {
            0 => CachePolicy::Disabled,
            1 => CachePolicy::Branches {
                pages: 4,
                bytes: 1 << 20,
            },
            _ => CachePolicy::All {
                pages: 1 << 20,
                bytes: 1 << 24,
            },
        };
        let limits = match start {
            CachePolicy::Disabled => (usize::MAX, usize::MAX),
            CachePolicy::Branches { pages, bytes } | CachePolicy::All { pages, bytes } => {
                (pages, bytes)
            }
        };
        let mut auto = AdaptiveRanges::new(
            db.read_session(start)?,
            MemoryBudget(budget),
            sizing(),
            horizon,
        );
        if trial % 3 > 0 {
            auto = auto
                .with_calibration(NonZeroU64::new([1u64, 4, 1000][rng.below(3) as usize]).unwrap());
        }
        // Each way to keep pages and to count savings, alone and together.
        if trial % 4 >= 2 {
            auto = auto.with_retention(Retention::Keep);
        }
        if trial % 8 >= 4 {
            auto = auto.with_evaluation(Evaluation::Window);
        }
        if trial % 5 == 0 {
            auto = auto.with_shadow_descents(
                NonZeroUsize::new([1usize, 7, 4096][rng.below(3) as usize]).unwrap(),
            );
        }
        if trial % 3 == 2 {
            auto = auto.with_sample_interval(
                NonZeroUsize::new([1usize, 3, 8][rng.below(3) as usize]).unwrap(),
            );
        }
        // A few ranges that come again, among new ones.
        let favourites: Vec<(u64, u64)> = (0..3).map(|_| range(&mut rng, 60_000)).collect();
        let fixed = RangeCosts {
            descent_ns: extremes[rng.below(6) as usize],
            decode_ns: extremes[rng.below(6) as usize],
            branch_probe_ns: extremes[rng.below(6) as usize],
            full_probe_ns: extremes[rng.below(6) as usize],
            branch_fill_ns: extremes[rng.below(6) as usize],
            full_fill_ns: extremes[rng.below(6) as usize],
            branch_bytes: extremes[rng.below(6) as usize],
            full_bytes: extremes[rng.below(6) as usize],
        };
        let sane = RangeCosts {
            descent_ns: 100,
            decode_ns: 1000,
            branch_probe_ns: 10,
            full_probe_ns: 200,
            branch_fill_ns: 50,
            full_fill_ns: 1500,
            branch_bytes: 1024,
            full_bytes: 65536,
        };
        let kind = rng.below(4);
        for q in 0..40u64 {
            let (lo, hi) = if rng.below(3) > 0 {
                favourites[rng.below(3) as usize]
            } else {
                range(&mut rng, 60_000)
            };
            let costs = match kind {
                0 => sane,
                1 => fixed,
                _ => RangeCosts {
                    decode_ns: rng.next() >> rng.below(64),
                    full_bytes: rng.next() >> rng.below(64),
                    descent_ns: rng.next() >> rng.below(64),
                    ..fixed
                },
            };
            let lie = rng.below(5);
            let mass = move |a: &u64, b: &u64| match lie {
                0 => 0,
                1 => u64::MAX,
                2 => 1,
                _ => b.saturating_sub(*a).saturating_add(1),
            };
            let expected = want(&model, lo, hi);
            let fail_at = (q % 9 == 8 && !expected.is_empty())
                .then(|| rng.below(expected.len() as u64) as usize);
            let mut got = vec![];
            let result = auto.try_visit(&lo, &hi, &mut buffers, costs, mass, |k, v| {
                if Some(got.len()) == fail_at {
                    return Err(io::Error::other("stop"));
                }
                got.push((*k, *v));
                Ok(())
            });
            match (result, fail_at) {
                (Ok(decision), None) => {
                    assert_eq!(
                        got, expected,
                        "trial {trial} query {q} {lo}..={hi} by {:?}",
                        decision.strategy
                    );
                    chosen[match decision.strategy {
                        RangeStrategy::Buffered => 0,
                        RangeStrategy::Branches => 1,
                        RangeStrategy::Leaves => 2,
                    }] += 1;
                }
                (Err(_), Some(stop)) => {
                    assert_eq!(got, expected[..stop]);
                    failures += 1;
                }
                (other, stop) => panic!(
                    "trial {trial}: {:?} with a failure planned at {stop:?}",
                    other.map(|d| d.strategy)
                ),
            }
            assert!(
                auto.session().cache_usage().resident.unwrap().0 <= budget,
                "trial {trial}: budget {budget}"
            );
            let held = auto.session().stats();
            assert!(
                held.pages <= limits.0 && held.bytes <= limits.1,
                "trial {trial}: {held:?}"
            );
            queries += 1;
        }
        // The session comes back usable.
        let mut pin = auto.into_session();
        assert_eq!(
            borrowed(&mut pin, &mut buffers, 0, u64::MAX)?,
            want(&model, 0, u64::MAX)
        );
    }
    println!(
        "{queries} queries, {failures} with a failing callback; chosen buffered/branches/leaves {chosen:?}"
    );
    assert!(chosen.iter().all(|&n| n > 0));
    Ok(())
}

/// A pool kept across changes of path: costs that force every order of
/// the three paths, under page, encoded and decoded limits of every size.
/// Whatever is retained, released or evicted, the rows are the model's,
/// no limit is passed, and the session handed back reads by every method.
#[test]
fn a_retained_pool_serves_every_path_within_its_limits() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 1)?;
    let model: BTreeMap<u64, u64> = (0..30_000u64).map(|k| (k * 2, k + 7)).collect();
    db.load_sorted(0, model.iter().map(|(k, v)| (*k, *v)))?;
    let mut rng = Rng(0x6b65_6570);
    let mut buffers = ScanBuffers::<false>::dual(8 * 1024, 0)?;
    // Each makes one path the cheapest whatever the history holds.
    let force = |path: u64| RangeCosts {
        descent_ns: if path == 1 { 1 << 30 } else { 0 },
        decode_ns: if path == 2 { 1 << 30 } else { 0 },
        branch_probe_ns: if path == 1 { 0 } else { 1 << 40 },
        full_probe_ns: if path == 2 { 0 } else { 1 << 41 },
        branch_fill_ns: 0,
        full_fill_ns: 0,
        branch_bytes: 0,
        full_bytes: 0,
    };
    let (mut switches, mut kept_hits, mut released) = (0u64, 0u64, 0u64);
    let mut chosen = [0u64; 3];
    for trial in 0..120u64 {
        let budget = [0usize, 300, 5_000, 70_000, 1 << 24][rng.below(5) as usize];
        let limits = [
            (usize::MAX, usize::MAX),
            (3, 1 << 20),
            (64, 2_000),
            (1 << 20, 1 << 24),
        ][rng.below(4) as usize];
        let start = if limits.0 == usize::MAX {
            CachePolicy::Disabled
        } else {
            CachePolicy::All {
                pages: limits.0,
                bytes: limits.1,
            }
        };
        let horizon = NonZeroUsize::new([1usize, 3, 16][rng.below(3) as usize]).unwrap();
        let mut auto = AdaptiveRanges::new(
            db.read_session(start)?,
            MemoryBudget(budget),
            sizing(),
            horizon,
        )
        .with_retention(Retention::Keep);
        if trial % 2 == 0 {
            auto = auto.with_evaluation(Evaluation::Window);
        }
        if trial % 3 == 0 {
            auto = auto.with_calibration(NonZeroU64::new(2).unwrap());
        }
        let favourites: Vec<(u64, u64)> = (0..4).map(|_| range(&mut rng, 60_000)).collect();
        let mut last = RangeStrategy::Buffered;
        let mut path = 0;
        for q in 0..60u64 {
            if rng.below(4) == 0 {
                path = rng.below(3);
            }
            let (lo, hi) = if rng.below(4) > 0 {
                favourites[rng.below(4) as usize]
            } else {
                range(&mut rng, 60_000)
            };
            let before = auto.session().stats();
            let held = auto.session().cache_usage().resident.unwrap().0;
            let mut got = vec![];
            let decision = auto.try_visit(
                &lo,
                &hi,
                &mut buffers,
                force(path),
                |a, b| b.saturating_sub(*a).saturating_add(1),
                |k, v| {
                    got.push((*k, *v));
                    Ok(())
                },
            )?;
            assert_eq!(
                got,
                want(&model, lo, hi),
                "trial {trial} query {q} by {:?}",
                decision.strategy
            );
            let after = auto.session().stats();
            assert!(
                after.pages <= limits.0 && after.bytes <= limits.1,
                "trial {trial}: {after:?}"
            );
            let resident = auto.session().cache_usage().resident.unwrap().0;
            assert!(resident <= budget, "trial {trial}: {resident} of {budget}");
            if decision.strategy != last {
                switches += 1;
                // A change of path alone never empties the pool.
                if held > 0 && auto.retained() != RangeStrategy::Buffered {
                    kept_hits += after.hits - before.hits;
                }
            }
            released += u64::from(held > 0 && resident == 0 && after.evictions == before.evictions);
            last = decision.strategy;
            chosen[decision.strategy as usize] += 1;
        }
        let mut pin = auto.into_session();
        let (lo, hi) = favourites[0];
        assert_eq!(pin.get(&lo)?, model.get(&lo).copied());
        let mut out = vec![];
        pin.try_visit_range_cached(&lo, &hi, &mut buffers, |k, v| {
            out.push((k, v));
            Ok(())
        })?;
        assert_eq!(out, want(&model, lo, hi));
        assert_eq!(
            borrowed(&mut pin, &mut buffers, 0, u64::MAX)?,
            want(&model, 0, u64::MAX)
        );
        let stats = pin.stats();
        assert!(stats.pages <= limits.0 && stats.bytes <= limits.1);
        assert!(pin.cache_usage().resident.unwrap().0 <= budget);
    }
    println!(
        "{switches} changes of path, {kept_hits} hits on the scan that changed, {released} pools given back; chosen {chosen:?}"
    );
    assert!(chosen.iter().all(|&n| n > 0));
    assert!(switches > 0 && kept_hits > 0 && released > 0);
    Ok(())
}
