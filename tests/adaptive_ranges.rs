#![cfg(feature = "postcard")]
use persist_collections::{
    CachePolicy, DurableBPlusTree, PageEviction, Postcard, ScanBuffers,
    cache_capacity::{AdaptiveRanges, MemoryBudget, Plan, RangeCosts, RangeStrategy, Sizing},
};
use std::{io, num::NonZeroUsize, time::Instant};

fn costs() -> RangeCosts {
    RangeCosts {
        descent_ns: 100,
        decode_ns: 1000,
        branch_probe_ns: 10,
        full_probe_ns: 200,
        branch_fill_ns: 50,
        full_fill_ns: 1500,
        branch_bytes: 1024,
        full_bytes: 65536,
    }
}
fn mass(a: &u64, b: &u64) -> u64 {
    b.saturating_sub(*a).saturating_add(1)
}
fn sizing() -> Sizing<u64, u64> {
    Sizing {
        key: |_| Some(0),
        value: |_| Some(0),
    }
}

#[test]
fn history_costs_budget_and_stale_estimates() -> io::Result<()> {
    use RangeStrategy::{Branches, Buffered, Leaves};
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    db.load_sorted(0, (0..4096).map(|v| (v, v)))?;
    let mut scratch = ScanBuffers::dual(4096, 0)?;
    for (budget, decode, want) in [
        (0, 1000, Buffered),
        (1024, 1000, Branches),
        (65536, 0, Branches),
        (65536, 1000, Leaves),
    ] {
        let mut auto = AdaptiveRanges::new(
            db.read_session(CachePolicy::Disabled)?,
            MemoryBudget(budget),
            sizing(),
            NonZeroUsize::new(4).unwrap(),
        );
        let c = RangeCosts {
            decode_ns: decode,
            ..costs()
        };
        let mut run = |lo, hi, est: fn(&u64, &u64) -> u64| {
            let mut got = Vec::new();
            let decision = auto.try_visit(&lo, &hi, &mut scratch, c, est, |k, v| {
                got.push((*k, *v));
                Ok(())
            })?;
            assert!(got.into_iter().eq((lo..=hi).map(|i| (i, i))));
            assert!(auto.session().cache_usage().resident.unwrap().0 <= budget);
            Ok::<_, io::Error>(decision)
        };
        assert_eq!(run(0, 255, mass)?.strategy, Buffered);
        let partial = run(128, 383, mass)?;
        assert_eq!(partial.repeats, 1);
        assert_eq!(partial.latency_ns[2], 1700 + decode / 2);
        for _ in 0..6 {
            run(128, 383, mass)?;
        }
        assert_eq!(run(128, 383, mass)?.strategy, want);
        for i in 1..=4 {
            run(i * 512, i * 512 + 255, mass)?;
        }
        assert_eq!(run(3000, 3010, mass)?.strategy, Buffered);
        for _ in 0..6 {
            run(0, 255, |_, _| 0)?;
        }
        assert_eq!(run(0, 255, |_, _| 0)?.strategy, Buffered);
        for _ in 0..6 {
            run(0, 255, mass)?;
        }
        assert_eq!(run(0, 255, mass)?.strategy, want);
    }
    Ok(())
}

#[test]
fn failed_callbacks_do_not_train_or_change_the_pin() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    db.load_sorted(0, (0..128).map(|i| (i, i)))?;
    let mut auto = AdaptiveRanges::new(
        db.read_session(CachePolicy::Disabled)?,
        MemoryBudget(65536),
        sizing(),
        NonZeroUsize::new(8).unwrap(),
    );
    let mut scratch = ScanBuffers::dual(512, 0)?;
    let mut tx = db.begin_write();
    tx.remove(4);
    tx.commit()?;
    for i in 0..8 {
        let err = auto.try_visit(&0, &127, &mut scratch, costs(), mass, |_, _| {
            Err(io::Error::other("stop"))
        });
        assert!(err.is_err());
        let mut seen = 0;
        let d = auto.try_visit(&0, &127, &mut scratch, costs(), mass, |k, v| {
            assert_eq!((*k, *v), (seen, seen));
            seen += 1;
            Ok(())
        })?;
        assert_eq!(d.observations, i);
        assert_eq!(seen, 128);
    }
    Ok(())
}

#[test]
#[ignore = "release comparison, generated keys"]
fn compare_scans() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<String, u64, Postcard>::open(dir.path(), 1)?;
    let key = |i: u64| format!("{i:016}");
    db.load_sorted(0, (0..65536).map(|i| (key(i), i)))?;
    let shape = || Sizing {
        key: |s: &String| Some(s.capacity()),
        value: |_: &u64| Some(0),
    };
    let estimate =
        |a: &String, b: &String| b.parse::<u64>().unwrap() - a.parse::<u64>().unwrap() + 1;
    for (case, budget) in [
        ("disjoint", 524288),
        ("repeat", 524288),
        ("half", 524288),
        ("tight", 65536),
        ("phases", 524288),
    ] {
        let queries: Vec<_> = (0..48)
            .map(|i| {
                let start = match case {
                    "disjoint" => (i % 16) * 4096,
                    "half" => (i % 2) * 2048,
                    "phases" if (16..32).contains(&i) => ((i % 15) + 1) * 4096,
                    _ => 0,
                };
                (start, key(start), key(start + 4095))
            })
            .collect();
        // Per 4096-row scan. See the calibration and assumptions in pinned-scans.
        let c = RangeCosts {
            descent_ns: 2000,
            decode_ns: 84000,
            branch_probe_ns: 200,
            full_probe_ns: 12000,
            branch_fill_ns: 2000,
            full_fill_ns: 100000,
            branch_bytes: 2400,
            full_bytes: 219200,
        };
        for turn in 0..12 {
            for offset in 0..4 {
                let mode = (turn + offset) % 4;
                let session = db.read_session(CachePolicy::Disabled)?;
                let mut scratch = ScanBuffers::dual(16384, 0)?;
                let mut hits = [0; 3];
                let mut sum = 0;
                let mut check = |v: u64| {
                    assert_eq!(
                        v,
                        sum % 4096 + queries[usize::try_from(sum / 4096).unwrap()].0
                    );
                    sum += 1;
                    Ok(())
                };
                let now = Instant::now();
                if mode == 3 {
                    let mut auto = AdaptiveRanges::new(
                        session,
                        MemoryBudget(budget),
                        shape(),
                        NonZeroUsize::new(8).unwrap(),
                    );
                    for (_, lo, hi) in &queries {
                        let path = auto
                            .try_visit(lo, hi, &mut scratch, c, estimate, |_, v| check(*v))?
                            .strategy;
                        hits[match path {
                            RangeStrategy::Buffered => 0,
                            RangeStrategy::Branches => 1,
                            RangeStrategy::Leaves => 2,
                        }] += 1;
                    }
                } else {
                    let mut view = session;
                    let pages = usize::MAX;
                    let bytes = usize::MAX;
                    let policy = match mode {
                        0 => CachePolicy::Disabled,
                        1 => CachePolicy::Branches { pages, bytes },
                        _ => CachePolicy::All { pages, bytes },
                    };
                    view.configure_cache(
                        Plan {
                            policy,
                            eviction: PageEviction::BranchPriority,
                        },
                        MemoryBudget(budget),
                        shape(),
                    );
                    for (_, lo, hi) in &queries {
                        match mode {
                            0 => view
                                .try_visit_range_buffered(lo, hi, &mut scratch, |_, v| check(v))?,
                            1 => {
                                view.try_visit_range_cached(lo, hi, &mut scratch, |_, v| check(v))?
                            }
                            _ => view
                                .try_visit_range_borrowed(lo, hi, &mut scratch, |_, v| check(*v))?,
                        }
                    }
                }
                let us = now.elapsed().as_micros();
                assert_eq!(sum, 48 * 4096);
                println!("batch {case} {mode} {us} {hits:?}");
            }
        }
    }
    Ok(())
}

#[test]
fn underestimated_working_set_cannot_relax_caps() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    db.load_sorted(0, (0..512).map(|v| (v, v)))?;
    let mut auto = AdaptiveRanges::new(
        db.read_session(CachePolicy::All {
            pages: 2,
            bytes: 128,
        })?,
        MemoryBudget(512),
        sizing(),
        NonZeroUsize::new(4).unwrap(),
    );
    let mut scratch = ScanBuffers::dual(1024, 0)?;
    let c = RangeCosts {
        branch_bytes: 1,
        full_bytes: 1,
        ..costs()
    };
    let mut reused = false;
    for _ in 0..10 {
        let mut count = 0;
        let d = auto.try_visit(&0, &u64::MAX, &mut scratch, c, mass, |k, v| {
            assert_eq!((*k, *v), (count, count));
            count += 1;
            Ok(())
        })?;
        assert_eq!(count, 512);
        reused |= d.strategy == RangeStrategy::Leaves;
        let s = auto.session().stats();
        assert!(s.bytes <= 128 && s.pages <= 2);
        assert!(auto.session().cache_usage().resident.unwrap().0 <= 512);
    }
    assert!(reused);
    let empty = auto.try_visit(&5, &2, &mut scratch, c, mass, |_, _| {
        Err(io::Error::other("empty"))
    })?;
    assert_eq!(empty.repeats, 0);
    Ok(())
}
