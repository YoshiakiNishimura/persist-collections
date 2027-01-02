#![cfg(feature = "postcard")]
use persist_collections::{
    CachePolicy, CostEstimate, CostVector, DurableBPlusTree, Objective, PageEviction, Postcard,
    cache_capacity::{MemoryBudget, Plan, ResidentBytes, Sizing},
};
use std::io;

type Tree = DurableBPlusTree<u64, String, Postcard>;
fn sizing() -> Sizing<u64, String> {
    Sizing {
        key: |_| Some(0),
        value: |s| Some(s.capacity()),
    }
}

#[test]
fn independent_limits_and_switches_preserve_the_pin() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 8)?;
    let rows: Vec<_> = (0..200).map(|i| (i, format!("value-{i}"))).collect();
    db.load_sorted(0, rows.clone())?;
    let mut view = db.read_session(CachePolicy::Disabled)?;
    assert_eq!(view.cache_usage().resident, None);
    let all = CachePolicy::All {
        pages: 32,
        bytes: 4096,
    };
    let branches = CachePolicy::Branches {
        pages: 8,
        bytes: 1024,
    };
    for eviction in [PageEviction::Fifo, PageEviction::BranchPriority] {
        for budget in [0, 1, 512, 2048, usize::MAX] {
            for policy in [all, branches, CachePolicy::Disabled] {
                view.configure_cache(Plan { policy, eviction }, MemoryBudget(budget), sizing());
                assert_eq!(view.range_cached(&0, &200)?, rows);
                for (k, v) in rows.iter().rev() {
                    assert_eq!(view.get(k)?.as_ref(), Some(v));
                    let u = view.cache_usage();
                    assert!(u.resident.unwrap().0 <= budget);
                    assert_eq!(u.encoded.0, view.stats().bytes);
                    assert!(u.encoded.0 <= 4096);
                    if budget <= 1 || policy == CachePolicy::Disabled {
                        assert_eq!(view.stats().pages, 0);
                    }
                }
                assert_eq!(view.get(&200)?, None);
            }
        }
    }
    let budget = MemoryBudget(2048);
    let plan = |policy| Plan {
        policy,
        eviction: PageEviction::BranchPriority,
    };
    let cost = |bytes| CostEstimate {
        resources: CostVector {
            peak_memory_bytes: bytes,
            ..CostVector::default()
        },
        latency_units: 1,
    };
    view.configure_cache(plan(all), budget, sizing());
    for policy in [branches, all, branches, CachePolicy::Disabled, all] {
        let selected = view
            .adapt_cache(Objective::Cpu, &[(plan(policy), cost(0))])
            .unwrap();
        assert_eq!(selected, plan(policy));
        assert_eq!(view.cache_usage().resident, Some(ResidentBytes(0)));
        assert_eq!(view.range_cached(&0, &200)?, rows);
        let before = view.cache_usage();
        assert_eq!(before.budget, Some(budget));
        assert!(before.resident.unwrap().0 <= budget.0);
        assert!(
            view.adapt_cache(Objective::Cpu, &[(plan(all), cost(2049))])
                .is_err()
        );
        assert_eq!(view.cache_usage(), before);
    }
    Ok(())
}

#[test]
fn admission_uses_nested_capacity_and_bypasses_unknown_or_overflow() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 8)?;
    db.load_sorted(0, [(1, String::from("hello"))])?;
    let mut view = db.read_session(CachePolicy::Disabled)?;
    let plan = Plan {
        policy: CachePolicy::All {
            pages: 1,
            bytes: 1024,
        },
        eviction: PageEviction::Fifo,
    };
    view.configure_cache(plan, MemoryBudget(1024), sizing());
    assert_eq!(view.get(&1)?.as_deref(), Some("hello"));
    let used = view.cache_usage().resident.unwrap().0;
    assert!(used >= size_of::<(u64, String)>() + 5);
    for (n, expected) in [(used, 1), (used - 1, 0)] {
        view.configure_cache(plan, MemoryBudget(n), sizing());
        assert_eq!(view.get(&1)?.as_deref(), Some("hello"));
        assert_eq!(view.stats().pages, expected);
    }
    for value in [(|_: &String| None) as fn(&String) -> Option<usize>, |_| {
        Some(usize::MAX)
    }] {
        view.configure_cache(plan, MemoryBudget(usize::MAX), Sizing { value, ..sizing() });
        assert_eq!(view.get(&1)?.as_deref(), Some("hello"));
        assert_eq!(view.stats().pages, 0);
    }
    Ok(())
}

#[test]
fn controller_filters_estimates_and_waits_for_confirmation() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = Tree::open(dir.path(), 8)?;
    db.load_sorted(0, (0..4096).map(|i| (i, i.to_string())))?;
    let mut view = db.read_session(CachePolicy::Disabled)?;
    let plan = |policy| Plan {
        policy,
        eviction: PageEviction::Fifo,
    };
    let off = plan(CachePolicy::Disabled);
    let branches = plan(CachePolicy::Branches {
        pages: 16,
        bytes: 4096,
    });
    let all = plan(CachePolicy::All {
        pages: 128,
        bytes: 65536,
    });
    let cost = |work_units, peak_memory_bytes| CostEstimate {
        resources: CostVector {
            work_units,
            peak_memory_bytes,
            ..CostVector::default()
        },
        latency_units: 1,
    };
    let paths = [
        (off, cost(10, 0)),
        (branches, cost(5, 1)),
        (all, cost(1, 513)),
    ];
    view.configure_cache(off, MemoryBudget(512), sizing());
    assert_eq!(view.adapt_cache(Objective::Cpu, &paths).unwrap(), off);
    assert_eq!(view.adapt_cache(Objective::Cpu, &paths).unwrap(), branches);
    let mut scratch = persist_collections::ScanBuffers::dual(4096, 0)?;
    for i in 0..240 {
        let mut seen = Vec::new();
        view.try_visit_range_cached(&i, &(i + 8), &mut scratch, |k, v| {
            seen.push((k, v));
            Ok(())
        })?;
        assert_eq!(
            seen,
            (i..=i + 8).map(|k| (k, k.to_string())).collect::<Vec<_>>()
        );
        assert!(view.cache_usage().resident.unwrap().0 <= 512);
    }
    assert!(view.stats().evictions > 0);
    Ok(())
}
