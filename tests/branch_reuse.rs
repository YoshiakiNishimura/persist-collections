#![cfg(feature = "postcard")]
use persist_collections::{
    CachePolicy, DurableBPlusTree, PageEviction, Postcard, ScanBuffers,
    cache_capacity::{MemoryBudget, Plan, Sizing},
};
use std::{io, time::Instant};

#[test]
#[ignore = "release benchmark on generated data"]
fn branch_reuse() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    const N: u64 = 65536;
    let mut tree = DurableBPlusTree::<String, u64, Postcard>::open(dir.path(), 16)?;
    let key = |i| format!("catalog/items/{i:016}");
    tree.load_sorted(0, (0..N).map(|i| (key(i), i)))?;
    let policy = CachePolicy::Branches {
        pages: usize::MAX,
        bytes: usize::MAX,
    };
    for width in [1, 16, 256] {
        let queries: Vec<_> = (0..2048u64)
            .map(|i| {
                let start = i * 7919 % (N - width + 1);
                (key(start), key(start + width - 1), start)
            })
            .collect();
        for budget in [None, Some(4096), Some(4 * 1024 * 1024)] {
            let mut view = tree.read_session(policy)?;
            if let Some(n) = budget {
                view.configure_cache(
                    Plan {
                        policy,
                        eviction: PageEviction::Fifo,
                    },
                    MemoryBudget(n),
                    Sizing {
                        key: |s| Some(s.capacity()),
                        value: |_| Some(0),
                    },
                );
            }
            let mut buffers = ScanBuffers::dual(4096, 0)?;
            let mut times = Vec::new();
            for round in 0..10 {
                let now = Instant::now();
                for (a, b, start) in &queries {
                    let mut next = *start;
                    view.try_visit_range_cached(a, b, &mut buffers, |_, v| {
                        assert_eq!(v, next);
                        next += 1;
                        Ok(())
                    })?;
                    assert_eq!(next, *start + width);
                }
                if round > 0 {
                    times.push(now.elapsed().as_micros());
                }
            }
            times.sort_unstable();
            println!(
                "width={width} budget={budget:?} us={} {:?} {:?}",
                times[4],
                view.scan_cache_stats(),
                view.cache_usage()
            );
        }
    }
    Ok(())
}

#[test]
fn warm_singleton_clones_one_link_per_hit() -> io::Result<()> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static CLONES: AtomicUsize = AtomicUsize::new(0);
    #[derive(PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
    struct Key(u64);
    impl Clone for Key {
        fn clone(&self) -> Self {
            CLONES.fetch_add(1, Ordering::Relaxed);
            Self(self.0)
        }
    }
    let dir = tempfile::tempdir()?;
    let mut tree = DurableBPlusTree::<Key, u64, Postcard>::open(dir.path(), 16)?;
    tree.load_sorted(0, (1..4097).map(|v| (Key(v), v)))?;
    let mut view = tree.read_session(CachePolicy::Disabled)?;
    view.configure_cache(
        Plan {
            policy: CachePolicy::Branches {
                pages: 128,
                bytes: 65536,
            },
            eviction: PageEviction::Fifo,
        },
        MemoryBudget(65536),
        Sizing {
            key: |_| Some(0),
            value: |_| Some(0),
        },
    );
    let mut scratch = ScanBuffers::dual(4096, 0)?;
    for k in [1, 16, 17, 128, 2048, 4096] {
        view.try_visit_range_cached(&Key(k), &Key(k), &mut scratch, |_, _| Ok(()))?;
        let before = view.scan_cache_stats();
        CLONES.store(0, Ordering::Relaxed);
        let mut values = Vec::new();
        view.try_visit_range_cached(&Key(k), &Key(k), &mut scratch, |_, v| {
            values.push(v);
            Ok(())
        })?;
        let after = view.scan_cache_stats();
        assert_eq!(values, [k]);
        assert_eq!(before.misses, after.misses);
        assert!(after.hits > before.hits);
        // One root link, then one link per cached branch.
        assert_eq!(
            u64::try_from(CLONES.load(Ordering::Relaxed)).unwrap(),
            1 + after.hits - before.hits
        );
    }
    Ok(())
}
