#![cfg(feature = "postcard")]
use persist_collections::{
    CachePolicy, DurableBPlusTree, PageEviction, Postcard, ScanBuffers, SnapshotFormat,
    cache_capacity::{MemoryBudget, Plan, Sizing},
};
use serde::{Serialize, de::DeserializeOwned};
use std::{
    cell::Cell,
    io,
    time::{Duration, Instant},
};

struct Profile;
thread_local! {static LEAVES:Cell<(usize,Duration)>=const{Cell::new((0,Duration::ZERO))};}
impl SnapshotFormat for Profile {
    fn decode_slice<T: DeserializeOwned>(bytes: &[u8]) -> io::Result<T> {
        // Only sampled during the walk: Postcard v1 and Page::Leaf tag.
        if !bytes.starts_with(b"PCSN\x01\x00") {
            return Postcard::decode_slice(bytes);
        }
        let t = Instant::now();
        let page = Postcard::decode_slice(bytes)?;
        let elapsed = t.elapsed();
        LEAVES.with(|c| {
            let (n, d) = c.get();
            c.set((n + 1, d + elapsed));
        });
        Ok(page)
    }
    fn decode<T: DeserializeOwned>(reader: impl io::Read) -> io::Result<T> {
        Postcard::decode(reader)
    }
    fn encode<T: Serialize + ?Sized>(writer: impl io::Write, value: &T) -> io::Result<()> {
        Postcard::encode(writer, value)
    }
}

fn calls() -> u64 {
    #[cfg(target_os = "linux")]
    {
        use io::Read;
        let mut buf = [0; 1024];
        let n = std::fs::File::open("/proc/self/io")
            .unwrap()
            .read(&mut buf)
            .unwrap();
        std::str::from_utf8(&buf[..n])
            .unwrap()
            .lines()
            .find_map(|line| line.strip_prefix("syscr: "))
            .unwrap()
            .parse()
            .unwrap()
    }
    #[cfg(not(target_os = "linux"))]
    0
}

fn exercise<F: SnapshotFormat>(dir: &std::path::Path, profile: bool) -> io::Result<()> {
    let tree = DurableBPlusTree::<String, u64, F>::open(dir, 1)?;
    let branches = CachePolicy::Branches {
        pages: usize::MAX,
        bytes: usize::MAX,
    };
    let all = CachePolicy::All {
        pages: usize::MAX,
        bytes: usize::MAX,
    };
    let large = 8 * 1024 * 1024;
    for width in [4096u64, 65536] {
        let start = format!("{:016}", 0);
        let end = format!("{:016}", width - 1);
        for (name, policy, budget, window, borrow) in [
            ("no-window", branches, large, 0, false),
            ("buffered", branches, large, 16384, false),
            ("borrow-branches", branches, large, 16384, true),
            ("borrow-small", all, 65536, 16384, true),
            ("borrow-fit", all, large, 16384, true),
        ] {
            let mut session = tree.read_session(CachePolicy::Disabled)?;
            session.configure_cache(
                Plan {
                    policy,
                    eviction: PageEviction::BranchPriority,
                },
                MemoryBudget(budget),
                Sizing {
                    key: |k| Some(k.capacity()),
                    value: |_| Some(0),
                },
            );
            let mut scratch = ScanBuffers::dual(window, 0)?;
            let mut times = Vec::new();
            for turn in 0..=11 {
                let mut expected = 0;
                let mut verify = |v| {
                    assert_eq!(expected, v);
                    expected += 1;
                    Ok(())
                };
                LEAVES.with(|c| c.set((0, Duration::ZERO)));
                let before = if profile { calls() } else { 0 };
                let now = Instant::now();
                if borrow {
                    session
                        .try_visit_range_borrowed(&start, &end, &mut scratch, |_, v| verify(*v))?;
                } else {
                    session.try_visit_range_cached(&start, &end, &mut scratch, |_, v| verify(v))?;
                }
                let elapsed = now.elapsed();
                assert_eq!(expected, width);
                let reads = if profile {
                    calls().saturating_sub(before + 1)
                } else {
                    0
                };
                let (n, d) = LEAVES.with(Cell::get);
                let usage = session.cache_usage().resident.unwrap().0;
                assert!(usage <= budget);
                if turn == 0 {
                    println!(
                        "first {profile} {width} {name} {} {reads} {n} {usage}",
                        elapsed.as_nanos()
                    );
                } else {
                    times.push((elapsed, reads, n, d));
                }
            }
            times.sort_unstable();
            let (elapsed, reads, n, d) = times[5];
            println!(
                "warm {profile} {width} {name} {} {reads} {n} {}",
                elapsed.as_nanos(),
                d.as_nanos()
            );
        }
    }
    Ok(())
}

#[test]
#[ignore = "release measurement on generated data"]
fn leaf_reuse() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut tree = DurableBPlusTree::<String, u64, Postcard>::open(dir.path(), 1)?;
    tree.load_sorted(0, (0..65536).map(|v| (format!("{v:016}"), v)))?;
    drop(tree);
    exercise::<Postcard>(dir.path(), false)?;
    exercise::<Profile>(dir.path(), true)
}

#[test]
fn borrowed_ranges_survive_eviction_and_switches() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut tree = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    let rows: Vec<_> = (1..=1024).map(|i| (i * 2, i)).collect();
    tree.load_sorted(0, rows.clone())?;
    let mut view = tree.read_session(CachePolicy::Disabled)?;
    let mut scratch = ScanBuffers::dual(257, 129)?;
    let mut write = tree.begin_write();
    write.put(2, 999);
    write.remove(4);
    write.commit()?;
    for policy in [
        CachePolicy::Disabled,
        CachePolicy::Branches {
            pages: 12,
            bytes: 4096,
        },
        CachePolicy::All {
            pages: 256,
            bytes: 65536,
        },
    ] {
        for eviction in [PageEviction::BranchPriority, PageEviction::Fifo] {
            for n in [0, 512, 65536] {
                view.configure_cache(
                    Plan { policy, eviction },
                    MemoryBudget(n),
                    Sizing {
                        key: |_| Some(0),
                        value: |_| Some(0),
                    },
                );
                for (lo, hi) in [
                    (0, u64::MAX),
                    (3, 2047),
                    (7, 7),
                    (0, 1),
                    (32, 32),
                    (0, 32),
                    (34, 65),
                    (44, 4),
                    (2048, u64::MAX),
                    (0, u64::MAX),
                ] {
                    let mut got = Vec::new();
                    view.try_visit_range_borrowed(&lo, &hi, &mut scratch, |k, v| {
                        got.push((*k, *v));
                        Ok(())
                    })?;
                    assert!(
                        got.into_iter()
                            .eq(rows.iter().copied().filter(|(k, _)| lo <= *k && *k <= hi))
                    );
                    assert!(view.cache_usage().resident.unwrap().0 <= n);
                }
                assert_eq!(view.get(&2)?, Some(1));
            }
        }
    }
    Ok(())
}

#[test]
fn hits_skip_decode_and_failed_leaf_is_retryable() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut tree = DurableBPlusTree::<u64, u64, Profile>::open(dir.path(), 1)?;
    tree.load_sorted(0, (1..=512).map(|i| (i, i)))?;
    let mut view = tree.read_session(CachePolicy::All {
        pages: 128,
        bytes: 65536,
    })?;
    let mut scratch = ScanBuffers::streaming(16384, 0)?;
    let mut seen = Vec::new();
    assert!(
        view.try_visit_range_borrowed(&0, &512, &mut scratch, |_, v| {
            if *v == 33 {
                return Err(io::Error::other("stop"));
            }
            seen.push(*v);
            Ok(())
        })
        .is_err()
    );
    assert!(seen.into_iter().eq(1..33));
    for pass in 0..2 {
        LEAVES.with(|c| c.set((0, Duration::ZERO)));
        let mut n = 0;
        view.try_visit_range_borrowed(&0, &512, &mut scratch, |k, v| {
            n += 1;
            assert_eq!((*k, *v), (n, n));
            Ok(())
        })?;
        assert_eq!(n, 512);
        let leaves = LEAVES.with(Cell::get).0;
        if pass == 0 {
            assert_eq!(leaves, 30);
        } else {
            assert_eq!(leaves, 0);
        }
    }
    Ok(())
}

#[test]
fn cached_rows_remain_pinned_and_missing_pages_fail_closed() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut tree = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    tree.load_sorted(0, (0..4096).map(|v| (v, v)))?;
    let mut view = tree.read_session(CachePolicy::All {
        pages: 128,
        bytes: 65536,
    })?;
    let mut scratch = ScanBuffers::dual(16384, 0)?;
    view.try_visit_range_borrowed(&0, &31, &mut scratch, |_, _| Ok(()))?;
    // Only the generated fixture's page file contains thousands of records.
    let page_file = std::fs::read_dir(dir.path())?
        .collect::<io::Result<Vec<_>>>()?
        .into_iter()
        .max_by_key(|e| e.metadata().unwrap().len())
        .unwrap()
        .path();
    let original = std::fs::read(&page_file)?;
    std::fs::write(&page_file, [])?;
    let mut seen = Vec::new();
    let result = view.try_visit_range_borrowed(&0, &63, &mut scratch, |_, v| {
        seen.push(*v);
        Ok(())
    });
    assert!(result.is_err());
    assert!(seen.into_iter().eq(0..32));
    std::fs::write(&page_file, original)?;
    let mut seen = Vec::new();
    view.try_visit_range_borrowed(&0, &63, &mut scratch, |_, v| {
        seen.push(*v);
        Ok(())
    })?;
    assert!(seen.into_iter().eq(0..64));
    Ok(())
}
