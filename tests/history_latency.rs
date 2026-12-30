#![cfg(feature = "postcard")]

use persist_collections::{
    CachePolicy, ConcurrencyControl::VersionHistory, DurableBPlusTree, Postcard,
};
use std::{io, time::Instant};

#[test]
#[ignore = "manual release-mode MVCC measurement"]
fn history_validation_latency() -> io::Result<()> {
    const ROWS: u64 = 8192;
    const REPEATS: usize = 25;
    let dir = tempfile::tempdir()?;
    let open = || DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1);
    let mut writer = open()?;
    let mut readers = (0..2 * (REPEATS + 1))
        .map(|_| open())
        .collect::<io::Result<Vec<_>>>()?;
    let mut transactions = Vec::new();
    for (i, reader) in readers.iter_mut().enumerate() {
        let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        if i % 2 == 0 {
            assert_eq!(tx.get(&(ROWS / 2))?, None);
        } else {
            assert!(tx.range(&0, &(ROWS - 1))?.is_empty());
        }
        transactions.push(tx);
    }
    writer.load_sorted(0, (0..ROWS).map(|k| (k, k * 31 + 7)))?;
    let mut times = [Vec::new(), Vec::new()];
    for (i, tx) in transactions.into_iter().enumerate() {
        let start = Instant::now();
        let result = tx.commit();
        let elapsed = start.elapsed();
        assert_eq!(result.unwrap_err().kind(), io::ErrorKind::WouldBlock);
        if i >= 2 {
            times[i % 2].push(elapsed);
        }
    }
    for (case, mut samples) in ["point", "range"].into_iter().zip(times) {
        samples.sort_unstable();
        println!(
            "history {case} median_ns={}",
            samples[REPEATS / 2].as_nanos()
        );
    }
    Ok(())
}

#[test]
#[ignore = "four-writer MVCC throughput benchmark"]
fn contended_key_range() -> io::Result<()> {
    use persist_collections::ConcurrencyControl::KeyRange;
    use std::sync::Barrier;
    let dir = tempfile::tempdir()?;
    let open = || DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1);
    let mut tree = open()?;
    tree.load_sorted(0, (0..8192).map(|i| (i, 0)))?;
    let overlap = std::env::var_os("MVCC_OVERLAP").is_some();
    let repeats = std::env::var("MVCC_REPEAT").map_or(1, |s| s.parse::<usize>().unwrap());
    assert!(repeats > 0);
    let width: u64 = std::env::var("TRACK_WIDTH")
        .ok()
        .and_then(|x| x.parse().ok())
        .unwrap_or(256);
    let compact = std::env::var("TRACK_MODE").as_deref() == Ok("new");
    assert!(overlap || (!compact && width == 256));
    assert!((1..=8000).contains(&width));
    for shared in [false, true] {
        let barrier = Barrier::new(4);
        let start = Instant::now();
        let mut all = std::thread::scope(|scope| {
            let workers: Vec<_> = (0..4)
                .map(|worker| {
                    let gate = &barrier;
                    let open = &open;
                    scope.spawn(move || {
                        let mut db = open().unwrap();
                        let mut times = Vec::new();
                        for _ in 0..12 {
                            gate.wait();
                            db.refresh().unwrap();
                            let mut tx = db
                                .begin_transaction(
                                    KeyRange,
                                    CachePolicy::Branches {
                                        pages: 128,
                                        bytes: 65536,
                                    },
                                )
                                .unwrap();
                            if overlap {
                                for _ in 0..repeats {
                                    assert_eq!(
                                        tx.range(&0, &(width - 1)).unwrap().len(),
                                        width as usize
                                    );
                                }
                            }
                            for i in 0..width {
                                assert_eq!(
                                    if compact {
                                        tx.get_after_range(&i)
                                    } else {
                                        tx.get(&(if overlap { i } else { i * 29 }))
                                    }
                                    .unwrap(),
                                    Some(0)
                                );
                            }
                            let k = if shared { 8100 } else { 8000 + worker };
                            let old = tx.get(&k).unwrap().unwrap();
                            tx.put(k, old + 1);
                            gate.wait();
                            let t = Instant::now();
                            let result = tx.commit();
                            let us = t.elapsed().as_micros();
                            if let Err(e) = &result {
                                assert_eq!(e.kind(), io::ErrorKind::WouldBlock);
                            }
                            times.push((us, result.is_ok()));
                        }
                        times
                    })
                })
                .collect();
            workers
                .into_iter()
                .flat_map(|t| t.join().unwrap())
                .collect::<Vec<_>>()
        });
        let elapsed = start.elapsed().as_secs_f64();
        let commits = all.iter().filter(|t| t.1).count();
        assert_eq!(commits, if shared { 12 } else { 48 });
        tree.refresh()?;
        for k in if shared { 8100..8101 } else { 8000..8004 } {
            assert_eq!(tree.get(&k)?, Some(12));
        }
        all.sort_unstable();
        println!(
            "mvcc-{shared},{commits},{},{:.3},{:.2},{},{}",
            all.len() - commits,
            elapsed * 1000.,
            commits as f64 / elapsed,
            all[23].0,
            all[47].0
        );
    }
    Ok(())
}

#[test]
#[ignore = "release: synthetic abandoned pins, no deltas"]
fn abandoned_pins() -> io::Result<()> {
    use persist_collections::{HistoryGcPolicy::KeepRecent, HistoryGcStrategy::Watermark};
    let rounds = if std::env::var_os("PIN_PAIR").is_some() {
        1
    } else {
        7
    };
    for round in 0..rounds {
        for paced in [round % 2 != 0, round % 2 == 0] {
            let dir = tempfile::tempdir()?;
            let tree = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
            let path = dir.path().join("history");
            std::fs::create_dir_all(&path)?;
            for g in 0..1024 {
                std::fs::File::create(path.join(format!("{g}.pin")))?;
            }
            let mut lat = Vec::new();
            let mut first_left = 0;
            for pass in 0..if paced { 8 } else { 1 } {
                let t = Instant::now();
                let stats = if paced {
                    tree.collect_history_paced(Watermark, 0, 128)?
                } else {
                    tree.collect_history_with(Watermark, KeepRecent(0))?
                };
                lat.push(t.elapsed().as_micros());
                assert_eq!(stats.oldest_active, None);
                if pass == 0 {
                    first_left = std::fs::read_dir(&path)?.count();
                }
            }
            assert_eq!(std::fs::read_dir(&path)?.count(), 0);
            let total = lat.iter().sum::<u128>();
            println!(
                "{},{},{},{},{},{},{:.2}",
                if paced { "paced" } else { "all" },
                lat.len(),
                first_left,
                lat[0],
                lat.iter().max().unwrap(),
                total,
                1024000000.0 / total as f64
            );
        }
    }
    Ok(())
}

#[test]
#[ignore = "release: orphan delta backlog, no readers"]
fn orphan_delta_budget() -> io::Result<()> {
    use persist_collections::HistoryGcStrategy::Watermark;
    let dir = tempfile::tempdir()?;
    let db = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    let path = dir.path().join("history");
    std::fs::create_dir_all(&path)?;
    for g in 0..8192 {
        std::fs::File::create(path.join(format!("{g}.delta")))?;
    }
    let (rounds, budget) = if std::env::var_os("GC_BULK").is_some() {
        (4, 512)
    } else {
        (32, 16)
    };
    for keep in [0, 8] {
        let mut lat = Vec::new();
        for _ in 0..rounds {
            let start = Instant::now();
            let stats = db.collect_history_paced(Watermark, keep, budget)?;
            lat.push(start.elapsed().as_micros());
            assert_eq!(stats.files_removed, budget);
            assert_eq!(stats.oldest_active, None);
        }
        lat.sort_unstable();
        let total = lat.iter().sum::<u128>();
        println!(
            "orphans,{keep},{rounds},{total},{},{},{},{:.2}",
            lat[rounds / 2 - 1],
            lat[rounds - 2],
            lat[rounds - 1],
            rounds as f64 * budget as f64 * 1e6 / total as f64
        );
    }
    assert_eq!(
        std::fs::read_dir(&path)?.count(),
        8192 - rounds * budget as usize * 2
    );
    for g in 0..8192 {
        assert_eq!(
            path.join(format!("{g}.delta")).exists(),
            g >= rounds * budget as usize * 2
        );
    }
    Ok(())
}

#[test]
#[cfg(target_os = "linux")]
#[ignore = "release: concurrent validation across 64 generations"]
fn delta_index_io() -> io::Result<()> {
    use std::sync::Barrier;
    let reads = || -> io::Result<u64> {
        Ok(std::fs::read_to_string("/proc/self/io")?
            .lines()
            .find_map(|s| s.strip_prefix("syscr: "))
            .unwrap()
            .parse()
            .unwrap())
    };
    let wide = std::env::var_os("WIDE_DELTA").is_some();
    let sparse = std::env::var_os("SPARSE_DELTA").is_some();
    let range = std::env::var_os("RANGE_DELTA").is_some();
    let multi = std::env::var_os("MULTI_DELTA").is_some();
    let mixed = std::env::var_os("MIXED_DELTA").is_some();
    assert!(!mixed || multi);
    assert!(!multi || range);
    assert!(!sparse || wide);
    assert!(!range || (wide && !sparse));
    for conflict in [false, true] {
        let dir = tempfile::tempdir()?;
        let open = || DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1);
        let mut writer = open()?;
        let mut readers = (0..64).map(|_| open()).collect::<io::Result<Vec<_>>>()?;
        let mut pending = Vec::new();
        for r in &mut readers {
            let mut tx = r.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
            let key = if wide { 131072 } else { 0 } + u64::from(!conflict);
            if range {
                assert!(tx.range(&key, &131073)?.is_empty());
                if multi {
                    let (count, step) = if std::env::var_os("STRIDED_RANGES").is_some() {
                        (4095, 32)
                    } else {
                        (15, 8192)
                    };
                    for j in (0..count).rev() {
                        let k = j * step + 1;
                        if mixed && j % 2 == 0 {
                            assert_eq!(tx.get(&k)?, None);
                        } else {
                            assert!(tx.range(&k, &k)?.is_empty());
                        }
                    }
                }
            } else {
                assert_eq!(tx.get(&key)?, None);
            }
            if sparse {
                let (count, step) = if std::env::var_os("STRIDED_POINTS").is_some() {
                    (1024, 128)
                } else {
                    (15, 8192)
                };
                for j in 0..count {
                    assert_eq!(tx.get(&(j * step + 1))?, None);
                }
            }
            pending.push(tx);
        }
        if wide {
            writer.load_sorted(0, (0..131072).map(|i| (2 * i, 63)))?;
        } else {
            for i in 0..64 {
                let mut tx = writer.begin_write();
                tx.put(0, i);
                tx.commit()?;
            }
        }
        let gate = Barrier::new(4);
        let before = reads()?;
        let start = Instant::now();
        let mut times = std::thread::scope(|scope| {
            let mut workers = Vec::new();
            for _ in 0..4 {
                let group = pending.split_off(pending.len() - 16);
                let gate = &gate;
                workers.push(scope.spawn(move || {
                    let mut lat = Vec::new();
                    for tx in group {
                        gate.wait();
                        let t = Instant::now();
                        let result = tx.commit();
                        lat.push(t.elapsed().as_micros());
                        if conflict {
                            assert_eq!(result.unwrap_err().kind(), io::ErrorKind::WouldBlock);
                        } else {
                            result.unwrap();
                        }
                    }
                    lat
                }));
            }
            workers
                .into_iter()
                .flat_map(|h| h.join().unwrap())
                .collect::<Vec<_>>()
        });
        let total = start.elapsed().as_secs_f64();
        let calls = reads()? - before;
        times.sort_unstable();
        assert_eq!(writer.get(&0)?, Some(63));
        println!(
            "delta,{conflict},64,{:.3},{:.1},{},{},{},{calls}",
            total * 1000.,
            64. / total,
            times[31],
            times[60],
            times[63]
        );
    }
    Ok(())
}

#[test]
#[ignore = "release: protected backlog with a live generation-zero reader"]
fn retained_gc_latency() -> io::Result<()> {
    use persist_collections::HistoryGcStrategy::Watermark;
    let sizes = if std::env::var_os("GC_LARGE").is_some() {
        &[32768][..]
    } else {
        &[2048, 8192][..]
    };
    for &files in sizes {
        let dir = tempfile::tempdir()?;
        let mut db = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
        let mut tx = db.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        tx.get(&0)?;
        let gc = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
        let path = dir.path().join("history");
        for i in 0..files {
            std::fs::File::create(path.join(format!("{i}.delta")))?;
        }
        let mut auto = std::env::var_os("GC_ADAPTIVE")
            .map(|_| persist_collections::Auto.adaptive_history_gc());
        let mut times = Vec::new();
        for i in 0..33 {
            let t = Instant::now();
            let result = if let Some(controller) = &mut auto {
                let d = controller.tick(&gc)?;
                assert_eq!(d.sample.files, files as u64);
                assert_eq!(d.sample.pins, 1);
                assert_eq!(d.sample.bytes, 0);
                d.result
            } else {
                gc.collect_history_paced(Watermark, 0, 16)?
            };
            if i != 0 {
                times.push(t.elapsed().as_nanos() as u64);
            }
            assert_eq!(result.oldest_active, Some(0));
            assert_eq!(result.files_removed, 0);
        }
        assert_eq!(std::fs::read_dir(&path)?.count(), files + 1);
        tx.commit()?;
        times.sort_unstable();
        let total = times.iter().sum::<u64>() as f64;
        println!(
            "retained,{files},32,{:.3},{:.1},{},{},{}",
            total / 1e6,
            32e9 / total,
            times[15] / 1000,
            times[30] / 1000,
            times[31] / 1000
        );
    }
    Ok(())
}

#[test]
#[ignore = "release: paced orphan stage cleanup"]
fn stage_retirement() -> io::Result<()> {
    use persist_collections::HistoryGcStrategy::Watermark;
    for cap in [16, 256] {
        let dir = tempfile::tempdir()?;
        let db = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
        let path = dir.path().join("history");
        std::fs::create_dir_all(&path)?;
        for i in 0..4096 {
            std::fs::File::create(path.join(format!("stage-{i:06}.delta.tmp")))?;
        }
        let mut times = Vec::new();
        for _ in 0..8 {
            let start = Instant::now();
            let gc = db.collect_history_paced(Watermark, 0, cap)?;
            times.push(start.elapsed().as_micros());
            assert_eq!(gc.files_removed, cap);
            assert_eq!(gc.bytes_reclaimed, 0);
        }
        assert_eq!(std::fs::read_dir(&path)?.count(), 4096 - 8 * cap as usize);
        times.sort_unstable();
        let total = times.iter().sum::<u128>();
        println!(
            "stages,{cap},8,{total},{:.1},{},{}",
            8e6 * cap as f64 / total as f64,
            times[3],
            times[7]
        );
    }
    Ok(())
}

#[test]
#[ignore = "manual release-mode paced pin measurement"]
fn mixed_pin_backlog() -> io::Result<()> {
    use persist_collections::HistoryGcStrategy::Watermark;
    let dir = tempfile::tempdir()?;
    let mut tree = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    let mut reader = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    let pin = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    for i in 0..128 {
        let mut tx = tree.begin_write();
        tx.put(i, i);
        tx.commit()?;
    }
    let path = dir.path().join("history");
    let mut locks = Vec::new();
    for i in 1..=128 {
        let f = std::fs::File::create(path.join(format!("{i}.pin")))?;
        if i % 8 == 0 {
            f.lock_shared()?;
            locks.push(f);
        }
    }
    let mut times = Vec::new();
    let selective = std::env::var("PIN_PROBE").as_deref() == Ok("new");
    let cap = if std::env::var("PIN_CAP").as_deref() == Ok("0") {
        0
    } else {
        4
    };
    for _ in 0..16 {
        let start = Instant::now();
        let gc = if selective {
            tree.collect_watermark_selective(0, cap)?
        } else {
            tree.collect_history_paced(Watermark, 0, cap)?
        };
        times.push(start.elapsed().as_nanos());
        assert_eq!(gc.oldest_active, Some(0));
        assert_eq!(gc.files_removed, 0);
    }
    assert_eq!(
        std::fs::read_dir(&path)?
            .filter_map(Result::ok)
            .filter(|e| e.path().extension().is_some_and(|s| s == "pin"))
            .count(),
        129 - 16 * cap as usize
    );
    for i in (0..=128).step_by(8) {
        assert!(path.join(format!("{i}.pin")).exists());
    }
    drop(locks);
    drop(pin);
    times.sort_unstable();
    let total = times.iter().sum::<u128>();
    println!(
        "mixed,16,{:.3},{:.1},{},{},{}",
        total as f64 / 1e6,
        16e9 / total as f64,
        times[7],
        times[14],
        times[15]
    );
    Ok(())
}

#[test]
#[ignore = "release: equal-work history backlog"]
fn ramp_backlog() -> io::Result<()> {
    use persist_collections::{HistoryGcStrategy::Watermark, HistoryRamp};
    let dir = tempfile::tempdir()?;
    let tree = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    let path = dir.path().join("history");
    std::fs::create_dir_all(&path)?;
    let mode = std::env::var("GC_RAMP").unwrap_or_default();
    let ramped = matches!(mode.as_str(), "new" | "additive");
    let ceiling =
        std::env::var("GC_CEILING").map_or(256, |s| s.parse::<u64>().expect("numeric GC_CEILING"));
    assert!(ceiling > 0);
    let mut ramp = HistoryRamp::new(16, ceiling);
    if mode == "additive" {
        ramp = ramp.with_additive_step(16);
    }
    let mut times = Vec::new();
    let mut peak = 0;
    for _ in 0..4 {
        for i in 0..1024 {
            std::fs::File::create_new(path.join(format!("stage-{i}.delta.tmp")))?;
        }
        let mut left = 1024;
        loop {
            let start = Instant::now();
            let stats = if ramped {
                ramp.collect(&tree, Watermark, 0)?
            } else {
                tree.collect_history_paced(Watermark, 0, ceiling)?
            };
            times.push(start.elapsed().as_nanos());
            assert!(stats.files_removed <= ceiling);
            if left == 0 {
                assert_eq!(stats.files_removed, 0);
                break;
            }
            assert!((1..=left).contains(&stats.files_removed));
            left -= stats.files_removed;
            peak = peak.max(stats.files_removed);
        }
        assert_eq!(std::fs::read_dir(&path)?.count(), 0);
    }
    times.sort_unstable();
    let n = times.len();
    let total = times.iter().sum::<u128>() as f64;
    println!(
        "ramp,{n},{peak},{:.3},{:.1},{},{},{}",
        total / 1e6,
        4096e9 / total,
        times[(n - 1) / 2],
        times[(95 * n).div_ceil(100) - 1],
        times[n - 1]
    );
    Ok(())
}

#[test]
#[ignore = "release: steady arrivals plus four bursts"]
fn sustained_backlog() -> io::Result<()> {
    use persist_collections::{HistoryGcStrategy::Watermark, HistoryRamp};
    let dir = tempfile::tempdir()?;
    let tree = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    let path = dir.path().join("history");
    std::fs::create_dir_all(&path)?;
    let mode = std::env::var("GC_RAMP").unwrap_or_else(|_| "proportional".into());
    let mut ramp = HistoryRamp::new(16, 256);
    match mode.as_str() {
        "fixed" | "proportional" => (),
        "floor8" => ramp = ramp.with_minimum_batch(8),
        "floor16" => ramp = ramp.with_minimum_batch(16),
        "additive" => ramp = ramp.with_additive_step(16),
        _ => panic!("unknown GC_RAMP"),
    }
    let mut created = 0u64;
    let mut removed = 0u64;
    let mut peak_left = 0;
    let mut peak_removed = 0;
    let mut times = Vec::new();
    let mut residuals = Vec::new();
    for _ in 0..4 {
        for tick in 1..=50 {
            let arrivals = if tick == 1 { 1032 } else { 8 };
            for i in created..created + arrivals {
                std::fs::File::create_new(path.join(format!("stage-{i}.delta.tmp")))?;
            }
            created += arrivals;
            let start = Instant::now();
            let stats = if mode == "fixed" {
                tree.collect_history_paced(Watermark, 0, 256)?
            } else {
                ramp.collect(&tree, Watermark, 0)?
            };
            times.push(start.elapsed().as_nanos());
            assert!((1..=256).contains(&stats.files_removed));
            removed += stats.files_removed;
            assert!(removed <= created);
            peak_left = peak_left.max(created - removed);
            peak_removed = peak_removed.max(stats.files_removed);
        }
        let pending = created - removed;
        residuals.push(pending);
        assert_eq!(std::fs::read_dir(&path)?.count() as u64, pending);
    }
    // Continuous arrivals need not leave the queue empty. Stop arrivals
    // and include every subsequent drain call in the equal-work timing.
    while removed < created {
        let start = Instant::now();
        let stats = if mode == "fixed" {
            tree.collect_history_paced(Watermark, 0, 256)?
        } else {
            ramp.collect(&tree, Watermark, 0)?
        };
        times.push(start.elapsed().as_nanos());
        assert!((1..=256).contains(&stats.files_removed));
        removed += stats.files_removed;
        peak_removed = peak_removed.max(stats.files_removed);
    }
    assert_eq!(std::fs::read_dir(&path)?.count(), 0);
    assert_eq!(removed, 5696);
    let n = times.len();
    times.sort_unstable();
    let total = times.iter().sum::<u128>() as f64;
    println!(
        "mixedgc,{mode},{removed},{:.3},{:.1},{},{},{},{},{peak_left},{peak_removed},{},{n}",
        total / 1e6,
        removed as f64 * 1e9 / total,
        times[(n - 1) / 2],
        times[(95 * n).div_ceil(100) - 1],
        times[(99 * n).div_ceil(100) - 1],
        times[n - 1],
        residuals.iter().max().unwrap()
    );
    Ok(())
}

fn retry_hot_counter(jitter: bool, quota: usize) -> io::Result<()> {
    use persist_collections::ConcurrencyControl::KeyRange;
    use std::sync::Barrier;
    let dir = tempfile::tempdir()?;
    let open = || DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1);
    open()?.load_sorted(0, [(0, 0)])?;
    let clients = (0..4).map(|_| open()).collect::<io::Result<Vec<_>>>()?;
    let gate = Barrier::new(4);
    let start = Instant::now();
    let mut samples = std::thread::scope(|scope| {
        let jobs: Vec<_> = clients
            .into_iter()
            .enumerate()
            .map(|(id, mut db)| {
                let gate = &gate;
                scope.spawn(move || -> io::Result<Vec<_>> {
                    let mut seed = 17 + id as u64;
                    let mut results = Vec::with_capacity(quota);
                    gate.wait();
                    for _ in 0..quota {
                        let t = Instant::now();
                        let mut stale = 0usize;
                        let mut conflicts = 0usize;
                        loop {
                            db.refresh()?;
                            match db.begin_transaction(KeyRange, CachePolicy::Disabled) {
                                Err(e) if e.kind() == io::ErrorKind::WouldBlock => stale += 1,
                                Err(e) => return Err(e),
                                Ok(mut tx) => {
                                    let next = tx.get(&0)?.unwrap() + 1;
                                    tx.put(0, next);
                                    match tx.commit() {
                                        Ok(_) => {
                                            results.push((
                                                t.elapsed().as_micros(),
                                                stale,
                                                conflicts,
                                                next,
                                            ));
                                            break;
                                        }
                                        Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                                            conflicts += 1
                                        }
                                        Err(e) => return Err(e),
                                    }
                                }
                            }
                            let retries = stale + conflicts;
                            assert!(retries < 1024, "retry budget exhausted");
                            if jitter {
                                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                                let cap = 100u64 << (retries - 1).min(6);
                                std::thread::sleep(std::time::Duration::from_micros(
                                    (seed >> 32) % (cap + 1),
                                ));
                            }
                        }
                    }
                    Ok(results)
                })
            })
            .collect();
        let mut all = Vec::new();
        for job in jobs {
            all.extend(job.join().unwrap()?);
        }
        Ok::<_, io::Error>(all)
    })?;
    let elapsed = start.elapsed().as_secs_f64();
    let n = quota * 4;
    samples.sort_by_key(|s| s.3);
    assert!(samples.iter().map(|s| s.3).eq(1..=n as u64));
    assert_eq!(open()?.get(&0)?, Some(n as u64));
    samples.sort_unstable();
    let stale: usize = samples.iter().map(|s| s.1).sum();
    let conflicts: usize = samples.iter().map(|s| s.2).sum();
    println!(
        "retry,{n},{},{stale},{conflicts},{:.3},{:.1},{},{},{},{}",
        n + stale + conflicts,
        elapsed * 1000.,
        n as f64 / elapsed,
        samples[n / 2 - 1].0,
        samples[(95 * n).div_ceil(100) - 1].0,
        samples[(99 * n).div_ceil(100) - 1].0,
        samples[n - 1].0
    );
    Ok(())
}

#[test]
fn retries_preserve_every_increment() -> io::Result<()> {
    retry_hot_counter(false, 4)?;
    retry_hot_counter(true, 4)
}

#[test]
#[ignore = "release: fixed number of successful contended increments"]
fn retry_latency() -> io::Result<()> {
    retry_hot_counter(std::env::var("RETRY_MODE").as_deref() == Ok("jitter"), 64)
}

#[test]
#[ignore = "release: concurrent durable blind puts"]
fn cow_group_latency() -> io::Result<()> {
    use persist_collections::CowPuts;
    use std::{
        sync::{Barrier, Mutex},
        time::Duration,
    };
    let grouped = std::env::var("COW_WRITER").as_deref() == Ok("group");
    for clients in [1usize, 4, 8] {
        let dir = tempfile::tempdir()?;
        let open = || DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1);
        let mut tree = open()?;
        tree.load_sorted(0, (0..100000).map(|k| (k, k * 31 + 7)))?;
        let db = Mutex::new(tree);
        let (tx, inbox) = CowPuts::channel(clients);
        let gate = Barrier::new(clients);
        let t = Instant::now();
        let mut results = std::thread::scope(|scope| {
            let db = &db;
            let gate = &gate;
            let server = grouped.then(|| {
                scope.spawn(move || {
                    inbox.serve(
                        &mut db.lock().unwrap(),
                        16.try_into().unwrap(),
                        Duration::ZERO,
                    )
                })
            });
            let handles: Vec<_> = (0..clients)
                .map(|id| {
                    let tx = tx.clone();
                    scope.spawn(move || {
                        let mut rows = Vec::new();
                        gate.wait();
                        for i in (id..128).step_by(clients) {
                            let k = (i as u64 * 7919 + 17) % 100000;
                            let v = k * 31 + 8;
                            let start = Instant::now();
                            let generation = if grouped {
                                tx.put(k, v).unwrap()
                            } else {
                                let mut guard = db.lock().unwrap();
                                let mut batch = guard.begin_write();
                                batch.put(k, v);
                                batch.commit().unwrap()
                            };
                            rows.push((start.elapsed().as_micros(), generation, k, v));
                        }
                        rows
                    })
                })
                .collect();
            drop(tx);
            let rows = handles
                .into_iter()
                .flat_map(|h| h.join().unwrap())
                .collect::<Vec<_>>();
            if let Some(worker) = server {
                worker.join().unwrap().unwrap();
            }
            rows
        });
        let elapsed = t.elapsed().as_secs_f64();
        drop(db);
        let tree = open()?;
        let groups = tree.generation() - 1;
        let mut counts = vec![0; groups as usize];
        assert_eq!(results.len(), 128);
        for &(_, generation, k, v) in &results {
            assert_eq!(tree.get(&k)?, Some(v));
            counts[(generation - 2) as usize] += 1;
        }
        assert!(counts.iter().all(|n| (1..=clients).contains(n)));
        results.sort_unstable();
        println!(
            "cowgroup,{clients},128,{groups},{:.3},{:.1},{},{},{},{}",
            elapsed * 1000.,
            128. / elapsed,
            results[63].0,
            results[121].0,
            results[126].0,
            results[127].0
        );
    }
    Ok(())
}

#[test]
#[ignore = "release: real MVCC pins, synchronous updates and equal-work history drains"]
fn pin_cycles() -> io::Result<()> {
    use persist_collections::HistoryGcStrategy::Watermark;
    // Workload knobs: each cycle accumulates eight full reclamation batches.
    const CAP: u64 = 16;
    const HOLD: u64 = CAP * 8;
    const CYCLES: u64 = 8;
    let defer = std::env::var_os("GC_DEFER").is_some();
    let throttle = std::env::var_os("GC_THROTTLE").is_some();
    let mut gate = persist_collections::HistoryThrottle::new(CAP);
    let dir = tempfile::tempdir()?;
    let open = || DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1);
    let mut writer = open()?;
    let gc = open()?;
    let history = dir.path().join("history");
    let mut value = 0;
    for cycle in 0..=CYCLES {
        let mut reader = open()?;
        let mut pin = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        let before = (value != 0).then_some(value);
        assert_eq!(pin.get(&0)?, before);
        let mut samples = Vec::new();
        let mut skipped = 0;
        for _ in 0..HOLD {
            value += 1;
            let start = Instant::now();
            let mut batch = writer.begin_write();
            batch.put(0, value);
            batch.commit()?;
            let write = start.elapsed().as_nanos();
            if !defer {
                let sweep = || gc.collect_history_paced(Watermark, 0, CAP);
                let result = if throttle {
                    gate.tick(sweep)?
                } else {
                    Some(sweep()?)
                };
                if let Some(stats) = result {
                    assert_eq!(stats.files_removed, 0);
                    assert_eq!(stats.oldest_active, Some(cycle * HOLD));
                } else {
                    skipped += 1;
                }
            }
            samples.push((write, start.elapsed().as_nanos()));
        }
        assert_eq!(pin.get(&0)?, before);
        assert_eq!(std::fs::read_dir(&history)?.count() as u64, HOLD + 1);
        let release = Instant::now();
        assert_eq!(pin.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
        let validation = release.elapsed().as_nanos();
        gate.reset();
        let mut removed = 0;
        let mut bytes = 0;
        while removed < HOLD {
            let stats = gc.collect_history_paced(Watermark, 0, CAP)?;
            assert!((1..=CAP).contains(&stats.files_removed));
            removed += stats.files_removed;
            bytes += stats.bytes_reclaimed;
        }
        let drain = release.elapsed().as_nanos() - validation;
        assert_eq!(removed, HOLD);
        assert_eq!(std::fs::read_dir(&history)?.count(), 0);
        assert_eq!(open()?.get(&0)?, Some(value));
        if cycle > 0 {
            println!("skipped,{skipped}");
            println!("cycle,{cycle},{validation},{drain},{removed},{bytes}");
            for (write, total) in samples {
                println!("step,{cycle},{write},{total}");
            }
        }
    }
    Ok(())
}

#[test]
#[ignore = "release: timer discovery of unannounced MVCC reader release"]
fn periodic_release() -> io::Result<()> {
    use persist_collections::{HistoryGcStrategy::Watermark, HistoryThrottle};
    use std::time::Duration;
    // Exercise all countdown phases after saturating exponential backoff.
    const CAP: u64 = 16;
    let interval = Duration::from_millis(std::env::var("GC_INTERVAL_MS").unwrap().parse().unwrap());
    assert!(!interval.is_zero());
    let notify = std::env::var_os("GC_NOTIFY").is_some();
    let dir = tempfile::tempdir()?;
    let open = || DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1);
    let mut writer = open()?;
    let gc = open()?;
    let history = dir.path().join("history");
    let mut gate = HistoryThrottle::new(CAP);
    let mut value = 0u64;
    for cycle in 0..=CAP + 1 {
        let mut reader = open()?;
        let mut pin = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        let old = (value != 0).then_some(value);
        assert_eq!(pin.get(&0)?, old);
        let hold = 2 * CAP + cycle.saturating_sub(1);
        let reads = if cycle % 2 == 0 { 9 } else { 1 };
        let mut samples = Vec::new();
        let sweep = || gc.collect_history_paced(Watermark, 0, CAP);
        for _ in 0..hold {
            value += 1;
            let start = Instant::now();
            let mut batch = writer.begin_write();
            batch.put(0, value);
            batch.commit()?;
            for _ in 0..reads {
                assert_eq!(pin.get(&0)?, old);
            }
            if let Some(stats) = gate.tick(sweep)? {
                assert_eq!(stats.files_removed, 0);
            }
            samples.push(start.elapsed().as_nanos());
        }
        assert_eq!(std::fs::read_dir(&history)?.count() as u64, hold + 1);
        assert_eq!(pin.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
        let release = Instant::now();
        if notify {
            gate.reset();
        }
        let mut skipped = 0;
        let mut removed = 0;
        let mut bytes = 0;
        let mut first = 0;
        while removed < hold {
            // Notification triggers one immediate tick. Every subsequent
            // attempt uses the same fixed delay after the preceding call.
            if !notify || removed > 0 {
                std::thread::sleep(interval);
            }
            let Some(stats) = gate.tick(sweep)? else {
                assert!(!notify && removed == 0);
                skipped += 1;
                assert!(skipped <= CAP);
                continue;
            };
            if removed == 0 {
                first = release.elapsed().as_nanos();
            }
            assert!((1..=CAP).contains(&stats.files_removed));
            removed += stats.files_removed;
            bytes += stats.bytes_reclaimed;
        }
        let drain = release.elapsed().as_nanos();
        assert_eq!(removed, hold);
        assert_eq!(std::fs::read_dir(&history)?.count(), 0);
        assert_eq!(open()?.get(&0)?, Some(value));
        if cycle != 0 {
            let work = samples.iter().sum::<u128>();
            samples.sort_unstable();
            println!(
                "period,{cycle},{hold},{reads},{work},{},{skipped},{first},{drain},{bytes}",
                samples.last().unwrap()
            );
        }
    }
    Ok(())
}

#[test]
#[ignore = "release: overlapping MVCC pins without inter-cycle drains"]
fn rolling_pins() -> io::Result<()> {
    use persist_collections::{HistoryGcStrategy::Watermark, HistoryThrottle};
    use std::sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
        mpsc::{TrySendError, sync_channel},
    };
    let mode = std::env::var("GC_MODE").unwrap_or_else(|_| "eager".into());
    let knob =
        |name: &str, default: u64| std::env::var(name).map_or(default, |v| v.parse().unwrap());
    let cycles = knob("GC_CYCLES", 32);
    let hold = knob("GC_HOLD", 128);
    let cap = knob("GC_CAP", 16);
    assert!(cycles > 0 && hold > 0 && cap > 0);
    assert!(matches!(
        mode.as_str(),
        "eager" | "throttle" | "worker" | "defer" | "full" | "gate" | "wake"
    ));
    let dir = tempfile::tempdir()?;
    let open = || DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1);
    let mut writer = open()?;
    let gc = open()?;
    let mut readers = (0..cycles)
        .map(|_| open())
        .collect::<io::Result<Vec<_>>>()?;
    let mut readers = readers.iter_mut();
    let mut current = Some(
        readers
            .next()
            .unwrap()
            .begin_latest_transaction(VersionHistory, CachePolicy::Disabled)?,
    );
    let removed = Arc::new(AtomicU64::new(0));
    let (tx, rx) = sync_channel::<()>(1);
    let worker = if mode == "worker" {
        let bg = open()?;
        let counter = Arc::clone(&removed);
        Some(std::thread::spawn(move || -> io::Result<u64> {
            let mut calls = 0;
            while rx.recv().is_ok() {
                let stats = bg.collect_history_paced(Watermark, 0, cap)?;
                assert!(stats.files_removed <= cap);
                counter.fetch_add(stats.files_removed, Ordering::Release);
                calls += 1;
            }
            Ok(calls)
        }))
    } else {
        None
    };
    let mut gate = HistoryThrottle::new(cap);
    let mut ramp = persist_collections::HistoryRamp::new(cap, cap).with_minimum_batch(cap);
    let mut release = persist_collections::HistoryReleaseGate::new(cap.try_into().unwrap(), cap);
    let mut empty = 0u64;
    let mut reclaimed = 0u64;
    let mut times = Vec::with_capacity((cycles * hold) as usize);
    let mut validations = Vec::with_capacity(cycles as usize);
    let mut calls = 0;
    let mut merged = 0;
    let start = Instant::now();
    for i in 0..cycles {
        let mut pin = current.take().unwrap();
        let before = (i > 0).then_some(i * hold);
        assert_eq!(pin.get(&0)?, before);
        for step in 1..=hold {
            let value = i * hold + step;
            let t = Instant::now();
            let mut batch = writer.begin_write();
            batch.put(0, value);
            batch.commit()?;
            let commit = t.elapsed().as_nanos();
            let sweep = || gc.collect_history_paced(Watermark, 0, cap);
            let stats = match mode.as_str() {
                "eager" => Some(sweep()?),
                "throttle" => gate.tick(sweep)?,
                "full" => gate.tick(|| ramp.collect(&gc, Watermark, 0))?,
                "gate" | "wake" => release.tick(|| ramp.collect(&gc, Watermark, 0))?,
                "worker" => {
                    match tx.try_send(()) {
                        Ok(()) => {}
                        Err(TrySendError::Full(())) => merged += 1,
                        Err(TrySendError::Disconnected(())) => panic!("GC worker stopped"),
                    }
                    None
                }
                _ => None,
            };
            if let Some(stats) = stats {
                assert_eq!(stats.oldest_active, Some(i * hold));
                assert!(stats.files_removed <= cap);
                removed.fetch_add(stats.files_removed, Ordering::Release);
                empty += u64::from(stats.files_removed == 0);
                reclaimed += stats.bytes_reclaimed;
                calls += 1;
            }
            let total = t.elapsed().as_nanos();
            let done = removed.load(Ordering::Acquire);
            assert!(done <= i * hold, "reclaimed protected history");
            times.push((commit, total, value - done));
        }
        assert_eq!(pin.get(&0)?, before);
        if let Some(reader) = readers.next() {
            current = Some(reader.begin_latest_transaction(VersionHistory, CachePolicy::Disabled)?);
        }
        let t = Instant::now();
        assert_eq!(pin.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
        validations.push(t.elapsed().as_nanos());
        if mode == "wake" {
            release.wake();
        }
    }
    let foreground = start.elapsed().as_nanos();
    drop(tx);
    if let Some(job) = worker {
        calls = job.join().unwrap()?;
    }
    let joined = start.elapsed().as_nanos();
    let initial = removed.load(Ordering::Acquire);
    let mut drained = initial;
    while drained < cycles * hold {
        let stats = gc.collect_history_paced(Watermark, 0, cap)?;
        assert!((1..=cap).contains(&stats.files_removed));
        drained += stats.files_removed;
        reclaimed += stats.bytes_reclaimed;
    }
    let elapsed = start.elapsed().as_nanos();
    assert_eq!(drained, cycles * hold);
    assert_eq!(std::fs::read_dir(dir.path().join("history"))?.count(), 0);
    assert_eq!(open()?.get(&0)?, Some(cycles * hold));
    println!(
        "rolling,{mode},{cycles},{hold},{cap},{foreground},{joined},{elapsed},{calls},{merged},{initial}"
    );
    if mode != "worker" {
        println!("sweeps,{empty},{reclaimed}");
    }
    for ns in validations {
        println!("validation,{ns}");
    }
    for (commit, total, pending) in times {
        println!("request,{commit},{total},{pending}");
    }
    Ok(())
}

#[test]
#[ignore = "release: compare inline and sidecar MVCC publication with the same live reader"]
fn inline_cost() -> io::Result<()> {
    let limit: usize = std::env::var("INLINE_LIMIT")
        .unwrap_or_default()
        .parse()
        .unwrap_or_default();
    let count = 128u64;
    let dir = tempfile::tempdir()?;
    let open = || DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1);
    let mut writer = open()?;
    writer.load_sorted(0, [(1, 0)])?;
    let mut reader = open()?;
    let mut pin = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
    assert_eq!(pin.get(&1)?, Some(0));
    let mut times = Vec::new();
    let start = Instant::now();
    for i in 1..=count {
        let t = Instant::now();
        let mut batch = writer.begin_write();
        batch.put(1, i);
        if let Some(n) = std::num::NonZeroUsize::new(limit) {
            batch.commit_inline_history(n)?;
        } else {
            batch.commit()?;
        }
        times.push(t.elapsed().as_nanos());
    }
    let elapsed = start.elapsed().as_nanos();
    assert_eq!(pin.get(&1)?, Some(0));
    let t = Instant::now();
    assert_eq!(pin.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    let validation = t.elapsed().as_nanos();
    let bytes = std::fs::metadata(dir.path().join("pages.0"))?.len();
    let t = Instant::now();
    let stats = writer.collect_history(persist_collections::HistoryGcPolicy::Eager)?;
    assert_eq!(stats.files_removed, if limit == 0 { count } else { 0 });
    let gc = t.elapsed().as_nanos();
    let t = Instant::now();
    writer.compact(writer.generation())?;
    let compact = t.elapsed().as_nanos();
    assert_eq!(open()?.get(&1)?, Some(count));
    times.sort_unstable();
    println!(
        "inline,{limit},{count},{elapsed},{validation},{gc},{compact},{bytes},{},{},{},{},{}",
        stats.files_removed, stats.bytes_reclaimed, times[63], times[126], times[127]
    );
    Ok(())
}

#[test]
#[ignore = "release: overlapping readers and equal-work history drains"]
fn staggered_pins() -> io::Result<()> {
    use persist_collections::HistoryGcStrategy::Watermark;
    const CAP: u64 = 8;
    const BLOCK: u64 = 2 * CAP;
    const OVERLAP: usize = 4;
    let plan = std::env::var("GC_PLAN").unwrap_or_else(|_| "paced".into());
    let layout = std::env::var("GC_LAYOUT").unwrap_or_else(|_| "sidecar".into());
    // Set the ceiling from the measured all-inline midpoint in a pilot.
    let ceiling = std::env::var("GC_CEILING")
        .ok()
        .map(|s| s.parse::<u64>().unwrap());
    let midpoint = BLOCK * 8;
    let sidecars = |n: u64| match layout.as_str() {
        "sidecar" => n,
        "alternate" => n / 2,
        "bounded" => n.saturating_sub(midpoint),
        "inline" => 0,
        _ => panic!("unknown GC_LAYOUT"),
    };
    // Generous workload budget for a single encoded u64 change and index.
    let budget = std::num::NonZeroUsize::new(1024).unwrap();
    let mut gate = persist_collections::HistoryThrottle::new(BLOCK);
    let mut ramp = persist_collections::HistoryRamp::new(CAP, CAP).with_minimum_batch(CAP);
    let mut release = persist_collections::HistoryReleaseGate::new(CAP.try_into().unwrap(), BLOCK);
    let mut skipped = 0;
    let dir = tempfile::tempdir()?;
    let open = || DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1);
    let mut writer = open()?;
    let gc = open()?;
    let epochs = std::env::var("GC_EPOCHS")
        .map(|s| s.parse::<usize>().unwrap())
        .unwrap_or(16);
    assert!(epochs >= 16);
    let gaps = std::env::var("GC_GAPS")
        .map(|s| {
            s.split(',')
                .map(|x| x.parse::<u64>().unwrap())
                .collect::<Vec<_>>()
        })
        .unwrap_or_else(|_| vec![BLOCK; epochs]);
    if plan == "interval" {
        release = persist_collections::HistoryReleaseGate::for_release_interval(
            CAP.try_into().unwrap(),
            (*gaps.iter().max().unwrap()).try_into().unwrap(),
            (*gaps.iter().min().unwrap()).try_into().unwrap(),
        )
        .expect("insufficient collection capacity");
    }
    assert_eq!(gaps.len(), epochs);
    assert!(gaps.iter().all(|&gap| gap > 0));
    assert_eq!(gaps.iter().sum::<u64>(), BLOCK * epochs as u64);
    let mut readers = (0..epochs)
        .map(|_| open())
        .collect::<io::Result<Vec<_>>>()?;
    let mut pins = std::collections::VecDeque::new();
    let mut samples = Vec::new();
    let (mut value, mut removed) = (0, 0);
    let start = Instant::now();
    for (reader, gap) in readers.iter_mut().zip(gaps) {
        reader.refresh()?;
        let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        assert_eq!(tx.get(&0)?, (value != 0).then_some(value));
        pins.push_back((value, tx));
        for _ in 0..gap {
            let step = Instant::now();
            value += 1;
            let mut batch = writer.begin_write();
            batch.put(0, value);
            if layout == "bounded" {
                batch.commit_inline_history_below(budget, ceiling.expect("GC_CEILING"))?;
            } else if sidecars(value) == sidecars(value - 1) {
                batch.commit_inline_history(budget)?;
            } else {
                batch.commit()?;
            }
            let sweep = || gc.collect_history_paced(Watermark, 0, CAP);
            let t = Instant::now();
            let stat = match plan.as_str() {
                "defer" => None,
                "paced" => Some(sweep()?),
                "selective" => Some(gc.collect_watermark_selective(0, CAP)?),
                "throttle" => gate.tick(sweep)?,
                "full" => gate.tick(|| ramp.collect(&gc, Watermark, 0))?,
                "wake" | "miss" | "interval" => release.tick(|| ramp.collect(&gc, Watermark, 0))?,
                _ => panic!("unknown GC_PLAN"),
            };
            let cost = t.elapsed().as_nanos();
            let oldest = pins.front().unwrap().0;
            let ran = stat.is_some();
            skipped = if ran { 0 } else { skipped + 1 };
            assert!(plan == "defer" || skipped <= BLOCK);
            if let Some(s) = stat {
                assert_eq!(s.oldest_active, Some(oldest));
                assert!(s.files_removed <= CAP);
                removed += s.files_removed;
                assert!(removed <= sidecars(oldest));
            }
            samples.push((
                value,
                step.elapsed().as_nanos(),
                cost,
                ran,
                sidecars(value) - removed,
                sidecars(oldest) - removed,
            ));
        }
        if pins.len() == OVERLAP {
            let (v, mut tx) = pins.pop_front().unwrap();
            assert_eq!(tx.get(&0)?, (v != 0).then_some(v));
            assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
            gate.reset();
            if plan == "wake" {
                release.wake();
            }
        }
    }
    for (v, mut tx) in pins {
        assert_eq!(tx.get(&0)?, Some(v));
        assert_eq!(tx.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    }
    let drain = Instant::now();
    // A final sweep also retires stale pins when all history is inline.
    loop {
        let s = gc.collect_history_paced(Watermark, 0, CAP)?;
        assert!(s.files_removed <= CAP);
        if s.files_removed == 0 {
            break;
        }
        removed += s.files_removed;
    }
    let elapsed = start.elapsed().as_nanos();
    let tail = drain.elapsed().as_nanos();
    assert_eq!(removed, sidecars(value));
    let arena = std::fs::metadata(dir.path().join("pages.0"))?.len();
    if layout == "inline" {
        let data = std::fs::read(dir.path().join("pages.0"))?;
        let marker = b"PCDELTA2";
        let ends: Vec<_> = data
            .windows(marker.len())
            .enumerate()
            .filter_map(|(i, w)| (w == marker).then_some(i + marker.len()))
            .collect();
        assert_eq!(ends.len(), value as usize);
        println!("ceiling,{}", ends[midpoint as usize - 1]);
    }
    println!("arena,{arena},{removed}");
    assert_eq!(std::fs::read_dir(dir.path().join("history"))?.count(), 0);
    assert_eq!(open()?.get(&0)?, Some(value));
    for (i, step, cost, ran, live, debt) in samples {
        println!("sample,{i},{step},{cost},{ran},{live},{debt},{elapsed},{tail}");
    }
    Ok(())
}
