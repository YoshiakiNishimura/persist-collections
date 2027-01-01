#![expect(
    clippy::cast_precision_loss,
    reason = "timings and counts are averaged for the printed result"
)]

use persist_bench::cast;
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
use std::{env, io, time::Instant};
fn main() -> io::Result<()> {
    let args: Vec<_> = env::args().collect();
    let mut db = DurableBPlusTree::<u64, u64, Postcard>::open(&args[1], 1)?;
    const N: u64 = 16_000_000;
    if args[2] == "build" {
        return db
            .load_sorted(0, (0..N).map(|i| (i, i * 31 + 7)))
            .map(|_| ());
    }
    assert_eq!(db.len(), N);
    let mut session = db.read_session(CachePolicy::Disabled)?;
    if args[2] == "mixed" {
        use persist_collections::ScanBuffers;
        let initial: usize = args[3].parse().unwrap();
        let make = |kib| ScanBuffers::<false>::adaptive_dual(kib * 1024usize, 256 * 1024, 4096);
        let mut primary = make(if initial == 0 { 4 } else { initial })?;
        let mut large = (initial == 0).then(|| make(256)).transpose()?;
        let counters = || -> io::Result<(u64, u64)> {
            let io = std::fs::read_to_string("/proc/self/io")?;
            let field = |prefix| {
                io.lines()
                    .find_map(|s| s.strip_prefix(prefix))
                    .unwrap()
                    .parse::<u64>()
                    .unwrap()
            };
            Ok((field("syscr: "), field("rchar: ")))
        };
        let mut short = Vec::with_capacity(448);
        let mut long = Vec::with_capacity(64);
        let before = counters()?;
        let start = Instant::now();
        for i in 0..512 {
            let lo = (i * 197 % 512) * (N / 512);
            let wide = i % 8 == 7;
            let n = if wide { 16384 } else { 100 };
            let buffers = if wide {
                large.as_mut().unwrap_or(&mut primary)
            } else {
                &mut primary
            };
            let mut next = lo;
            let t = Instant::now();
            session.try_visit_range_buffered(&lo, &(lo + n - 1), buffers, |k, v| {
                assert_eq!((k, v), (next, next * 31 + 7));
                next += 1;
                Ok(())
            })?;
            let ns = t.elapsed().as_nanos();
            if wide {
                long.push(ns);
            } else {
                short.push(ns);
            }
            assert_eq!(next, lo + n);
        }
        let elapsed = start.elapsed().as_secs_f64();
        let after = counters()?;
        short.sort_unstable();
        long.sort_unstable();
        let rows = short.len() * 100 + long.len() * 16384;
        println!(
            "{rows},{:.3},{:.0},{},{},{},{},{},{}",
            elapsed * 1000.,
            rows as f64 / elapsed,
            short[223],
            short[425],
            long[31],
            long[60],
            after.0 - before.0,
            after.1 - before.1
        );
        return Ok(());
    }
    if matches!(
        args[2].as_str(),
        "width" | "hint" | "dual" | "stream" | "reuse" | "grow" | "adaptive" | "adaptive-hint"
    ) {
        let kib: usize = args[3].parse().unwrap();
        let n: u64 = args[4].parse().unwrap();
        let ranges = if n == 100 { 256 } else { 16 };
        let mut first = Vec::with_capacity(cast::to_usize(ranges));
        let mut lat = Vec::with_capacity(cast::to_usize(ranges));
        let reads = || -> io::Result<u64> {
            Ok(std::fs::read_to_string("/proc/self/io")?
                .lines()
                .find_map(|s| s.strip_prefix("syscr: "))
                .unwrap()
                .parse()
                .unwrap())
        };
        let before = reads()?;
        let start = Instant::now();
        let mut fixed = match args[2].as_str() {
            "reuse" => Some(persist_collections::ScanBuffers::dual(kib * 1024, 16384)?),
            "adaptive" => Some(persist_collections::ScanBuffers::<false>::adaptive_dual(
                args.get(5).map_or(4096, |n| n.parse().unwrap()),
                kib * 1024,
                args.get(6).map_or(16384, |n| n.parse().unwrap()),
            )?),
            _ => None,
        };
        let mut hinted = (args[2] == "adaptive-hint")
            .then(|| {
                persist_collections::ScanBuffers::<true>::adaptive_dual(
                    args.get(5).map_or(4096, |n| n.parse().unwrap()),
                    kib * 1024,
                    args.get(6).map_or(16384, |n| n.parse().unwrap()),
                )
            })
            .transpose()?;
        let mut growing = (args[2] == "grow")
            .then(|| persist_collections::ScanBuffers::streaming(kib * 1024, 16384))
            .transpose()?;
        for i in 0..ranges {
            let lo = (i * 37 % ranges) * (N / ranges);
            let mut next = lo;
            let t = Instant::now();
            let check = |k, v| {
                if next == lo {
                    first.push(t.elapsed().as_nanos());
                }
                assert_eq!((k, v), (next, next * 31 + 7));
                next += 1;
                Ok(())
            };
            if let Some(buffers) = &mut fixed {
                session.try_visit_range_buffered(&lo, &(lo + n - 1), buffers, check)?;
            } else if let Some(buffers) = &mut hinted {
                session.try_visit_range_buffered(&lo, &(lo + n - 1), buffers, check)?;
            } else if let Some(buffers) = &mut growing {
                session.try_visit_range_buffered(&lo, &(lo + n - 1), buffers, check)?;
            } else if args[2] == "stream" {
                session.try_visit_range_streaming(&lo, &(lo + n - 1), kib * 1024, 16384, check)?;
            } else if args[2] == "dual" {
                session.try_visit_range_dual(&lo, &(lo + n - 1), kib * 1024, 16384, check)?;
            } else if args[2] == "hint" {
                session.try_visit_range_prefetched(&lo, &(lo + n - 1), kib * 1024, check)?;
            } else {
                session.try_visit_range_with_window(&lo, &(lo + n - 1), kib * 1024, check)?;
            }
            lat.push(t.elapsed().as_nanos());
            assert_eq!(next, lo + n);
        }
        let elapsed = start.elapsed().as_secs_f64();
        let calls = reads()? - before;
        first.sort_unstable();
        lat.sort_unstable();
        println!(
            "{kib},{n},{ranges},{:.3},{:.0},{},{},{calls}",
            elapsed * 1000.,
            (n * ranges) as f64 / elapsed,
            lat[(lat.len() - 1) / 2],
            first[(first.len() * 99).div_ceil(100) - 1]
        );
        return Ok(());
    }
    if matches!(args[2].as_str(), "collect" | "stream" | "large") {
        let n = if args[2] == "large" {
            4_000_000
        } else {
            524_288
        };
        let mut lat = Vec::new();
        let start = Instant::now();
        for i in 0..8 {
            let lo = i * 1_500_000;
            let hi = lo + n - 1;
            let mut next = lo;
            let mut check = |k: u64, v: u64| -> io::Result<()> {
                assert_eq!((k, v), (next, next * 31 + 7));
                next += 1;
                Ok(())
            };
            let t = Instant::now();
            if args[2] == "collect" {
                for (k, v) in session.range_with_read_ahead(&lo, &hi)? {
                    check(k, v)?;
                }
            } else {
                session.try_visit_range(&lo, &hi, check)?;
            }
            lat.push(t.elapsed().as_micros());
            assert_eq!(next, hi + 1);
        }
        let total = start.elapsed().as_secs_f64();
        lat.sort_unstable();
        println!(
            "{},8,{:.3},{:.1},{},{}",
            args[2],
            total * 1000.,
            (8 * n) as f64 / total,
            lat[3],
            lat[7]
        );
        return Ok(());
    }
    let mut lat = Vec::new();
    let start = Instant::now();
    for i in 0..64 {
        let lo = ((i * 37) % 64) * 250_000 + 128;
        let hi = lo + 16383;
        let t = Instant::now();
        let rows = match args[2].as_str() {
            "direct" => session.range(&lo, &hi)?,
            "window" => session.range_with_read_ahead(&lo, &hi)?,
            _ => panic!("unknown mode"),
        };
        lat.push(t.elapsed().as_micros());
        assert_eq!(rows.len(), 16384);
        for (j, (k, v)) in rows.into_iter().enumerate() {
            assert_eq!(k, lo + j as u64);
            assert_eq!(v, k * 31 + 7);
        }
    }
    let total = start.elapsed().as_secs_f64();
    lat.sort_unstable();
    println!(
        "{},64,{:.3},{:.1},{},{}",
        args[2],
        total * 1000.,
        1_048_576. / total,
        lat[31],
        lat[60]
    );
    Ok(())
}
