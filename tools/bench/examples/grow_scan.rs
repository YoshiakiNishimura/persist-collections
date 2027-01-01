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
            .load_sorted(0, (0..N).map(|k| (k, k * 31 + 7)))
            .map(|_| ());
    }
    assert_eq!(db.len(), N);
    let mut s = db.read_session(CachePolicy::Disabled)?;
    let width: usize = args.get(3).map_or(16, |s| s.parse().unwrap());
    for (width, n, reps) in [
        (width, 4, 4096),
        (width, 32, 4096),
        (width, 64, 4096),
        (width, 4096, 256),
    ] {
        let io_counts = || -> io::Result<(u64, u64)> {
            let io = std::fs::read_to_string("/proc/self/io")?;
            let get = |prefix: &str| {
                io.lines()
                    .find_map(|s| s.strip_prefix(prefix))
                    .unwrap()
                    .parse::<u64>()
                    .unwrap()
            };
            Ok((get("syscr: "), get("rchar: ")))
        };
        let mut lat = Vec::new();
        let before = io_counts()?;
        for j in 0..reps {
            let lo = (j * 7919 % (N / 4096)) * 4096;
            let mut next = lo;
            let t = Instant::now();
            let check = |k, v| {
                assert_eq!((k, v), (next, next * 31 + 7));
                next += 1;
                Ok(())
            };
            match args[2].as_str() {
                "fixed" => {
                    s.try_visit_range_with_window(&lo, &(lo + n - 1), width * 1024, check)?;
                }
                "grow" => s.try_visit_range_adaptive(&lo, &(lo + n - 1), width * 1024, check)?,
                _ => panic!("unknown mode"),
            }
            lat.push(cast::to_u64(t.elapsed().as_nanos()));
            assert_eq!(next, lo + n);
        }
        let after = io_counts()?;
        lat.sort_unstable();
        let total = lat.iter().sum::<u64>() as f64;
        println!(
            "{width}-{n},{reps},{:.3},{:.1},{},{},{},{},{}",
            total / 1e6,
            reps as f64 * 1e9 / total,
            lat[(lat.len() - 1) / 2],
            lat[(lat.len() * 95).div_ceil(100) - 1],
            lat[lat.len() - 1],
            after.0 - before.0,
            after.1 - before.1
        );
    }
    Ok(())
}
