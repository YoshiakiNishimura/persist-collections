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
    for (width, n, reps) in [(16, 4, 4096), (256, 4, 4096), (256, 4096, 256)] {
        let mut lat = Vec::new();
        for j in 0..reps {
            let lo = (j * 7919 % (N / 4096)) * 4096;
            let mut next = lo;
            let t = Instant::now();
            s.try_visit_range_with_window(&lo, &(lo + n - 1), width * 1024, |k, v| {
                assert_eq!((k, v), (next, next * 31 + 7));
                next += 1;
                Ok(())
            })?;
            lat.push(cast::to_u64(t.elapsed().as_nanos()));
            assert_eq!(next, lo + n);
        }
        lat.sort_unstable();
        let total = lat.iter().sum::<u64>() as f64;
        println!(
            "{width}-{n},{reps},{:.3},{:.1},{},{},{}",
            total / 1e6,
            reps as f64 * 1e9 / total,
            lat[(lat.len() - 1) / 2],
            lat[(lat.len() * 95).div_ceil(100) - 1],
            lat[lat.len() - 1]
        );
    }
    Ok(())
}
