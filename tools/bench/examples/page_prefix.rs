#![expect(
    clippy::cast_precision_loss,
    reason = "timings and counts are averaged for the printed result"
)]

use persist_bench::cast;
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
use std::{io, time::Instant};
fn main() -> io::Result<()> {
    match std::env::args().nth(1).as_deref() {
        Some("512") => bench::<512>(),
        Some("2048") => bench::<2048>(),
        _ => panic!("expected 512 or 2048"),
    }
}
fn bench<const N: usize>() -> io::Result<()> {
    for width in [0, 32, 96, 256] {
        let dir = tempfile::tempdir()?;
        let mut db = DurableBPlusTree::<u64, String, Postcard>::open(dir.path(), 1)?;
        let value = "a".repeat(width);
        db.load_sorted(0, (0..65536).map(|k| (k, value.clone())))?;
        let mut view = db.read_session(CachePolicy::Branches {
            pages: 1024,
            bytes: 1 << 20,
        })?;
        for k in (0..65536).step_by(16) {
            view.get_with_read_prefix::<N>(&k, usize::MAX)?;
        }
        let reads = || -> io::Result<(u64, u64)> {
            let raw = std::fs::read_to_string("/proc/self/io")?;
            let field = |key: &str| {
                raw.lines()
                    .find_map(|s| s.strip_prefix(key))
                    .unwrap()
                    .parse::<u64>()
                    .unwrap()
            };
            Ok((field("syscr: "), field("rchar: ")))
        };
        let before = reads()?;
        let stats = view.stats();
        let mut lat = Vec::new();
        for i in 0..128 {
            let t = Instant::now();
            for j in 0..128 {
                let k = ((i * 128 + j) * 7919) % 65536;
                assert_eq!(
                    view.get_with_read_prefix::<N>(&k, usize::MAX)?.as_ref(),
                    Some(&value)
                );
            }
            lat.push(cast::to_u64(t.elapsed().as_nanos()));
        }
        let after = reads()?;
        let calls = after.0 - before.0;
        let bytes = after.1 - before.1;
        let hits = view.stats().hits - stats.hits;
        let misses = view.stats().misses - stats.misses;
        assert_eq!(misses, 16384);
        lat.sort_unstable();
        let total = lat.iter().sum::<u64>() as f64;
        println!(
            "{width},16384,{:.3},{:.1},{:.2},{:.2},{calls},{bytes},{hits},{misses}",
            total / 1e6,
            16384e9 / total,
            lat[63] as f64 / 128.,
            lat[126] as f64 / 128.
        );
    }
    Ok(())
}
