#![expect(
    clippy::cast_precision_loss,
    reason = "timings and counts are averaged for the printed result"
)]

use persist_bench::cast;
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
use std::{io, time::Instant};
fn main() -> io::Result<()> {
    for width in [0, 32, 256] {
        let dir = tempfile::tempdir()?;
        let mut db = DurableBPlusTree::<u64, String, Postcard>::open(dir.path(), 1)?;
        let value = "a".repeat(width);
        db.load_sorted(0, (0..65536).map(|k| (k, value.clone())))?;
        let mut view = db.read_session(CachePolicy::Branches {
            pages: 1024,
            bytes: 1 << 20,
        })?;
        for k in (0..65536).step_by(16) {
            view.get(&k)?;
        }
        let reads = || -> io::Result<u64> {
            Ok(std::fs::read_to_string("/proc/self/io")?
                .lines()
                .find_map(|s| s.strip_prefix("syscr: "))
                .unwrap()
                .parse()
                .unwrap())
        };
        let before = reads()?;
        let mut lat = Vec::new();
        for i in 0..32 {
            let t = Instant::now();
            for j in 0..512 {
                let k = ((i * 512 + j) * 7919) % 65536;
                assert_eq!(view.get(&k)?.as_ref(), Some(&value));
            }
            lat.push(cast::to_u64(t.elapsed().as_nanos()));
        }
        let calls = reads()? - before;
        lat.sort_unstable();
        let total = lat.iter().sum::<u64>() as f64;
        println!(
            "{width},16384,{:.3},{:.1},{:.2},{:.2},{calls}",
            total / 1e6,
            16384e9 / total,
            lat[15] as f64 / 512.,
            lat[30] as f64 / 512.
        );
    }
    Ok(())
}
