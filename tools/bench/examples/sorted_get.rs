#![expect(
    clippy::cast_precision_loss,
    reason = "timings and counts are averaged for the printed result"
)]

use persist_bench::cast;
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
use std::{io, time::Instant};
fn main() -> io::Result<()> {
    let mode = std::env::args().nth(1).unwrap();
    let dir = tempfile::tempdir()?;
    let mut tree = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    tree.load_sorted(0, (0..131_072).map(|i| (i, i + 1)))?;
    for stride in [0, 1, 8, 16, 32] {
        let mut view = tree.read_session(if std::env::var_os("WARM_ALL").is_some() {
            CachePolicy::All {
                pages: 16384,
                bytes: 32 << 20,
            }
        } else {
            CachePolicy::Branches {
                pages: 1024,
                bytes: 1 << 20,
            }
        })?;
        let keys: Vec<_> = (0..4096)
            .map(|i| if stride == 0 { i / 4 } else { i * stride })
            .collect();
        let expected: Vec<_> = keys.iter().map(|k| Some(k + 1)).collect();
        let mut times = Vec::new();
        view.get_sorted_batch(&keys)?;
        let before = view.stats();
        for _ in 0..32 {
            let t = Instant::now();
            let rows = if mode == "sparse" {
                view.get_sparse_sorted_batch(&keys)?
            } else if mode == "batch" {
                view.get_sorted_batch(&keys)?
            } else {
                keys.iter()
                    .map(|k| view.get(k))
                    .collect::<io::Result<Vec<_>>>()?
            };
            times.push(cast::to_u64(t.elapsed().as_nanos()));
            assert_eq!(rows, expected);
        }
        times.sort_unstable();
        let total = times.iter().sum::<u64>() as f64;
        println!(
            "{stride},131072,{:.3},{:.0},{},{},{},{}",
            total / 1e6,
            131_072e9 / total,
            times[15] / 1000,
            times[30] / 1000,
            view.stats().hits - before.hits,
            view.stats().misses - before.misses
        );
    }
    Ok(())
}
