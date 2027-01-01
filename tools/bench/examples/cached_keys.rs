#![expect(
    clippy::cast_precision_loss,
    reason = "timings and counts are averaged for the printed result"
)]

use persist_bench::cast;
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
use std::{io, time::Instant};
fn main() -> io::Result<()> {
    for width in [0, 64] {
        let keys: Vec<_> = (0..16384u64).map(|i| format!("{i:064}")).collect();
        let dir = tempfile::tempdir()?;
        macro_rules! run {
            ($keys:expr) => {{
                let keys = $keys;
                let mut tree = DurableBPlusTree::<_, u64, Postcard>::open(dir.path(), 1)?;
                tree.load_sorted(0, keys.iter().cloned().zip(0..))?;
                let mut view = tree.read_session(CachePolicy::All {
                    pages: 8192,
                    bytes: 16 << 20,
                })?;
                for k in &keys {
                    view.get(k)?;
                }
                let full = std::env::var("FULL_LEAF").as_deref() == Ok("new");
                let before = view.stats();
                let mut times = Vec::new();
                for b in 0..32 {
                    let t = Instant::now();
                    for i in 0..16384 {
                        let j = (i * 7919 + b * 17) % 16384;
                        let hit = if full {
                            view.get_with_full_leaf_search(&keys[j])?
                        } else {
                            view.get(&keys[j])?
                        };
                        assert_eq!(hit, Some(j as u64));
                    }
                    times.push(cast::to_u64(t.elapsed().as_nanos()));
                }
                assert_eq!(view.stats().misses, before.misses);
                times.sort_unstable();
                let ns = times.iter().sum::<u64>() as f64;
                println!(
                    "{width},524288,{:.3},{:.0},{:.2},{:.2},{}",
                    ns / 1e6,
                    524288e9 / ns,
                    times[15] as f64 / 16384.,
                    times[30] as f64 / 16384.,
                    view.stats().hits - before.hits
                );
            }};
        }
        if width == 0 {
            run!((0..16384u64).collect::<Vec<_>>());
        } else {
            run!(keys);
        }
    }
    Ok(())
}
