//! Cache depth under uniform, skewed and alternating reads, using identical seeded traces.

#![expect(
    clippy::cast_precision_loss,
    reason = "timings and counts are averaged for the printed result"
)]
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
use std::{io, time::Instant};

fn main() -> io::Result<()> {
    let depth = match std::env::args().nth(1).as_deref() {
        Some("all") => usize::MAX,
        Some("top2") => 2,
        Some("auto") => 0,
        _ => panic!("expected all, top2 or auto"),
    };
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    db.load_sorted(0, (0..16384).map(|k| (k, k + 1)))?;
    for regime in ["uniform", "hot", "mixed"] {
        let mut view = db.read_session(CachePolicy::All {
            pages: 32,
            bytes: 65536,
        })?;
        let mut seed = 17u64;
        let trace: Vec<_> = (0..33 * 2048)
            .map(|i| {
                seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                let hot = regime == "hot" || (regime == "mixed" && (i / 8192) % 2 == 1);
                let bound = if hot && i % 10 != 0 { 64 } else { 16384 };
                (seed >> 32) % bound
            })
            .collect();
        for k in &trace[..2048] {
            assert_eq!(view.get(k)?, Some(k + 1));
        }
        let before = view.stats();
        let measure =
            |get: &mut dyn FnMut(&u64) -> io::Result<Option<u64>>| -> io::Result<Vec<u128>> {
                let mut times = Vec::with_capacity(32);
                for block in trace[2048..].chunks(2048) {
                    let start = Instant::now();
                    for k in block {
                        assert_eq!(get(k)?, Some(k + 1));
                    }
                    times.push(start.elapsed().as_nanos());
                }
                Ok(times)
            };
        let mut times = if depth == 0 {
            measure(&mut view.adaptive_lookup())?
        } else {
            measure(&mut |k| view.get_with_cache_depth(k, depth))?
        };
        let after = view.stats();
        let total = times.iter().sum::<u128>() as f64;
        times.sort_unstable();
        println!(
            "{regime},65536,{:.3},{:.0},{:.1},{:.1},{},{},{}",
            total / 1e6,
            65536e9 / total,
            times[15] as f64 / 2048.,
            times[30] as f64 / 2048.,
            after.hits - before.hits,
            after.misses - before.misses,
            after.evictions - before.evictions
        );
    }
    Ok(())
}
