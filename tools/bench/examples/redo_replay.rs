//! Linux: exit after acknowledged groups, reopen in a new process and verify.
use persist_collections::{CachePolicy, Postcard, RedoLimits, RedoTree};
use std::{path::Path, time::Instant};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const BASE: u64 = 100_000;
const INSERTS: u64 = 1024;
fn key(i: u64) -> u64 {
    (i * 7919 + 17) % BASE
}
fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().collect();
    let dir = Path::new(&args[1]);
    let limit: usize = args[2].parse()?;
    let limits = RedoLimits {
        keys: limit,
        bytes: 64 * 1024,
    };
    let t = Instant::now();
    let mut db = RedoTree::<u64, u64, Postcard>::open_bounded(dir, 1, limits)?;
    let elapsed = t.elapsed().as_nanos();
    if args[3] == "exit" || args[3] == "cycles" {
        db.load_sorted((0..BASE).map(|k| (2 * k, k * 31 + 7)))?;
        if args[3] == "cycles" {
            let mut timings = Vec::new();
            let total = 8 * INSERTS;
            let wall = Instant::now();
            for start in (0..total).step_by(128) {
                let t = Instant::now();
                db.put_group(
                    (start..start + 128)
                        .map(|i| (key(i) * 2 + 1, key(i) * 31 + 8))
                        .collect(),
                )?;
                timings.push(t.elapsed().as_nanos());
            }
            let t = Instant::now();
            db.checkpoint()?;
            let drain = t.elapsed().as_nanos();
            let elapsed = wall.elapsed().as_nanos();
            drop(db);
            let reopened = RedoTree::<u64, u64, Postcard>::open_bounded(dir, 1, limits)?;
            assert_eq!(reopened.pending_usage()?, (0, 0));
            let mut get = reopened.lookup(CachePolicy::Branches {
                pages: 4096,
                bytes: 4 << 20,
            })?;
            for i in 0..BASE {
                assert_eq!(get(&(2 * i))?, Some(i * 31 + 7));
            }
            for i in 0..total {
                assert_eq!(get(&(2 * key(i) + 1))?, Some(key(i) * 31 + 8));
            }
            println!("{elapsed},{drain}");
            for ns in timings {
                println!("{ns}");
            }
            return Ok(());
        }
        for start in (0..INSERTS).step_by(128) {
            db.put_group(
                (start..start + 128)
                    .map(|i| (key(i) * 2 + 1, key(i) * 31 + 8))
                    .collect(),
            )?;
        }
        // No explicit checkpoint and no Drop after the last ack.
        std::process::exit(42);
    }
    assert_eq!(args[3], "verify");
    let (keys, bytes) = db.pending_usage()?;
    assert_eq!(keys, limit);
    let mut lookup = db.lookup(CachePolicy::Branches {
        pages: 4096,
        bytes: 4 << 20,
    })?;
    let mut latencies = Vec::new();
    for i in 0..INSERTS {
        for bit in [0, 1] {
            let k = key(i) * 2 + bit;
            let t = Instant::now();
            let got = lookup(&k)?;
            latencies.push(t.elapsed().as_nanos());
            assert_eq!(got, Some(key(i) * 31 + 7 + bit));
        }
    }
    for i in 0..BASE {
        assert_eq!(lookup(&(2 * i))?, Some(i * 31 + 7));
    }
    latencies.sort_unstable();
    println!(
        "{elapsed},{keys},{bytes},{},{}",
        latencies[1023], latencies[2027]
    );
    Ok(())
}
