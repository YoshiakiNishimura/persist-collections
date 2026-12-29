//! Warm snapshot plus staged inserts, replacements and tombstones.
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
use std::{collections::BTreeMap, env, io, time::Instant};
const ROWS: u64 = 65536;
fn main() -> io::Result<()> {
    let args: Vec<_> = env::args().collect();
    let mut db = DurableBPlusTree::<u64, u64, Postcard>::open(&args[1], 1)?;
    if args[2] == "build" {
        db.load_sorted(0, (0..ROWS).map(|i| (2 * i, i)))?;
        return Ok(());
    }
    let width: u64 = args[2].parse().unwrap();
    let stride: u64 = args[3].parse().unwrap();
    let first = ROWS - width;
    let last = first + 2 * width - 1;
    let mut expected: BTreeMap<_, _> = (0..ROWS).map(|i| (2 * i, i)).collect();
    let mut tx = db.begin_snapshot_write(CachePolicy::All {
        pages: 16384,
        bytes: 64 << 20,
    })?;
    if stride != 0 {
        for (j, i) in (0..ROWS).step_by(stride as usize).enumerate() {
            let k = 2 * i;
            match j % 3 {
                0 => {
                    tx.remove(k);
                    expected.remove(&k);
                }
                1 => {
                    tx.put(k, i + ROWS);
                    expected.insert(k, i + ROWS);
                }
                _ => {
                    tx.put(k + 1, i);
                    expected.insert(k + 1, i);
                }
            }
        }
    }
    let oracle: Vec<_> = expected
        .range(first..=last)
        .map(|(&k, &v)| (k, v))
        .collect();
    assert_eq!(tx.range(&first, &last)?, oracle);
    let mut times = Vec::new();
    for _ in 0..100 {
        let start = Instant::now();
        let rows = tx.range(&first, &last)?;
        times.push(start.elapsed().as_nanos());
        assert_eq!(rows, oracle);
    }
    times.sort_unstable();
    println!(
        "{},{},{},{}",
        oracle.len(),
        times.iter().sum::<u128>(),
        times[49],
        times[98]
    );
    Ok(())
}
