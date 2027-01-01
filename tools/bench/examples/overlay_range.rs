//! Warm snapshot plus staged inserts, replacements and tombstones.
use persist_bench::cast;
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
    let method = args.get(4).map(String::as_str);
    let mut expected: BTreeMap<_, _> = (0..if method.is_some() { 0 } else { ROWS })
        .map(|i| (2 * i, i))
        .collect();
    let mut tx = db.begin_snapshot_write(CachePolicy::All {
        pages: 16384,
        bytes: 64 << 20,
    })?;
    if stride != 0 {
        for (j, i) in (0..ROWS).step_by(cast::to_usize(stride)).enumerate() {
            let k = 2 * i;
            match j % 3 {
                0 => {
                    tx.remove(k);
                    if method.is_none() {
                        expected.remove(&k);
                    }
                }
                1 => {
                    tx.put(k, i + ROWS);
                    if method.is_none() {
                        expected.insert(k, i + ROWS);
                    }
                }
                _ => {
                    tx.put(k + 1, i);
                    if method.is_none() {
                        expected.insert(k + 1, i);
                    }
                }
            }
        }
    }
    if let Some(method) = method {
        let mut expected = (0u64, 0u64);
        let add = |acc: &mut (u64, u64), k: u64, v: u64| {
            acc.0 += 1;
            acc.1 = acc.1.rotate_left(7).wrapping_add(k).rotate_left(9) ^ v;
        };
        for i in first / 2..=last / 2 {
            let op = if stride != 0 && i.is_multiple_of(stride) {
                (i / stride) % 3
            } else {
                3
            };
            if op != 0 {
                add(&mut expected, 2 * i, if op == 1 { i + ROWS } else { i });
            }
            if op == 2 {
                add(&mut expected, 2 * i + 1, i);
            }
        }
        let mut times = Vec::new();
        for j in 0..=100 {
            let mut digest = (0, 0);
            let start = Instant::now();
            if method == "vec" {
                for (k, v) in tx.range(&first, &last)? {
                    add(&mut digest, k, v);
                }
            } else {
                let visit = |k, v| {
                    add(&mut digest, k, v);
                    Ok(())
                };
                match method {
                    "stream" => tx.try_visit_range(&first, &last, visit)?,
                    "direct" => tx.try_visit_range_with_window(&first, &last, 0, visit)?,
                    _ => panic!("unknown method"),
                }
            }
            let elapsed = start.elapsed().as_nanos();
            assert_eq!(digest, expected);
            if j > 0 {
                times.push(elapsed);
            }
        }
        times.sort_unstable();
        let status = std::fs::read_to_string("/proc/self/status")?;
        let peak = status
            .lines()
            .find_map(|l| l.strip_prefix("VmHWM:"))
            .unwrap()
            .split_whitespace()
            .next()
            .unwrap();
        println!(
            "{},{},{},{},{}",
            expected.0,
            times.iter().sum::<u128>(),
            times[49],
            times[98],
            peak
        );
        return Ok(());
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
