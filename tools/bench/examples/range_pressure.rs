//! Fixed encoded-page budget with mixed point and inclusive range traffic.
use persist_collections::{BinaryValue, CachePolicy, DurableBPlusTree, PageEviction, Postcard};
use std::{
    io::{self, Write},
    time::Instant,
};
const KIB: usize = 1024;
const BUDGET: usize = KIB * KIB;
const WIDTH: u64 = 32;
const SAMPLES: usize = 1000;
fn body(k: u64) -> BinaryValue {
    BinaryValue(k.to_le_bytes().repeat(KIB / 8))
}
fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    writeln!(
        out,
        "rows,hot,point_pct,trial,rank,policy,op,key,ns,hits,misses,evictions"
    )?;
    for n in [512, 2048, 8192, 32768u64] {
        let dir = tempfile::tempdir()?;
        let mut tree = DurableBPlusTree::<u64, BinaryValue, Postcard>::open(dir.path(), 1)?;
        tree.load_sorted(0, (0..n).map(|k| (k, body(k))))?;
        for hot in [false, true] {
            for pct in [0, 50, 90] {
                for trial in 0..10 {
                    let mut state = 482u32 + trial;
                    let mut draw = |limit: u64| {
                        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                        (u64::from(state) * limit) >> 32
                    };
                    let trace: Vec<_> = (0..2 * SAMPLES)
                        .map(|_| {
                            let point = draw(100) < pct;
                            // Hot scans target a fixed quarter of a cache budget.
                            let span = if hot && !point && draw(10) < 9 {
                                256
                            } else {
                                n
                            };
                            (point, draw(if point { n } else { span - WIDTH + 1 }))
                        })
                        .collect();
                    let mut order = ["bypass", "shared", "second", "priority", "combined"];
                    order.rotate_left(trial as usize % 5);
                    if trial >= 5 {
                        order.reverse();
                    }
                    for (rank, policy) in order.into_iter().enumerate() {
                        let mut filter = persist_collections::SecondTouchFilter::new(
                            (BUDGET / KIB).try_into().unwrap(),
                        );
                        let eviction = if matches!(policy, "priority" | "combined") {
                            PageEviction::BranchPriority
                        } else {
                            PageEviction::Fifo
                        };
                        let mut s = tree.read_session_with_eviction(
                            CachePolicy::All {
                                pages: usize::MAX,
                                bytes: BUDGET,
                            },
                            eviction,
                        )?;
                        for (i, &(point, k)) in trace.iter().enumerate() {
                            let before = s.stats();
                            let elapsed;
                            if point {
                                let start = Instant::now();
                                let v = s.get(&k)?;
                                elapsed = start.elapsed();
                                assert_eq!(v, Some(body(k)));
                            } else {
                                let last = k + WIDTH - 1;
                                let start = Instant::now();
                                let v = match policy {
                                    "bypass" => s.range(&k, &last)?,
                                    "shared" | "priority" => s.range_cached(&k, &last)?,
                                    "second" | "combined" => {
                                        s.range_with_admission(&k, &last, |a| filter.admit(a))?
                                    }
                                    _ => unreachable!(),
                                };
                                elapsed = start.elapsed();
                                assert!(v.into_iter().eq((k..=last).map(|x| (x, body(x)))));
                            }
                            let after = s.stats();
                            assert!(after.bytes <= BUDGET);
                            if i >= SAMPLES {
                                writeln!(
                                    out,
                                    "{n},{hot},{pct},{trial},{rank},{policy},{},{k},{},{},{},{}",
                                    if point { "point" } else { "range" },
                                    elapsed.as_nanos(),
                                    after.hits - before.hits,
                                    after.misses - before.misses,
                                    after.evictions - before.evictions
                                )?;
                            }
                        }
                    }
                }
            }
        }
        out.flush()?;
    }
    Ok(())
}
