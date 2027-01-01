//! Run one controller through repeated and changing interval phases.
use persist_collections::{
    AnchorSync, CachePolicy, ConcurrencyControl, CowRangeUpdates, DurableBPlusTree,
    IntervalSummary, Postcard, SummaryPlanner,
    SummaryStrategy::{Incremental, Rescan},
    UpdateGathering,
};
use std::{
    env, io,
    sync::Barrier,
    sync::atomic::{AtomicUsize, Ordering},
    thread,
    time::{Duration, Instant},
};

const WAVES: usize = 32;
const WIDE: u64 = 65536;
struct Counter(AtomicUsize);
impl IntervalSummary<u64, u64, u64> for &Counter {
    type Summary = (u64, u64);
    type Reply = u64;
    fn empty(&self) -> Self::Summary {
        self.0.fetch_add(1, Ordering::Relaxed);
        (0, 0)
    }
    fn add(&self, s: &mut Self::Summary, _: &u64, v: &u64) {
        s.0 += 1;
        s.1 += v;
    }
    fn remove(&self, s: &mut Self::Summary, _: &u64, v: &u64) {
        s.0 -= 1;
        s.1 -= v;
    }
    fn finish(&self, _: &u64, old: Option<&u64>, s: &Self::Summary, width: u64) -> (u64, u64) {
        assert_eq!(s.0, width);
        (old.unwrap() + 1, s.1)
    }
}
fn main() -> io::Result<()> {
    let args: Vec<_> = env::args().collect();
    let sweep = args.get(5).is_some_and(|v| v == "overlap");
    let clients: usize = if sweep { 2 } else { 4 };
    let rows = if sweep { 2 * WIDE } else { WIDE };
    let base = if sweep { WIDE - 2 } else { 0 };
    let ahead = 16 * 1024;
    let probe = args[3].parse().unwrap();
    let mut planner = match args[2].as_str() {
        "scan" => SummaryPlanner::fixed(ahead, Rescan),
        "slide" => SummaryPlanner::fixed(ahead, Incremental).with_sliding(),
        "stable-slide" => {
            SummaryPlanner::stable(ahead, probe, args[4].parse().unwrap()).with_sliding()
        }
        "delta" => SummaryPlanner::fixed(ahead, Incremental),
        "auto" => SummaryPlanner::adaptive(ahead, probe),
        "stable" => SummaryPlanner::stable(ahead, probe, args[4].parse().unwrap()),
        _ => panic!(),
    };
    let open = || {
        DurableBPlusTree::<u64, u64, Postcard>::open(&args[1], 1)
            .map(|db| db.with_anchor_sync(AnchorSync::Data))
    };
    let mut db = open()?;
    db.load_sorted(0, (0..rows).map(|i| (i, 0)))?;
    let mut observer = open()?;
    let mut pin =
        observer.begin_transaction(ConcurrencyControl::VersionHistory, CachePolicy::Disabled)?;
    assert_eq!(pin.get(&base)?, Some(0));
    let mut committed = 0;
    let phases: &[&str] = if sweep {
        &["95", "75", "60", "50", "40", "25", "5"]
    } else {
        &["small", "wide", "changing", "wide_again", "small_again"]
    };
    for &phase in phases {
        let count = Counter(AtomicUsize::new(0));
        let start_groups = db.generation();
        let start_delta = planner.groups(Incremental);
        let start_switch = planner.switches();
        let (tx, rx) = CowRangeUpdates::channel(clients);
        let barrier = Barrier::new(clients + 1);
        let wave = Barrier::new(clients);
        let (wall, mut times, mut totals) = thread::scope(|scope| {
            let server = scope.spawn(|| {
                rx.with_gathering(UpdateGathering::BeforeStaging)
                    .serve_planned_summary(
                        &mut db,
                        clients.try_into().unwrap(),
                        Duration::from_micros(180),
                        Some(4096.try_into().unwrap()),
                        &mut planner,
                        &count,
                    )
            });
            let jobs: Vec<_> = (0..clients as u64)
                .map(|id| {
                    let client = tx.clone();
                    let barrier = &barrier;
                    let wave = &wave;
                    scope.spawn(move || {
                        let width = match phase {
                            "changing" => WIDE - id,
                            "small" | "small_again" => clients as u64,
                            _ => WIDE,
                        };
                        let lo = if sweep {
                            id * WIDE * (100 - phase.parse::<u64>().unwrap()) / 100
                        } else {
                            0
                        };
                        let mut records = Vec::with_capacity(WAVES);
                        barrier.wait();
                        for _ in 0..WAVES {
                            wave.wait();
                            let start = Instant::now();
                            let (_, total) =
                                client.apply(lo, lo + width - 1, base + id, width).unwrap();
                            records.push((start.elapsed().as_nanos(), total));
                        }
                        (Instant::now(), records)
                    })
                })
                .collect();
            drop(tx);
            let start = Instant::now();
            barrier.wait();
            let mut end = start;
            let mut times = Vec::new();
            let mut totals = Vec::new();
            for job in jobs {
                let (last, records) = job.join().unwrap();
                end = end.max(last);
                for (t, v) in records {
                    times.push(t);
                    totals.push(v);
                }
            }
            server.join().unwrap().unwrap();
            ((end - start).as_nanos(), times, totals)
        });
        totals.sort_unstable();
        let next = committed + (clients * WAVES) as u64;
        assert!(totals.into_iter().eq(committed..next));
        committed = next;
        times.sort_unstable();
        println!(
            "{phase},{wall},{},{},{},{},{},{}",
            times[(times.len() - 1) / 2],
            times[(times.len() * 99).div_ceil(100) - 1],
            db.generation() - start_groups,
            count.0.load(Ordering::Relaxed),
            planner.groups(Incremental) - start_delta,
            planner.switches() - start_switch
        );
    }
    assert!(
        pin.range(&0, &(rows - 1))?
            .into_iter()
            .eq((0..rows).map(|k| (k, 0)))
    );
    pin.rollback();
    drop(observer);
    drop(db);
    assert!(
        open()?
            .range(&0, &(rows - 1))?
            .into_iter()
            .eq((0..rows).map(|k| (
                k,
                if (base..base + clients as u64).contains(&k) {
                    committed / clients as u64
                } else {
                    0
                }
            )))
    );
    Ok(())
}
