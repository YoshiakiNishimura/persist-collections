use persist_bench::cast;
use persist_collections::{
    CachePolicy, DurableBPlusTree, Postcard,
    result_cache::{
        Group, Plan,
        Replacement::{Fifo, Lru},
    },
};
use std::{io, sync::Barrier, time::Instant};
fn main() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1)?;
    db.load_sorted(0, (0..65536).map(|k| (k, k + 1)))?;
    let plans = [
        ("serial", Plan::Bypass),
        ("direct", Plan::Bypass),
        ("bypass", Plan::Bypass),
        ("auto", Plan::Bypass),
        ("local_fifo", Plan::Local(Fifo)),
        ("local", Plan::Local(Lru)),
        ("shared", Plan::Shared(Lru)),
        ("fifo", Plan::Shared(Fifo)),
    ];
    println!("workload,run,plan,ops,ns,p99_ns,hits,misses,evictions");
    for (label, keys) in [("hot", 256), ("wide", 65536), ("independent", 65536)] {
        for round in 0..plans.len() * 4 {
            for j in 0..plans.len() {
                let (name, plan) = plans[(round
                    + if (round / plans.len()).is_multiple_of(2) {
                        j
                    } else {
                        plans.len() - 1 - j
                    })
                    % plans.len()];
                let group = Group::parallel(
                    &db,
                    CachePolicy::Branches {
                        pages: 4096,
                        bytes: 4 << 20,
                    },
                    (if name == "serial" { 1usize } else { 2 })
                        .try_into()
                        .unwrap(),
                    1024,
                )?;
                let barrier = Barrier::new(2);
                let (elapsed, mut times, h, m, e) = std::thread::scope(|s| {
                    let handles: Vec<_> = (0..2)
                        .map(|worker| {
                            let mut direct = (name == "direct").then(|| {
                                db.read_session(CachePolicy::Branches {
                                    pages: 4096,
                                    bytes: 4 << 20,
                                })
                                .unwrap()
                            });
                            let group = &group;
                            let barrier = &barrier;
                            s.spawn(move || {
                                let mut reader = group.reader_on(cast::to_usize(worker), plan, 512);
                                let mut seed =
                                    17u64 + if label == "independent" { worker } else { 0 };
                                let mut latencies = Vec::with_capacity(8192);
                                barrier.wait();
                                let start = Instant::now();
                                let mut totals = reader.sample();
                                let mut window = start;
                                for i in 1..=8192 {
                                    seed = seed
                                        .wrapping_mul(6_364_136_223_846_793_005)
                                        .wrapping_add(1);
                                    let k = (seed >> 32) % keys;
                                    let t = Instant::now();
                                    let v = if let Some(view) = direct.as_mut() {
                                        view.get(&k)
                                    } else {
                                        reader.get(&k)
                                    }
                                    .unwrap();
                                    latencies.push(t.elapsed().as_nanos());
                                    assert_eq!(v, Some(k + 1));
                                    if i % 512 == 0 && name == "auto" {
                                        let sample = reader.sample();
                                        totals.hits += sample.hits;
                                        totals.misses += sample.misses;
                                        totals.evictions += sample.evictions;
                                        reader.adapt_latency(window.elapsed(), 0);
                                        window = Instant::now();
                                    }
                                }
                                (
                                    start,
                                    start.elapsed(),
                                    latencies,
                                    if name == "auto" {
                                        totals
                                    } else {
                                        reader.sample()
                                    },
                                )
                            })
                        })
                        .collect();
                    let mut results = handles.into_iter().map(|h| h.join().unwrap());
                    let (a, b, mut times, x) = results.next().unwrap();
                    let (c, d, other, y) = results.next().unwrap();
                    times.extend(other);
                    (
                        ((a + b).max(c + d) - a.min(c)).as_nanos(),
                        times,
                        x.hits + y.hits,
                        x.misses + y.misses,
                        x.evictions + y.evictions,
                    )
                });
                times.sort_unstable();
                println!(
                    "{label},{round},{name},{},{elapsed},{},{h},{m},{e}",
                    times.len(),
                    times[times.len() * 99 / 100]
                );
            }
        }
    }
    Ok(())
}
