//! 256 operations shared by 1, 2, 4 or 8 concurrent clients. See src/bin/contend_native.rs for RocksDB and LMDB, and src/experiments/contention.rs.
use persist_bench::cast;
use persist_collections::admission;
use persist_collections::{
    AnchorSync, CachePolicy, ConcurrencyControl, DurableBPlusTree, Postcard,
};
use redb::{Database, Durability, ReadableDatabase, ReadableTable, TableDefinition};
use rusqlite::{Connection, TransactionBehavior};
use std::{
    io,
    path::Path,
    sync::{Arc, Barrier},
    thread,
    time::{Duration, Instant},
};
type Tree = DurableBPlusTree<u64, u64, Postcard>;
const TABLE: TableDefinition<u64, u64> = TableDefinition::new("counts");

fn run<C: Send>(clients: Vec<C>, hot: bool, inc: impl Fn(&mut C, u64) -> bool + Sync) {
    let gate = Barrier::new(clients.len() + 1);
    let width = clients.len();
    let steps = 256 / width;
    let epoch = std::sync::OnceLock::<Instant>::new();
    let schedule = std::env::var("PC_PERIOD_US").ok().map(|us| {
        let batch = std::env::var("PC_ARRIVALS")
            .unwrap()
            .parse::<usize>()
            .unwrap();
        assert!(batch > 0 && width.is_multiple_of(batch));
        (Duration::from_micros(us.parse().unwrap()), batch)
    });
    let (elapsed, mut times, retries) = thread::scope(|scope| {
        let jobs: Vec<_> = clients
            .into_iter()
            .enumerate()
            .map(|(id, mut db)| {
                let inc = &inc;
                let gate = &gate;
                let epoch = &epoch;
                scope.spawn(move || {
                    let k = if hot { 0 } else { id as u64 };
                    let mut seed = 17 + id as u64;
                    let mut times = Vec::with_capacity(steps);
                    let mut retries = 0;
                    let mut samples =
                        Vec::with_capacity(if schedule.is_some() { steps } else { 0 });
                    gate.wait();
                    for step in 0..steps {
                        // Keep the original deadline if this worker is still
                        // busy when a later request becomes due. Never drop it.
                        let seq = step * width + id;
                        let due = schedule.map(|(period, batch)| {
                            let due = *epoch.get().unwrap() + period * cast::to_u32(seq / batch);
                            while let Some(wait) = due.checked_duration_since(Instant::now()) {
                                if wait.is_zero() {
                                    break;
                                }
                                thread::sleep(wait);
                            }
                            due
                        });
                        let t = Instant::now();
                        let mut n = 0;
                        while !inc(&mut db, k) {
                            n += 1;
                            assert!(n < 1024);
                            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                            let cap = 100u64 << (n - 1).min(6);
                            thread::sleep(Duration::from_micros((seed >> 32) % (cap + 1)));
                        }
                        if let Some(due) = due {
                            let end = Instant::now();
                            let latency = end.duration_since(due).as_nanos();
                            times.push(latency);
                            samples.push((seq, t.duration_since(due).as_nanos(), latency));
                        } else {
                            times.push(t.elapsed().as_nanos());
                        }
                        retries += n;
                    }
                    (Instant::now(), times, retries, samples)
                })
            })
            .collect();
        let audit = std::env::var_os("PC_AUDIT").is_some();
        if audit {
            eprintln!("PC_BEGIN");
        }
        let start = Instant::now();
        epoch.set(start).unwrap();
        gate.wait();
        let mut end = start;
        let mut all = Vec::new();
        let mut retries = 0;
        for job in jobs {
            let (last, times, n, samples) = job.join().unwrap();
            for (seq, lag, latency) in samples {
                eprintln!("arrival,{seq},{lag},{latency}");
            }
            end = end.max(last);
            all.extend(times);
            retries += n;
        }
        if audit {
            eprintln!("PC_END");
        }
        ((end - start).as_nanos(), all, retries)
    });
    times.sort_unstable();
    println!(
        "{elapsed},{retries},{},{},{}",
        times[127], times[253], times[255]
    );
}
struct CounterFold(u64);
impl persist_collections::RangeFold<u64, u64, ()> for CounterFold {
    type Acc = (u64, u64, u64, Option<u64>);
    type Reply = u64;
    fn seed(&self, k: &u64, (): &()) -> Self::Acc {
        (*k, 0, 0, None)
    }
    fn step(&self, a: &mut Self::Acc, k: &u64, v: &u64) {
        assert_eq!(*k, a.1);
        a.1 += 1;
        a.2 += v;
        if *k == a.0 {
            a.3 = Some(*v);
        }
    }
    fn finish(&self, _: &u64, a: Self::Acc, (): ()) -> (u64, u64) {
        assert_eq!(a.1, self.0);
        (a.3.unwrap() + 1, a.2)
    }
}

struct CountSummary<'a>(u64, &'a std::cell::Cell<usize>);
impl persist_collections::IntervalSummary<u64, u64, ()> for CountSummary<'_> {
    type Summary = (u64, u64);
    type Reply = u64;
    fn empty(&self) -> Self::Summary {
        self.1.set(self.1.get() + 1);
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
    fn finish(&self, _: &u64, old: Option<&u64>, s: &Self::Summary, (): ()) -> (u64, u64) {
        assert_eq!(s.0, self.0);
        (*old.unwrap() + 1, s.1)
    }
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let dir = Path::new(&args[2]);
    let hot = args[3] == "hot";
    let n: usize = args.get(4).map_or(4, |x| x.parse().unwrap());
    assert!(matches!(n, 1 | 2 | 4 | 8));
    let expected = |k: u64| {
        if hot {
            if k == 0 { 256 } else { 0 }
        } else {
            256 / n as u64
        }
    };
    let pinned = std::env::var_os("PC_PIN").is_some();
    let streaming = std::env::var_os("PC_STREAM").is_some();
    let ranges = matches!(args[3].as_str(), "shared" | "partition");
    let shared = args[3] == "shared";
    let span = std::env::var("PC_RANGE_WIDTH").map_or(n as u64, |w| w.parse().unwrap());
    assert!(span >= n as u64);
    let stride = if ranges && !shared { span } else { 1 };
    let size = if ranges {
        span.checked_mul(n as u64).unwrap()
    } else {
        n as u64
    };
    let observations = std::sync::Mutex::new(Vec::new());
    let audit_replies = std::env::var_os("PC_REPLIES").is_some();
    assert!(!audit_replies || !ranges);
    let check_replies = || {
        let mut seen = observations.lock().unwrap();
        assert_eq!(seen.len(), 256);
        // Concurrent replies in one generation need not arrive in key order.
        seen.sort_unstable();
        let mut counts = vec![0u64; n];
        for &(_, key, next) in seen.iter() {
            counts[cast::to_usize(key)] += 1;
            assert_eq!(next, counts[cast::to_usize(key)]);
        }
        for (key, count) in counts.into_iter().enumerate() {
            assert_eq!(count, expected(key as u64));
        }
    };
    let final_value = |k: u64| {
        if k.is_multiple_of(stride) && k / stride < n as u64 {
            expected(k / stride)
        } else {
            0
        }
    };
    let verify_sums = || {
        if !ranges {
            return;
        }
        let mut seen = observations.lock().unwrap();
        assert_eq!(seen.len(), 256);
        seen.sort_unstable();
        let mut counts = vec![0u64; n];
        for (i, &(_, k, total)) in seen.iter().enumerate() {
            if shared {
                assert_eq!(total, i as u64);
            } else {
                let count = &mut counts[cast::to_usize(k / stride)];
                assert_eq!(total, *count);
                *count += 1;
            }
        }
    };
    let path = dir.join("db");
    let adapter = if args[1] == "auto-range" {
        use admission::{RangeAccess, RangePlan};
        assert!(ranges && pinned);
        let start = Instant::now();
        let accesses: Vec<_> = (0..n as u64)
            .map(|id| {
                let key = id * stride;
                let low = if shared { 0 } else { key };
                RangeAccess::new(low, low + span - 1, key).unwrap()
            })
            .collect();
        let plan = RangePlan::choose(&accesses);
        eprintln!("{plan:?},{}", start.elapsed().as_nanos());
        match plan {
            RangePlan::GroupedMvcc => "history",
            RangePlan::Ordered => "ordered-range",
        }
    } else {
        args[1].as_str()
    };
    match adapter {
        #[cfg(target_os = "linux")]
        "redo-group" | "pipeline-group" => {
            use persist_collections::{PipelinedRedo, RedoLimits, RedoTree, RedoUpdates};
            let limits = RedoLimits {
                keys: n,
                bytes: 4096,
            };
            macro_rules! measure {
                ($open:expr,$serve:ident) => {{
                    let open = $open;
                    let mut db = open();
                    db.load_sorted((0..n as u64).map(|k| (k, 0))).unwrap();
                    let (tx, rx) = RedoUpdates::<u64, u64, u64>::channel(n);
                    let server = thread::spawn(move || {
                        let groups = rx
                            .$serve(
                                &mut db,
                                16.try_into().unwrap(),
                                Duration::ZERO,
                                CachePolicy::Disabled,
                                |v, delta| {
                                    let next = v.unwrap() + delta;
                                    (next, next)
                                },
                            )
                            .unwrap();
                        (db, groups)
                    });
                    run(vec![tx; n], hot, |tx, k| {
                        let next = tx.apply(k, 1).unwrap();
                        assert!((1..=expected(k)).contains(&next));
                        true
                    });
                    let (mut db, groups) = server.join().unwrap();
                    let start = Instant::now();
                    db.checkpoint().unwrap();
                    let drain = start.elapsed().as_nanos();
                    drop(db);
                    let start = Instant::now();
                    let mut db = open();
                    eprintln!("{groups},{drain},{}", start.elapsed().as_nanos());
                    let mut get = {
                        let db = &mut db;
                        db.lookup(CachePolicy::Disabled).unwrap()
                    };
                    for k in 0..n as u64 {
                        assert_eq!(get(&k).unwrap(), Some(expected(k)));
                    }
                }};
            }
            if args[1] == "pipeline-group" {
                measure!(
                    || PipelinedRedo::<u64, u64, Postcard>::open(dir, 1, limits)
                        .unwrap()
                        .with_preparation(),
                    serve_pipelined
                );
            } else {
                measure!(
                    || RedoTree::<u64, u64, Postcard>::open_bounded(dir, 1, limits).unwrap(),
                    serve
                );
            }
        }
        "group" | "cow-group" | "pinned-group" => {
            let open = || {
                Tree::open(dir, 1)
                    .unwrap()
                    .with_anchor_sync(AnchorSync::Data)
            };
            let mut db = open();
            db.load_sorted(0, (0..n as u64).map(|k| (k, 0))).unwrap();
            let (tx, rx) = persist_collections::CowUpdates::<u64, u64, u64>::channel(n);
            let rx = if std::env::var_os("PC_GATHER_FIRST").is_some() {
                rx.with_gathering(persist_collections::UpdateGathering::BeforeStaging)
            } else {
                rx
            };
            let pinned = args[1] == "pinned-group";
            let mut observer = open();
            let mut pin = pinned.then(|| {
                observer
                    .begin_transaction(ConcurrencyControl::VersionHistory, CachePolicy::Disabled)
                    .unwrap()
            });
            if let Some(t) = pin.as_mut() {
                assert_eq!(t.get(&0).unwrap(), Some(0));
            }
            let cap = pinned
                .then(|| std::env::var("PC_HISTORY_LIMIT").ok())
                .flatten()
                .map(|s| s.parse().unwrap());
            let server = thread::spawn(move || {
                let transform = |v: Option<u64>, delta: u64| {
                    let next = v.unwrap() + delta;
                    (next, next)
                };
                let limit = 16.try_into().unwrap();
                match cap {
                    Some(bytes) => {
                        rx.serve_inline_history(&mut db, limit, Duration::ZERO, bytes, transform)
                    }
                    None => rx.serve(&mut db, limit, Duration::ZERO, transform),
                }
                .unwrap();
                db.generation()
            });
            run(vec![tx; n], hot, |tx, k| {
                let (g, next) = tx.apply(k, 1).unwrap();
                if audit_replies {
                    observations.lock().unwrap().push((g, k, next));
                }
                assert!((1..=expected(k)).contains(&next));
                true
            });
            if audit_replies {
                check_replies();
            }
            let generations = server.join().unwrap() - 1;
            let start = Instant::now();
            let db = open();
            if let Some(mut t) = pin {
                assert_eq!(t.get(&0).unwrap(), Some(0));
                assert_eq!(t.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
            }
            if args[1] == "group" || pinned {
                eprintln!("{generations}");
            } else {
                eprintln!("{generations},0,{}", start.elapsed().as_nanos());
            }
            for k in 0..n as u64 {
                assert_eq!(db.get(&k).unwrap(), Some(expected(k)));
            }
        }
        "ordered-range" => {
            assert!(ranges && pinned);
            let open = || {
                Tree::open(dir, 1)
                    .unwrap()
                    .with_anchor_sync(AnchorSync::Data)
            };
            let width = std::env::var("PC_FOLD_WIDTH")
                .ok()
                .map(|v| v.parse::<u64>().unwrap());
            let ahead = std::env::var("PC_FOLD_AHEAD")
                .ok()
                .map(|v| v.parse::<usize>().unwrap());
            assert!(
                (width.is_none() && (ahead.is_none() || std::env::var_os("PC_PLAN").is_some()))
                    || (shared && width.unwrap() >= n as u64)
            );
            let size = width.unwrap_or(size);
            let mut db = open();
            db.load_sorted(0, (0..size).map(|k| (k, 0))).unwrap();
            let mut observer = open();
            let mut pin = observer
                .begin_transaction(ConcurrencyControl::VersionHistory, CachePolicy::Disabled)
                .unwrap();
            assert!(
                pin.range(&0, &(size - 1))
                    .unwrap()
                    .into_iter()
                    .eq((0..size).map(|k| (k, 0)))
            );
            let (tx, rx) = persist_collections::CowRangeUpdates::channel(n);
            let rx = if std::env::var_os("PC_GATHER_FIRST").is_some() {
                rx.with_gathering(persist_collections::UpdateGathering::BeforeStaging)
            } else {
                rx
            };
            let inline = std::env::var("PC_HISTORY_LIMIT")
                .ok()
                .map(|v| v.parse().unwrap());
            let window =
                Duration::from_micros(std::env::var("PC_CERTIFY_US").unwrap().parse().unwrap());
            let server = thread::spawn(move || {
                if let Ok(plan) = std::env::var("PC_PLAN") {
                    use persist_collections::{
                        SummaryPlanner,
                        SummaryStrategy::{Incremental, Rescan},
                    };
                    let bytes = ahead.unwrap();
                    let mut planner = match plan.as_str() {
                        "scan" => SummaryPlanner::fixed(bytes, Rescan),
                        "delta" => SummaryPlanner::fixed(bytes, Incremental),
                        _ => SummaryPlanner::adaptive(bytes, plan.parse().unwrap()),
                    };
                    let scans = std::cell::Cell::new(0);
                    rx.serve_planned_summary(
                        &mut db,
                        n.try_into().unwrap(),
                        window,
                        inline,
                        &mut planner,
                        CountSummary(width.unwrap_or(span), &scans),
                    )
                    .unwrap();
                    assert_eq!(
                        planner.groups(Rescan) + planner.groups(Incremental),
                        db.generation() - 1
                    );
                    eprint!(
                        "{},{},{},",
                        scans.get(),
                        planner.groups(Incremental),
                        planner.switches()
                    );
                } else if std::env::var_os("PC_SUMMARY").is_some() {
                    let scans = std::cell::Cell::new(0);
                    rx.serve_summary(
                        &mut db,
                        n.try_into().unwrap(),
                        window,
                        inline,
                        ahead.unwrap(),
                        CountSummary(width.unwrap_or(span), &scans),
                    )
                    .unwrap();
                    assert_eq!(scans.get() as u64, db.generation() - 1);
                } else if let Some(bytes) = ahead {
                    rx.serve_fold(
                        &mut db,
                        n.try_into().unwrap(),
                        window,
                        inline,
                        bytes,
                        CounterFold(size),
                    )
                    .unwrap();
                } else {
                    rx.serve(
                        &mut db,
                        n.try_into().unwrap(),
                        window,
                        inline,
                        |key, rows, ()| {
                            if width.is_some() {
                                use persist_collections::RangeFold;
                                let fold = CounterFold(size);
                                let mut acc = fold.seed(key, &());
                                for (k, v) in rows {
                                    fold.step(&mut acc, &k, &v);
                                }
                                return fold.finish(key, acc, ());
                            }
                            assert_eq!(rows.len() as u64, span);
                            let next = rows.iter().find(|(k, _)| k == key).unwrap().1 + 1;
                            (next, rows.iter().map(|(_, v)| *v).sum::<u64>())
                        },
                    )
                    .unwrap();
                }
                db.generation()
            });
            run(vec![tx; n], false, |client, id| {
                let k = id * stride;
                let lo = if shared { 0 } else { k };
                let (g, total) = client
                    .apply(lo, lo + width.unwrap_or(span) - 1, k, ())
                    .unwrap();
                observations.lock().unwrap().push((total, k, g));
                true
            });
            let generation = server.join().unwrap();
            let mut seen = observations.into_inner().unwrap();
            assert_eq!(seen.len(), 256);
            seen.sort_unstable();
            let mut counts = vec![0; n];
            let mut previous = 1;
            for (i, (total, k, g)) in seen.into_iter().enumerate() {
                if shared {
                    assert_eq!(total, i as u64);
                    assert!((previous..=previous + 1).contains(&g));
                    previous = g;
                } else {
                    let count = &mut counts[cast::to_usize(k / stride)];
                    assert_eq!(total, *count);
                    *count += 1;
                }
            }
            if shared {
                assert_eq!(generation, previous);
            }
            assert!(
                pin.range(&0, &(size - 1))
                    .unwrap()
                    .into_iter()
                    .eq((0..size).map(|k| (k, 0)))
            );
            pin.rollback();
            drop(observer);
            let db = open();
            assert_eq!(db.generation(), generation);
            assert!(
                db.range(&0, &(size - 1))
                    .unwrap()
                    .into_iter()
                    .eq((0..size).map(|k| (k, final_value(k))))
            );
            if width.is_some() {
                eprintln!("{}", generation - 1);
            }
        }
        "pc" | "history" => {
            let strategy = if args[1] == "pc" {
                ConcurrencyControl::KeyRange
            } else {
                ConcurrencyControl::VersionHistory
            };
            let open = || {
                Tree::open(dir, 1)
                    .unwrap()
                    .with_anchor_sync(AnchorSync::Data)
            };
            let inline = std::env::var("PC_HISTORY_LIMIT")
                .ok()
                .map(|s| s.parse().unwrap());
            let placement = match std::env::var("PC_HISTORY_CEILING") {
                Ok(raw) => persist_collections::HistoryPlacement::Inline {
                    limit: inline.expect("PC_HISTORY_LIMIT required"),
                    ceiling: raw.parse().unwrap(),
                },
                Err(_) => inline.into(),
            };
            let latest = std::env::var("PC_CAPTURE").as_deref() == Ok("one");
            open().load_sorted(0, (0..size).map(|k| (k, 0))).unwrap();
            let mut observer = pinned.then(open);
            let mut pin = observer.as_mut().map(|db| {
                db.begin_transaction(ConcurrencyControl::VersionHistory, CachePolicy::Disabled)
                    .unwrap()
            });
            if let Some(t) = pin.as_mut() {
                for k in 0..size {
                    assert_eq!(t.get(&k).unwrap(), Some(0));
                }
            }
            let window = std::env::var("PC_CERTIFY_US")
                .ok()
                .map(|v| Duration::from_micros(v.parse().unwrap()));
            let gate = std::env::var_os("PC_ADMISSION")
                .map(|_| Arc::new(admission::Admission::<u64>::default()));
            let scan = std::env::var("PC_MVCC_SCAN").unwrap_or_default();
            use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
            let probes = AtomicUsize::new(0);
            let peak = AtomicUsize::new(0);
            let signal = gate.clone();
            let (sender, server) = if let Some(window) = window {
                let (sender, rx) = persist_collections::CowTransactions::channel(open(), n);
                (
                    Some(sender),
                    Some(thread::spawn(move || {
                        use persist_collections::{CertificationWindow, ConflictReply};
                        let policy = if std::env::var_os("PC_ADAPT_WINDOW").is_some() {
                            CertificationWindow::ConflictAware(window)
                        } else {
                            CertificationWindow::Fixed(window)
                        };
                        let notify = if std::env::var_os("PC_DEFER_CONFLICT").is_some() {
                            ConflictReply::AfterPublication
                        } else {
                            ConflictReply::Immediate
                        };
                        if let Ok(mode) = std::env::var("PC_FEEDBACK") {
                            let gate = signal.unwrap();
                            if let Ok(cap) = std::env::var("PC_BURST_US") {
                                return Some(
                                    rx.serve_adaptive(
                                        n.try_into().unwrap(),
                                        window,
                                        Duration::from_micros(cap.parse().unwrap()),
                                        notify,
                                        placement,
                                        || gate.blocked(),
                                    )
                                    .unwrap(),
                                );
                            }
                            let elapsed = rx
                                .serve_with_admission(
                                    n.try_into().unwrap(),
                                    policy,
                                    notify,
                                    placement,
                                    || {
                                        let count = gate.blocked();
                                        if mode == "on" { count } else { 0 }
                                    },
                                )
                                .unwrap();
                            Some(elapsed)
                        } else {
                            rx.serve_with(n.try_into().unwrap(), policy, notify, placement)
                                .unwrap();
                            None
                        }
                    })),
                )
            } else {
                (None, None)
            };
            let stats = std::env::var_os("PC_CERT_STATS")
                .map(|_| std::sync::Mutex::new(std::collections::BTreeMap::new()));

            run((0..n).map(|_| open()).collect(), hot, |db, k| {
                let k = k * stride;
                let _permit = gate.as_ref().map(|g| {
                    let low = if shared { 0 } else { k };
                    let permit = g
                        .enter(low, if ranges { low + span - 1 } else { k }, k)
                        .unwrap();
                    probes.fetch_add(permit.comparisons(), Relaxed);
                    peak.fetch_max(permit.depth(), Relaxed);
                    permit
                });
                let attempt = if latest {
                    db.begin_latest_transaction(strategy, CachePolicy::Disabled)
                } else {
                    db.refresh().unwrap();
                    db.begin_transaction(strategy, CachePolicy::Disabled)
                };
                let mut tx = match attempt {
                    Ok(tx) => tx,
                    Err(e) if e.kind() == io::ErrorKind::WouldBlock => return false,
                    Err(e) => panic!("{e}"),
                };
                let (next, total) = if ranges && !scan.is_empty() {
                    let start = if shared { 0 } else { k };
                    let end = start + span - 1;
                    let mut next = start;
                    let mut sum = 0;
                    let mut value = None;
                    let mut step = |key, v| {
                        assert_eq!(key, next);
                        next += 1;
                        sum += v;
                        if key == k {
                            value = Some(v);
                        }
                        Ok(())
                    };
                    match scan.as_str() {
                        "default" => tx.try_visit_range(&start, &end, &mut step),
                        "direct" => tx.try_visit_range_with_window(&start, &end, 0, &mut step),
                        _ => panic!("invalid scan"),
                    }
                    .unwrap();
                    assert_eq!(next - start, span);
                    (value.unwrap() + 1, sum)
                } else if ranges {
                    let start = if shared { 0 } else { k };
                    let rows = tx.range(&start, &(start + span - 1)).unwrap();
                    assert_eq!(rows.len() as u64, span);
                    (
                        rows[cast::to_usize(k - start)].1 + 1,
                        rows.iter().map(|(_, v)| *v).sum::<u64>(),
                    )
                } else {
                    (tx.get(&k).unwrap().unwrap() + 1, 0)
                };

                tx.put(k, next);
                let outcome = if let Some(client) = &sender {
                    if ranges {
                        tx.commit_grouped_ranges(client)
                    } else {
                        tx.commit_grouped(client)
                    }
                } else if inline.is_some() {
                    tx.commit_with_history(placement)
                } else {
                    tx.commit()
                };
                match outcome {
                    Ok(g) => {
                        if audit_replies {
                            observations.lock().unwrap().push((g, k, next));
                        }
                        if ranges {
                            observations.lock().unwrap().push((g, k, total));
                        }
                        if let Some(stats) = &stats {
                            *stats.lock().unwrap().entry(g).or_insert(0usize) += 1;
                        }
                        true
                    }
                    Err(e) if e.kind() == io::ErrorKind::WouldBlock => false,
                    Err(e) => panic!("{e}"),
                }
            });
            drop(sender);
            if audit_replies {
                check_replies();
            }
            if ranges {
                let mut seen = observations.lock().unwrap();
                seen.sort_unstable();
                let mut counts = vec![0u64; n];
                for (i, (g, k, total)) in seen.iter().copied().enumerate() {
                    if shared {
                        assert_eq!(g, i as u64 + 2);
                        assert_eq!(total, i as u64);
                    } else {
                        let count = &mut counts[cast::to_usize(k / stride)];
                        assert_eq!(total, *count);
                        *count += 1;
                    }
                }
            }
            let gathering = server.and_then(|s| s.join().unwrap());
            if let Some(stats) = stats {
                let groups = stats.into_inner().unwrap();
                let mut hist = [0; 8];
                for count in groups.values() {
                    hist[*count - 1] += 1;
                }
                assert_eq!(groups.len() as u64, open().generation() - 1);
                eprintln!("{}", hist.map(|v| v.to_string()).join(","));
                if let Some(g) = gate {
                    eprintln!(
                        "{}",
                        [probes.load(Relaxed), g.blocked(), peak.load(Relaxed)]
                            .map(|v| v.to_string())
                            .join(",")
                    );
                    if let Some(elapsed) = gathering {
                        eprintln!("{}", elapsed.as_nanos());
                    }
                }
            }
            if let Some(mut t) = pin {
                for k in 0..size {
                    assert_eq!(t.get(&k).unwrap(), Some(0));
                }
                t.rollback();
            }
            drop(observer);
            let db = open();
            if std::env::var_os("PC_LAYOUT_REPORT").is_some() {
                let groups = db.generation() - 1;
                let deltas = std::fs::read_dir(dir.join("history"))
                    .unwrap()
                    .map(|entry| entry.unwrap().path())
                    .filter(|p| p.extension().is_some_and(|e| e == "delta"))
                    .count();
                assert!(deltas as u64 <= groups);
                let bytes = std::fs::metadata(dir.join("pages.0")).unwrap().len();
                eprintln!("layout,{groups},{deltas},{bytes}");
            }
            for k in 0..size {
                assert_eq!(db.get(&k).unwrap(), Some(final_value(k)));
            }
        }
        "sqlite" | "sqlite-wal" => {
            let open = || {
                let db = Connection::open(&path).unwrap();
                db.busy_timeout(Duration::from_secs(60)).unwrap();
                db.execute_batch("PRAGMA synchronous=FULL;").unwrap();
                db
            };
            {
                let db = open();
                let mode = if args[1] == "sqlite-wal" || pinned {
                    "wal"
                } else {
                    "delete"
                };
                let actual: String = db
                    .query_row(&format!("PRAGMA journal_mode={mode}"), [], |r| r.get(0))
                    .unwrap();
                assert_eq!(actual, mode);
                db.execute_batch("BEGIN; CREATE TABLE counts(k INTEGER PRIMARY KEY,v INTEGER);")
                    .unwrap();
                for k in 0..size {
                    db.execute("INSERT INTO counts VALUES (?1,0)", [cast::to_i64(k)])
                        .unwrap();
                }
                db.execute_batch("COMMIT;").unwrap();
            }
            let observer = pinned.then(open);
            let verify = || {
                if let Some(db) = &observer {
                    for k in 0..size {
                        assert_eq!(
                            db.query_row(
                                "SELECT v FROM counts WHERE k=?1",
                                [cast::to_i64(k)],
                                |r| r.get::<_, i64>(0)
                            )
                            .unwrap(),
                            0
                        );
                    }
                }
            };
            if let Some(db) = &observer {
                db.execute_batch("BEGIN").unwrap();
            }
            verify();
            run((0..n as u64).map(|_| open()).collect(), hot, |db, k| {
                let tx = db
                    .transaction_with_behavior(TransactionBehavior::Immediate)
                    .unwrap();
                let k = k * stride;
                let (v, total) = if ranges && streaming {
                    let start = if shared { 0 } else { k };
                    let (count,sum,value):(i64,i64,i64)=tx.query_row(
                        "SELECT COUNT(*),SUM(v),MAX(CASE WHEN k=?3 THEN v END) FROM counts WHERE k BETWEEN ?1 AND ?2",
                        [start,start+span-1,k].map(|x|i64::try_from(x).unwrap()),|row|Ok((row.get(0)?,row.get(1)?,row.get(2)?))).unwrap();
                    assert_eq!(cast::to_u64(count), span);
                    (value, u64::try_from(sum).unwrap())
                } else if ranges {
                    let start = if shared { 0 } else { k };
                    let mut query = tx
                        .prepare("SELECT v FROM counts WHERE k BETWEEN ?1 AND ?2 ORDER BY k")
                        .unwrap();
                    let rows = query
                        .query_map([cast::to_i64(start), cast::to_i64(start + span - 1)], |r| {
                            r.get::<_, i64>(0)
                        })
                        .unwrap()
                        .collect::<Result<Vec<_>, _>>()
                        .unwrap();
                    assert_eq!(rows.len() as u64, span);
                    (
                        rows[cast::to_usize(k - start)],
                        cast::to_u64(rows.iter().sum::<i64>()),
                    )
                } else {
                    (
                        tx.query_row("SELECT v FROM counts WHERE k=?1", [cast::to_i64(k)], |r| {
                            r.get(0)
                        })
                        .unwrap(),
                        0,
                    )
                };
                assert_eq!(
                    tx.execute(
                        "UPDATE counts SET v=?1 WHERE k=?2",
                        [v + 1, cast::to_i64(k)]
                    )
                    .unwrap(),
                    1
                );
                tx.commit().unwrap();
                if ranges {
                    observations.lock().unwrap().push((total, k, total));
                }
                true
            });
            verify_sums();
            verify();
            drop(observer);
            let db = open();
            for k in 0..size {
                assert_eq!(
                    db.query_row("SELECT v FROM counts WHERE k=?1", [cast::to_i64(k)], |r| {
                        r.get::<_, i64>(0)
                    })
                    .unwrap(),
                    cast::to_i64(final_value(k))
                );
            }
        }
        "redb" => {
            let db = Arc::new(Database::create(&path).unwrap());
            let tx = db.begin_write().unwrap();
            {
                let mut tab = tx.open_table(TABLE).unwrap();
                for k in 0..size {
                    tab.insert(k, 0).unwrap();
                }
            }
            tx.commit().unwrap();
            let observer = pinned.then(|| db.begin_read().unwrap());
            let verify = || {
                if let Some(tx) = &observer {
                    let tab = tx.open_table(TABLE).unwrap();
                    for k in 0..size {
                        assert_eq!(tab.get_owned(k).unwrap().unwrap().value(), 0);
                    }
                }
            };
            verify();
            run(vec![db.clone(); n], hot, |db, k| {
                let k = k * stride;
                let mut total = 0;
                let mut tx = db.begin_write().unwrap();
                tx.set_durability(Durability::Immediate).unwrap();
                {
                    let mut tab = tx.open_table(TABLE).unwrap();
                    let v = if ranges && streaming {
                        let start = if shared { 0 } else { k };
                        let mut value = None;
                        let mut next = start;
                        for row in tab.range(start..=start + span - 1).unwrap() {
                            let (key, v) = row.unwrap();
                            assert_eq!(key.value(), next);
                            total += v.value();
                            if next == k {
                                value = Some(v.value());
                            }
                            next += 1;
                        }
                        assert_eq!(next - start, span);
                        value.unwrap()
                    } else if ranges {
                        let start = if shared { 0 } else { k };
                        let rows = tab
                            .range(start..=start + span - 1)
                            .unwrap()
                            .map(|e| e.unwrap().1.value())
                            .collect::<Vec<_>>();
                        assert_eq!(rows.len() as u64, span);
                        total = rows.iter().sum::<u64>();
                        rows[cast::to_usize(k - start)]
                    } else {
                        tab.get(k).unwrap().unwrap().value()
                    };
                    tab.insert(k, v + 1).unwrap();
                }
                tx.commit().unwrap();
                if ranges {
                    observations.lock().unwrap().push((total, k, total));
                }
                true
            });
            verify_sums();
            verify();
            drop(observer);
            drop(db);
            let db = Database::open(&path).unwrap();
            let tx = db.begin_read().unwrap();
            let tab = tx.open_table(TABLE).unwrap();
            for k in 0..size {
                assert_eq!(tab.get_owned(k).unwrap().unwrap().value(), final_value(k));
            }
        }
        _ => panic!("unknown engine"),
    }
}
