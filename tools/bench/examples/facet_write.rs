//! Synthetic single-writer registration with one local durable commit per item.
use persist_bench::cast;
use persist_collections::{CachePolicy, RedoTree};
use persist_collections::{DurableBPlusTree, MapChange, Postcard};
use rusqlite::{Connection, TransactionBehavior};
use std::{io, time::Instant};
type Tree = DurableBPlusTree<u64, Vec<u8>, Postcard>;
type Row = (u64, Vec<u8>);
const REQUEST: u64 = 1 << 40;
const POST: u64 = 1 << 48;
fn item(id: u64) -> Vec<Row> {
    let mut s = id + 17;
    let mut next = || {
        s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        s >> 32
    };
    let body = (0..1024).map(|_| cast::low_u8(next())).collect();
    let mut rows = vec![(id, body), (REQUEST + id, id.to_le_bytes().to_vec())];
    let pair = next() % 32;
    let tag = next() % 8;
    for p in [pair, (pair + 11) % 32] {
        for t in [tag, (tag + 1) % 8, (tag + 5) % 8] {
            rows.push((POST + ((p * 8 + t) << 32) + id, vec![]));
        }
    }
    rows
}
fn publish(t: &mut Tree, rows: Vec<Row>) -> io::Result<()> {
    let g = t.generation();
    for (k, _) in &rows[..2] {
        if t.get(k)?.is_some() {
            return Err(io::ErrorKind::AlreadyExists.into());
        }
    }
    t.publish(
        g,
        rows.into_iter()
            .map(|(key, value)| MapChange::Associate { key, value }),
    )?;
    Ok(())
}
fn insert(c: &mut Connection, rows: Vec<Row>) -> rusqlite::Result<()> {
    let tx = c.transaction_with_behavior(TransactionBehavior::Immediate)?;
    {
        let mut stmt = tx.prepare_cached("INSERT INTO kv VALUES(?,?)")?;
        for (k, v) in rows {
            stmt.execute((cast::to_i64(k), v))?;
        }
    }
    tx.commit()
}
#[cfg(feature = "binary-probe")]
type Payload = persist_collections::BinaryValue;
#[cfg(not(feature = "binary-probe"))]
type Payload = Vec<u8>;
type Redo = RedoTree<u64, Payload, Postcard>;
#[cfg(feature = "binary-probe")]
fn body(v: Payload) -> Vec<u8> {
    v.0
}
#[cfg(not(feature = "binary-probe"))]
fn body(v: Payload) -> Vec<u8> {
    v
}
#[cfg(feature = "binary-probe")]
fn encode(rows: Vec<Row>) -> Vec<(u64, Payload)> {
    rows.into_iter()
        .map(|(k, v)| (k, persist_collections::BinaryValue(v)))
        .collect()
}
#[cfg(not(feature = "binary-probe"))]
fn encode(rows: Vec<Row>) -> Vec<Row> {
    rows
}
fn dump(t: &Redo) -> io::Result<Vec<Row>> {
    Ok(t.read_session(CachePolicy::Disabled)?
        .range(&0, &u64::MAX)?
        .into_iter()
        .map(|(k, v)| (k, body(v)))
        .collect())
}
fn record(t: &mut Redo, rows: Vec<Row>) -> io::Result<()> {
    record_with(t, rows, CachePolicy::Disabled)
}
fn record_with(t: &mut Redo, rows: Vec<Row>, policy: CachePolicy) -> io::Result<()> {
    {
        let mut get = t.lookup_reused(policy)?;
        for (k, _) in &rows[..2] {
            if get(k)?.is_some() {
                return Err(io::ErrorKind::AlreadyExists.into());
            }
        }
    }
    t.put_atomic(encode(rows))
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    if std::env::var_os("PC_REGISTER_CYCLES").is_some() {
        return cycles();
    }
    let compare = std::env::var_os("PC_REGISTER_REDO").is_some();
    let suffix = if compare { ",checkpoint_ns" } else { "" };
    println!("round,engine,id,commit_ns,read_ns{suffix}");
    for r in 0..6 {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("sql");
        let tree = dir.path().join("tree");
        let mut c = Connection::open(&path)?;
        c.execute_batch("PRAGMA journal_mode=WAL;PRAGMA synchronous=FULL;CREATE TABLE kv(k INTEGER PRIMARY KEY,v BLOB NOT NULL);")?;
        assert_eq!(
            c.query_row("PRAGMA synchronous", [], |r| r.get::<_, i64>(0))?,
            2
        );
        assert_eq!(
            c.query_row("PRAGMA journal_mode", [], |r| r.get::<_, String>(0))?,
            "wal"
        );
        let mut t = Tree::open(&tree, 1)?;
        let redo = dir.path().join("redo");
        if compare {
            std::fs::create_dir(&redo)?;
        }
        let mut wal = if compare {
            Some(Redo::open(&redo, 1)?)
        } else {
            None
        };
        let mut engines = vec!["pc", "sqlite"];
        if compare {
            engines.push("redo");
        }
        if r % 2 == 1 {
            engines.reverse();
        }
        if compare {
            engines.rotate_left(r / 2);
        }
        let mut log = Vec::new();
        for id in 0..144 {
            let expected = item(id);
            for &engine in &engines {
                let rows = expected.clone();
                let now = Instant::now();
                if engine == "redo" {
                    record(wal.as_mut().unwrap(), rows)?;
                } else if engine == "pc" {
                    publish(&mut t, rows)?;
                } else {
                    insert(&mut c, rows)?;
                }
                let elapsed = now.elapsed().as_nanos();
                let now = Instant::now();
                let body: Vec<u8> = if engine == "redo" {
                    body(wal.as_mut().unwrap().lookup_reused(CachePolicy::Disabled)?(&id)?.unwrap())
                } else if engine == "pc" {
                    t.get(&id)?.unwrap()
                } else {
                    c.prepare_cached("SELECT v FROM kv WHERE k=?")?
                        .query_row([cast::to_i64(id)], |r| r.get(0))?
                };
                let read = now.elapsed().as_nanos();
                assert_eq!(body, expected[0].1);
                log.push((id, engine, elapsed, read));
            }
        }
        let mut conflict = item(144);
        conflict[1].0 = REQUEST;
        assert_eq!(
            publish(&mut t, conflict.clone()).unwrap_err().kind(),
            io::ErrorKind::AlreadyExists
        );
        assert_eq!(
            insert(&mut c, conflict).unwrap_err().sqlite_error_code(),
            Some(rusqlite::ErrorCode::ConstraintViolation)
        );
        let mut sql_ns = 0;
        let mut redo_ns = 0;
        if let Some(mut w) = wal {
            let mut bad = item(144);
            bad[1].0 = REQUEST;
            assert_eq!(
                record(&mut w, bad).unwrap_err().kind(),
                io::ErrorKind::AlreadyExists
            );
            let now = Instant::now();
            let stats: (i64, i64, i64) =
                c.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |r| {
                    Ok((r.get(0)?, r.get(1)?, r.get(2)?))
                })?;
            sql_ns = now.elapsed().as_nanos();
            assert_eq!(stats, (0, 0, 0));
            let now = Instant::now();
            w.checkpoint()?;
            redo_ns = now.elapsed().as_nanos();
        }
        drop(t);
        drop(c);
        let t = Tree::open(&tree, 1)?;
        let c = Connection::open(&path)?;
        let mut expected: Vec<_> = (0..144).flat_map(item).collect();
        expected.sort();
        assert_eq!(t.range(&0, &u64::MAX)?, expected);
        if compare {
            let w = Redo::open(&redo, 1)?;
            assert_eq!(dump(&w)?, expected);
        }
        let mut stmt = c.prepare("SELECT k,v FROM kv ORDER BY k")?;
        let sql = stmt
            .query_map([], |r| {
                Ok((cast::to_u64(r.get::<_, i64>(0)?), r.get::<_, Vec<u8>>(1)?))
            })?
            .collect::<rusqlite::Result<Vec<_>>>()?;
        assert_eq!(sql, expected);
        for (id, e, w, q) in log {
            if compare {
                let cp = match e {
                    "redo" => redo_ns,
                    "sqlite" => sql_ns,
                    _ => 0,
                };
                println!("{r},{e},{id},{w},{q},{cp}");
            } else {
                println!("{r},{e},{id},{w},{q}");
            }
        }
    }
    Ok(())
}

#[test]
fn registration_conflicts_across_replay_and_checkpoint() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let open = || Redo::open(dir.path(), 1);
    record(&mut open()?, item(1))?;
    let mut expected = item(1);
    expected.sort();
    for checkpoint in [true, false] {
        let mut t = open()?;
        for i in 0..2 {
            let mut bad = item(2);
            bad[i].0 = item(1)[i].0;
            assert_eq!(
                record(&mut t, bad).unwrap_err().kind(),
                io::ErrorKind::AlreadyExists
            );
        }
        assert_eq!(dump(&t)?, expected);
        if checkpoint {
            t.checkpoint()?;
        }
    }
    Ok(())
}

fn cycles() -> Result<(), Box<dyn std::error::Error>> {
    use rusqlite::OptionalExtension;
    println!("trial,engine,cycle,operation,index,ns");
    let mut log = Vec::new();
    let compare = std::env::var_os("PC_COMPARE_CACHE").is_some();
    let clock = std::env::var_os("PC_SECOND_CHANCE").is_some();
    let branch = std::env::var("PC_BRANCH_KIB")
        .ok()
        .map(|v| v.parse::<usize>())
        .transpose()?;
    let base = std::env::var("PC_BASE_ITEMS")
        .ok()
        .map(|v| v.parse::<u64>())
        .transpose()?
        .unwrap_or(0);
    assert!(base <= u64::from(u32::MAX) - 864);
    let decode = std::env::var_os("PC_COMPARE_DECODE").is_some();
    let eager = std::env::var_os("PC_EAGER_BASE").is_some();
    let mapped = std::env::var_os("PC_MAP_BASE").is_some();
    if eager {
        assert!(mapped);
    }
    if mapped {
        assert!(decode);
    }
    let bounded = std::env::var_os("PC_BODY_BOUND").is_some();
    if decode {
        assert!(bounded && cfg!(feature = "binary-probe"));
    }
    if bounded {
        assert!(branch.is_some() && !clock);
    }
    let drift = std::env::var_os("PC_SHIFT_HISTORY").is_some();
    if drift {
        assert!(clock || branch.is_some());
    }
    let mut stats = Vec::new();
    let prewarm = std::env::var("PC_WARM_KEYS")
        .ok()
        .map(|x| x.parse::<usize>())
        .transpose()?;
    let sparse = std::env::var_os("PC_SAMPLE_WRITES").is_some();
    if sparse {
        assert!(prewarm.is_some_and(|n| n > 0));
    }
    if prewarm.is_some() {
        assert!(compare);
    }
    for run in 0..if drift {
        12
    } else if compare {
        6
    } else {
        4
    } {
        let trial = if drift { run / 2 } else { run };
        let random = drift && (run + trial) % 2 == 1;
        let mut rng = 17_u64.wrapping_add(trial as u64);
        let dir = tempfile::tempdir()?;
        let root = dir.path().join("redo");
        std::fs::create_dir(&root)?;
        let sql = dir.path().join("sql");
        let mut c = Connection::open(&sql)?;
        c.execute_batch("PRAGMA journal_mode=WAL;PRAGMA synchronous=FULL;PRAGMA wal_autocheckpoint=0;CREATE TABLE kv(k INTEGER PRIMARY KEY,v BLOB NOT NULL);")?;
        assert_eq!(
            c.query_row("PRAGMA journal_mode", [], |r| r.get::<_, String>(0))?,
            "wal"
        );
        for (p, v) in [
            ("synchronous", 2),
            ("wal_autocheckpoint", 0),
            ("page_size", 4096),
            ("cache_size", -2000),
        ] {
            assert_eq!(
                c.query_row(&format!("PRAGMA {p}"), [], |r| r.get::<_, i64>(0))?,
                v
            );
        }
        let mut db = Redo::open(&root, 1)?;
        let other = dir.path().join("cached");
        let mut cached = if compare {
            std::fs::create_dir(&other)?;
            Some(Redo::open(&other, 1)?)
        } else {
            None
        };
        if base > 0 {
            let mut seed: Vec<_> = (0..base).flat_map(item).collect();
            seed.sort();
            db.load_sorted(encode(seed.clone()))?;
            if let Some(t) = &mut cached {
                t.load_sorted(encode(seed.clone()))?;
            }
            insert(&mut c, seed)?;
            c.execute_batch("PRAGMA wal_checkpoint(TRUNCATE)")?;
        }
        let budget = 2000 * 1024;
        let policy = CachePolicy::All {
            bytes: budget,
            pages: budget / 4096,
        };
        let retain = std::env::var("PC_RETAIN_KIB")
            .ok()
            .map(|v| v.parse::<usize>())
            .transpose()?
            .unwrap_or(0);
        assert!(retain < 2000 && (retain == 0 || (compare && prewarm.is_none())));
        let prior_policy = if retain > 0 {
            let bytes = budget - retain * 1024;
            CachePolicy::All {
                bytes,
                pages: bytes / 4096,
            }
        } else if prewarm.is_some() {
            policy
        } else {
            CachePolicy::Disabled
        };
        let mut w = if let Some(kib) = branch {
            assert!(!clock && compare && retain > 0 && (4..2000).contains(&kib));
            registration::Store::new(
                db,
                CachePolicy::Branches {
                    pages: kib / 4,
                    bytes: kib * 1024,
                },
                2000 - kib,
            )
        } else {
            registration::Store::new(db, prior_policy, retain)
        };
        if bounded {
            w.seed_body_end(base);
            #[cfg(feature = "binary-probe")]
            if decode {
                w.borrow_leaves(
                    std::num::NonZeroU64::new(std::env::var("PC_PAGE_UNIT")?.parse()?).unwrap(),
                );
            }
        }
        let mut fifo = if clock || branch.is_some() {
            assert!(retain > 0);
            if clock {
                w.second_chance();
            }
            let other = cached.take().unwrap();
            Some(if bounded {
                let kib = branch.unwrap();
                registration::Store::new(
                    other,
                    CachePolicy::Branches {
                        pages: kib / 4,
                        bytes: kib * 1024,
                    },
                    2000 - kib,
                )
            } else {
                registration::Store::new(other, prior_policy, retain)
            })
        } else {
            None
        };
        if decode {
            fifo.as_mut().unwrap().seed_body_end(base);
            #[cfg(feature = "binary-probe")]
            if mapped {
                fifo.as_mut().unwrap().borrow_leaves(
                    std::num::NonZeroU64::new(std::env::var("PC_PAGE_UNIT")?.parse()?).unwrap(),
                );
                assert_eq!(
                    c.query_row("PRAGMA mmap_size", [], |r| r.get::<_, i64>(0))?,
                    0
                );
            }
        }
        let mut observed = Vec::with_capacity(288);
        for cycle in 0..6 {
            let mut arms = vec!["redo", "sqlite"];
            if compare {
                arms.push("cached");
            }
            let phase = trial + cycle;
            if phase % 2 == 1 {
                arms.reverse();
            }
            if compare {
                arms.rotate_left(((phase / 2) % 3) as usize);
            }
            let order = &arms;
            for i in 0..144 {
                let expected = item(base + cycle * 144 + i);
                for &e in order {
                    let rows = expected.clone();
                    let now = Instant::now();
                    if e == "redo" {
                        w.register(rows)?;
                        if sparse {
                            observed.push(expected[0].0);
                        }
                    } else if e == "cached" {
                        if let Some(f) = &mut fifo {
                            f.register(rows)?;
                        } else {
                            record_with(cached.as_mut().unwrap(), rows, policy)?;
                        }
                    } else {
                        insert(&mut c, rows)?;
                    }
                    log.push((run, e, cycle, "commit", i, now.elapsed().as_nanos()));
                }
            }
            for &e in order {
                let now = Instant::now();
                if e == "redo" {
                    w.checkpoint()?;
                    if mapped {
                        log.push((run, e, cycle, "checkpoint", 0, now.elapsed().as_nanos()));
                        let setup = Instant::now();
                        // SAFETY: fresh private temp directory, exclusive writer. The only
                        // base mutation is checkpoint, which drops the retained pin first.
                        unsafe {
                            w.map_private()?;
                        }
                        log.push((run, e, cycle, "map", 0, setup.elapsed().as_nanos()));
                        continue;
                    }
                } else if e == "cached" {
                    if let Some(f) = &mut fifo {
                        f.checkpoint()?;
                        if eager {
                            log.push((run, e, cycle, "checkpoint", 0, now.elapsed().as_nanos()));
                            let open = Instant::now();
                            f.prepare()?;
                            log.push((run, e, cycle, "open", 0, open.elapsed().as_nanos()));
                            continue;
                        }
                    } else {
                        cached.as_mut().unwrap().checkpoint()?;
                    }
                } else {
                    let result: (i64, i64, i64) =
                        c.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |r| {
                            Ok((r.get(0)?, r.get(1)?, r.get(2)?))
                        })?;
                    assert_eq!(result, (0, 0, 0));
                }
                log.push((run, e, cycle, "checkpoint", 0, now.elapsed().as_nanos()));
            }
            if let Some(limit) = prewarm {
                let now = Instant::now();
                if sparse {
                    observed.sort_unstable();
                    observed.dedup();
                }
                if !observed.is_empty() {
                    let mut get = w.warm_reader()?;
                    let n = observed.len().min(limit);
                    for i in 0..n {
                        let k = &observed[if sparse { i * observed.len() / n } else { i }];
                        assert!(get(k)?.is_some());
                    }
                }
                log.push((
                    trial,
                    "redo",
                    cycle,
                    "warm",
                    observed.len().min(limit) as u64,
                    now.elapsed().as_nanos(),
                ));
                observed.clear();
            }
            for i in 0..144 {
                let offset = i * 73 % 144;
                let old = if random {
                    rng = rng.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                    ((u128::from(rng) * u128::from((base + cycle * 144).max(144))) >> 64) as u64
                } else if drift {
                    cycle.saturating_sub(1) * 72 + offset
                } else {
                    offset
                };
                for (op, k) in [
                    ("old", old),
                    ("recent", base + cycle * 144 + offset),
                    ("missing", base + 864 + offset),
                ] {
                    let expected = (op != "missing").then(|| item(k).remove(0).1);
                    for &e in order {
                        let now = Instant::now();
                        let value: Option<Vec<u8>> = if e == "redo" {
                            w.get(k)?
                        } else if e == "cached" {
                            if let Some(f) = &mut fifo {
                                f.get(k)?
                            } else {
                                cached.as_mut().unwrap().lookup_reused(policy)?(&k)?.map(body)
                            }
                        } else {
                            c.prepare_cached("SELECT v FROM kv WHERE k=?")?
                                .query_row([cast::to_i64(k)], |r| r.get(0))
                                .optional()?
                        };
                        if prewarm.is_some() && e == "redo" && value.is_some() {
                            observed.push(k);
                        }
                        log.push((run, e, cycle, op, i, now.elapsed().as_nanos()));
                        assert_eq!(value, expected);
                    }
                }
            }
            if eager {
                for &e in order {
                    let start = Instant::now();
                    match e {
                        "redo" => w.release(),
                        "cached" => fifo.as_mut().unwrap().release(),
                        _ => continue,
                    }
                    log.push((run, e, cycle, "release", 0, start.elapsed().as_nanos()));
                }
            }
            if let Some(db) = &cached {
                let st = db.retained_stats().unwrap();
                assert!(st.bytes <= budget && st.pages <= budget / 4096);
                stats.push((trial, cycle, st));
            }
        }
        if mapped && !eager {
            let start = Instant::now();
            w.release();
            log.push((run, "redo", 5, "release", 0, start.elapsed().as_nanos()));
        }
        drop(fifo);
        drop(cached);
        drop(w);
        drop(c);
        let mut expected: Vec<_> = (0..base + 864).flat_map(item).collect();
        expected.sort();
        if compare {
            let t = Redo::open(&other, 1)?;
            assert_eq!(dump(&t)?, expected);
        }
        let w = Redo::open(&root, 1)?;
        assert_eq!(dump(&w)?, expected);
        let c = Connection::open(&sql)?;
        let mut stmt = c.prepare("SELECT k,v FROM kv ORDER BY k")?;
        let rows = stmt
            .query_map([], |r| {
                Ok((cast::to_u64(r.get::<_, i64>(0)?), r.get::<_, Vec<u8>>(1)?))
            })?
            .collect::<rusqlite::Result<Vec<_>>>()?;
        assert_eq!(rows, expected);
    }
    if compare {
        eprintln!("trial,cycle,hits,misses,evictions,pages,bytes");
        for (t, c, s) in stats {
            eprintln!(
                "{t},{c},{},{},{},{},{}",
                s.hits, s.misses, s.evictions, s.pages, s.bytes
            );
        }
    }
    for (t, e, c, o, i, n) in log {
        let label = if mapped {
            match e {
                "redo" => "mapped",
                "cached" => "positioned",
                _ => e,
            }
        } else if decode {
            match e {
                "redo" => "borrow",
                "cached" => "owned",
                _ => e,
            }
        } else if bounded {
            match e {
                "redo" => "bounded",
                "cached" => "branch",
                _ => e,
            }
        } else if branch.is_some() {
            match e {
                "redo" => "branch",
                "cached" => "fifo",
                _ => e,
            }
        } else if clock {
            match e {
                "redo" => "clock",
                "cached" => "fifo",
                _ => e,
            }
        } else if std::env::var_os("PC_RETAIN_KIB").is_some() && e == "redo" {
            "retained"
        } else if prewarm.is_some() && e == "redo" {
            "warm"
        } else {
            e
        };
        println!("{t},{label},{c},{o},{i},{n}");
    }
    Ok(())
}

mod registration {
    use super::{CachePolicy, Payload, REQUEST, Redo, Row, io, record_with};
    use std::collections::{BTreeMap, VecDeque};
    // Only immutable 1 KiB bodies. Keys and request markers must be fresh.
    pub(super) struct Store {
        db: Redo,
        policy: CachePolicy,
        slots: usize,
        order: VecDeque<u64>,
        values: BTreeMap<u64, (Vec<u8>, u8)>,
        clock: bool,
        failed: bool,
        body_end: Option<u64>,
        #[cfg(feature = "binary-probe")]
        unit: Option<std::num::NonZeroU64>,
    }
    #[test]
    fn full_rotation_resets_hits_and_evicts_one() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut s = Store::new(Redo::open(dir.path(), 1)?, CachePolicy::Disabled, 2);
        s.second_chance();
        for id in 0..2 {
            s.register(item(id))?;
            for _ in 0..3 {
                s.get(id)?;
            }
        }
        s.register(item(2))?;
        assert_eq!(s.order, [1, 2]);
        assert_eq!(s.values[&1].1, 0);
        s.get(1)?;
        s.get(1)?;
        s.get(2)?;
        s.register(item(3))?;
        assert_eq!(s.order, [1, 3]);
        assert_eq!(s.values.len(), 2);
        s.checkpoint()?;
        for k in 0..4 {
            assert_eq!(s.get(k)?, Some(item(k).remove(0).1));
        }
        Ok(())
    }
    impl Store {
        pub(super) fn new(db: Redo, policy: CachePolicy, slots: usize) -> Self {
            Self {
                db,
                policy,
                slots,
                order: VecDeque::new(),
                values: BTreeMap::new(),
                failed: false,
                body_end: None,
                #[cfg(feature = "binary-probe")]
                unit: None,
                clock: false,
            }
        }
        // Only for the known seed 0..end created by this experiment.
        // An arbitrary reopen starts without a bound.
        pub(super) fn seed_body_end(&mut self, end: u64) {
            self.body_end = Some(end);
        }
        #[cfg(feature = "binary-probe")]
        pub(super) fn borrow_leaves(&mut self, unit: std::num::NonZeroU64) {
            self.unit = Some(unit);
        }
        pub(super) fn second_chance(&mut self) {
            self.clock = true;
        }
        fn ready(&self) -> io::Result<()> {
            if self.failed {
                Err(io::Error::other("reopen after uncertain result"))
            } else {
                Ok(())
            }
        }
        fn admit(&mut self, k: u64, v: &[u8]) {
            if self.slots == 0 || v.len() != 1024 {
                return;
            }
            if self.order.len() == self.slots {
                loop {
                    let victim = self.order.pop_front().unwrap();
                    if self.clock {
                        let hits = &mut self.values.get_mut(&victim).unwrap().1;
                        if *hits >= 2 {
                            *hits = 0;
                            self.order.push_back(victim);
                            continue;
                        }
                    }
                    self.values.remove(&victim);
                    break;
                }
            }
            self.order.push_back(k);
            assert!(self.values.insert(k, (v.to_vec(), 0)).is_none());
        }
        fn invalidate(&mut self) {
            self.failed = true;
            self.order.clear();
            self.values.clear();
        }
        pub(super) fn register(&mut self, rows: Vec<Row>) -> io::Result<()> {
            self.ready()?;
            if let Some(end) = &mut self.body_end {
                // Widen before the attempt; a conservative overestimate is safe.
                *end = (*end).max(rows[0].0.saturating_add(1));
            }
            let candidate = (self.slots > 0).then(|| rows[0].clone());
            let result = record_with(&mut self.db, rows, self.policy);
            if result.is_err() {
                self.invalidate();
            } else if let Some((k, v)) = candidate {
                self.admit(k, &v);
            }
            result
        }
        pub(super) fn get(&mut self, k: u64) -> io::Result<Option<Vec<u8>>> {
            self.ready()?;
            if k < REQUEST && self.body_end.is_some_and(|end| k >= end) {
                return Ok(None);
            }
            if let Some((v, hits)) = self.values.get_mut(&k) {
                if self.clock {
                    *hits = (*hits + 1).min(2);
                }
                return Ok(Some(v.clone()));
            }
            #[cfg(feature = "binary-probe")]
            let value = if let Some(unit) = self.unit {
                self.db.lookup_binary_reused(self.policy, unit)?(&k)?
            } else {
                self.db.lookup_reused(self.policy)?(&k)?
            }
            .map(body);
            #[cfg(not(feature = "binary-probe"))]
            let value = self.db.lookup_reused(self.policy)?(&k)?;
            if let Some(v) = &value {
                self.admit(k, v);
            }
            Ok(value)
        }
        pub(super) fn checkpoint(&mut self) -> io::Result<()> {
            self.ready()?;
            let result = self.db.checkpoint();
            if result.is_err() {
                self.invalidate();
            }
            result
        }
        pub(super) unsafe fn map_private(&mut self) -> io::Result<()> {
            self.ready()?;
            // SAFETY: caller excludes external writes to this generation.
            unsafe {
                self.db
                    .map_lookup(self.policy, persist_collections::AccessPattern::Random)
            }
        }
        pub(super) fn prepare(&mut self) -> io::Result<()> {
            self.ready()?;
            self.db.prepare_lookup(self.policy)
        }
        pub(super) fn release(&mut self) {
            self.db.release_lookup();
        }
        pub(super) fn warm_reader(
            &mut self,
        ) -> io::Result<impl FnMut(&u64) -> io::Result<Option<Payload>> + '_> {
            self.ready()?;
            self.db.lookup_reused(self.policy)
        }
    }
}

#[test]
fn retained_bodies_survive_eviction_but_not_failed_registration() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let open = || Redo::open(dir.path(), 1);
    let mut store = registration::Store::new(open()?, CachePolicy::Disabled, 2);
    for id in 0..4 {
        assert_eq!(store.get(id)?, None);
        store.register(item(id))?;
        store.checkpoint()?;
        for k in 0..=id {
            assert_eq!(store.get(k)?, Some(item(k).remove(0).1));
        }
    }
    let mut bad = item(4);
    bad[1].0 = REQUEST;
    assert_eq!(
        store.register(bad).unwrap_err().kind(),
        io::ErrorKind::AlreadyExists
    );
    assert!(store.get(3).is_err());
    assert!(store.checkpoint().is_err());
    drop(store);
    let mut reopened = registration::Store::new(open()?, CachePolicy::Disabled, 2);
    assert_eq!(reopened.get(3)?, Some(item(3).remove(0).1));
    assert_eq!(reopened.get(4)?, None);
    Ok(())
}

#[test]
fn bound_handles_holes_request_keys_and_reopen() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let open = || Redo::open(dir.path(), 1);
    let mut store = registration::Store::new(open()?, CachePolicy::Disabled, 1);
    store.seed_body_end(0);
    assert_eq!(store.get(0)?, None);
    store.register(item(7))?;
    assert_eq!(store.get(8)?, None);
    assert_eq!(store.get(3)?, None);
    assert_eq!(store.get(REQUEST + 7)?, Some(7u64.to_le_bytes().to_vec()));
    store.register(item(3))?;
    store.register(item(8))?;
    store.checkpoint()?;
    for k in [3, 7, 8] {
        assert_eq!(store.get(k)?, Some(item(k).remove(0).1));
    }
    drop(store);
    let mut db = registration::Store::new(open()?, CachePolicy::Disabled, 0);
    assert_eq!(db.get(8)?, Some(item(8).remove(0).1));
    Ok(())
}
