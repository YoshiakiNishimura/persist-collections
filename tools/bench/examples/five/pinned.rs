//! One pinned reader, one writer, one new reader, then repeat.
use super::{
    CachePolicy, Connection, Database, Instant, Path, Postcard, ReadableDatabase, Result, Store,
    TABLE, Tree,
};
use persist_bench::cast;
use redb::ReadableTable;

const ROWS: u64 = 16384;
const STEPS: u64 = 128;
const STRIDE: u64 = ROWS / STEPS;
fn target(i: u64) -> u64 {
    ((i * 79 + 17) % STEPS) * STRIDE
}
fn check(rows: &[(u64, u64)], k: u64, v: u64, width: u64) {
    assert!(
        rows.iter()
            .copied()
            .eq((k..k + width).map(|x| (x, if x == k { v } else { 0 })))
    );
}
fn sql_scan(db: &Connection, k: u64, width: u64) -> Result<Vec<(u64, u64)>> {
    let mut q = db.prepare_cached("SELECT k,v FROM items WHERE k BETWEEN ?1 AND ?2 ORDER BY k")?;
    Ok(
        q.query_map([cast::to_i64(k), cast::to_i64(k + width - 1)], |r| {
            Ok((
                cast::to_u64(r.get::<_, i64>(0)?),
                cast::to_u64(r.get::<_, i64>(1)?),
            ))
        })?
        .collect::<std::result::Result<_, _>>()?,
    )
}
pub(super) fn run(dir: &Path, engine: &str, width: u64) -> Result<()> {
    assert!(matches!(width, 16 | 128));
    let mut samples = Vec::with_capacity(cast::to_usize(STEPS));
    let initial = || (0..ROWS).map(|k| (k, 0));
    let final_rows = || (0..ROWS).map(|k| (k, u64::from(k % STRIDE == 0)));
    macro_rules! cycle {
        ($k:ident,$old:ident,$new:ident,$pin:expr,$point:expr,$write:expr,$fresh:expr,$before:expr,$after:expr) => {
            for i in 0..STEPS {
                let $k = target(i);
                let start = Instant::now();
                let mut $old = $pin;
                assert_eq!($point, 0);
                let pin = start.elapsed().as_nanos();
                let t = Instant::now();
                $write;
                let commit = t.elapsed().as_nanos();
                let t = Instant::now();
                let mut $new = $fresh;
                let (v0, a) = $before;
                let (v1, b) = $after;
                drop($new);
                drop($old);
                let read = t.elapsed().as_nanos();
                samples.push((start.elapsed().as_nanos(), pin, commit, read));
                assert_eq!((v0, v1), (0, 1));
                check(&a, $k, 0, width);
                check(&b, $k, 1, width);
            }
        };
    }
    let t;
    match engine {
        #[cfg(target_os = "linux")]
        "pipe32" | "prepared32" | "prepared64" | "shared32" | "sync32" | "syncPlain32"
        | "shared64" | "sync64" | "fixed32" | "fixed64" | "warm32" | "warm64" | "async32"
        | "async64" | "swap32" | "repeat32" | "twice32" | "refill32" | "wait32" => {
            use persist_collections::{PipelinedRedo, RedoLayout, RedoLimits, RedoSync};
            let periodic = matches!(engine, "repeat32" | "twice32" | "refill32" | "wait32");
            let swap = matches!(engine, "swap32" | "twice32" | "refill32" | "wait32");
            let prime =
                periodic || swap || engine.starts_with("warm") || engine.starts_with("async");
            let fixed = prime || engine.starts_with("fixed");
            let keys = if engine.ends_with("64") { 64 } else { 32 };
            let open = || {
                PipelinedRedo::<u64, u64, Postcard>::open_with_layout(
                    dir,
                    1,
                    RedoLimits {
                        keys,
                        bytes: 64 * 1024,
                    },
                    if engine.starts_with("sync") {
                        RedoSync::FileOnWrite
                    } else {
                        RedoSync::Data
                    },
                    if fixed {
                        RedoLayout::Fixed
                    } else {
                        RedoLayout::Append
                    },
                )
            };
            let mut db = open()?;
            if engine != "pipe32" {
                db = db.with_preparation();
            }
            db.load_sorted(initial())?;
            let begin = Instant::now();
            if prime {
                db.start_preparation()?;
                if !engine.starts_with("async") {
                    db.wait_for_preparation()?;
                }
            }
            let setup = begin.elapsed().as_nanos();
            let mut count = 0;
            macro_rules! run_views {
                ($capture:expr) => {{
                    cycle!(
                        k,
                        old,
                        new,
                        $capture,
                        old.get(&k)?.unwrap(),
                        {
                            db.put(k, 1)?;
                            count += 1;
                            if count == STEPS || (periodic && count == STEPS / 2) {
                                if swap {
                                    assert!(db.checkpoint_prepared()?);
                                    if count < STEPS && matches!(engine, "refill32" | "wait32") {
                                        db.start_preparation()?;
                                        if engine == "wait32" {
                                            db.wait_for_preparation()?;
                                        }
                                    }
                                } else {
                                    db.checkpoint()?;
                                }
                            }
                        },
                        $capture,
                        (old.get(&k)?.unwrap(), old.range(&k, &(k + width - 1))?),
                        (new.get(&k)?.unwrap(), new.range(&k, &(k + width - 1))?)
                    );
                }};
            }
            if fixed
                || matches!(
                    engine,
                    "shared32" | "sync32" | "shared64" | "sync64" | "fixed32"
                )
            {
                let mut cache = persist_collections::RedoLayerCache::default();
                run_views!(db.shared_read_session(CachePolicy::Disabled, &mut cache)?);
            } else {
                run_views!(db.read_session(CachePolicy::Disabled)?);
            }
            drop(db);
            t = Instant::now();
            let mut reopened = open()?;
            let ns = t.elapsed().as_nanos();
            reopened.probe(final_rows())?;
            print!("{ns}");
            if fixed {
                print!(",{setup}");
            }
        }
        #[cfg(target_os = "linux")]
        "redo32" | "redo128" | "replay" => {
            use persist_collections::{RedoLimits, RedoTree};
            let keys = if engine == "redo32" {
                32
            } else {
                cast::to_usize(STEPS)
            };
            let open = || {
                RedoTree::<u64, u64, Postcard>::open_bounded(
                    dir,
                    1,
                    RedoLimits {
                        keys,
                        bytes: 64 * 1024,
                    },
                )
            };
            let mut db = open()?;
            db.load_sorted(initial())?;
            let mut pending = 0;
            cycle!(
                k,
                old,
                new,
                db.read_session(CachePolicy::Disabled)?,
                old.get(&k)?.unwrap(),
                {
                    db.put(k, 1)?;
                    pending += 1;
                    if engine != "replay" && pending == keys {
                        db.checkpoint()?;
                        pending = 0;
                    }
                },
                db.read_session(CachePolicy::Disabled)?,
                (old.get(&k)?.unwrap(), old.range(&k, &(k + width - 1))?),
                (new.get(&k)?.unwrap(), new.range(&k, &(k + width - 1))?)
            );
            assert_eq!(db.pending_usage()?.0, pending);
            drop(db);
            t = Instant::now();
            let mut reopened = open()?;
            let ns = t.elapsed().as_nanos();
            reopened.probe(final_rows())?;
            print!("{ns}");
        }
        "pc" | "inline" => {
            let mut db = <Tree as Store>::open(dir, true)?;
            db.write(true, initial())?;
            let policy = CachePolicy::Disabled;
            let limit = std::env::var("PC_HISTORY_LIMIT")?.parse()?;
            cycle!(
                k,
                old,
                new,
                db.read_session(policy)?,
                old.get(&k)?.unwrap(),
                {
                    let mut tx = db.begin_write();
                    tx.put(k, 1);
                    if engine == "inline" {
                        tx.commit_inline_history(limit)?;
                    } else {
                        tx.commit()?;
                    }
                },
                db.read_session(policy)?,
                (old.get(&k)?.unwrap(), old.range(&k, &(k + width - 1))?),
                (new.get(&k)?.unwrap(), new.range(&k, &(k + width - 1))?)
            );
            drop(db);
            t = Instant::now();
            let mut reopened = <Tree as Store>::open(dir, false)?;
            let ns = t.elapsed().as_nanos();
            reopened.probe(final_rows())?;
            print!("{ns}");
        }
        "sqlite" => {
            let mut db = <Connection as Store>::open(dir, true)?;
            assert_eq!(
                db.query_row("PRAGMA journal_mode=WAL", [], |r| r.get::<_, String>(0))?,
                "wal"
            );
            db.write(true, initial())?;
            let mut reader = Connection::open(dir.join("data"))?;
            let point = |tx: &mut rusqlite::Transaction<'_>, k: u64| {
                tx.prepare_cached("SELECT v FROM items WHERE k=?1")?
                    .query_row([cast::to_i64(k)], |r| r.get::<_, i64>(0))
            };
            cycle!(
                k,
                old,
                new,
                reader.transaction()?,
                point(&mut old, k)?,
                db.write(false, [(k, 1)].into_iter())?,
                db.transaction()?,
                (point(&mut old, k)?, sql_scan(&old, k, width)?),
                (point(&mut new, k)?, sql_scan(&new, k, width)?)
            );
            drop(reader);
            drop(db);
            t = Instant::now();
            let mut reopened = Connection::open(dir.join("data"))?;
            let ns = t.elapsed().as_nanos();
            reopened.probe(final_rows())?;
            print!("{ns}");
        }
        "redb" => {
            let mut db = <Database as Store>::open(dir, true)?;
            db.write(true, initial())?;
            let point = |tx: &mut redb::ReadTransaction, k: u64| -> Result<_> {
                Ok(tx.open_table(TABLE)?.get(k)?.unwrap().value())
            };
            let scan = |tx: &redb::ReadTransaction, k: u64| -> Result<Vec<_>> {
                Ok(tx
                    .open_table(TABLE)?
                    .range(k..k + width)?
                    .map(|e| {
                        let (key, val) = e.unwrap();
                        (key.value(), val.value())
                    })
                    .collect())
            };
            cycle!(
                k,
                old,
                new,
                db.begin_read()?,
                point(&mut old, k)?,
                db.write(false, [(k, 1)].into_iter())?,
                db.begin_read()?,
                (point(&mut old, k)?, scan(&old, k)?),
                (point(&mut new, k)?, scan(&new, k)?)
            );
            drop(db);
            t = Instant::now();
            let mut reopened = <Database as Store>::open(dir, false)?;
            let ns = t.elapsed().as_nanos();
            reopened.probe(final_rows())?;
            print!("{ns}");
        }
        _ => panic!(),
    }
    println!();
    for (wall, pin, commit, read) in samples {
        println!("{wall},{pin},{commit},{read}");
    }
    Ok(())
}
