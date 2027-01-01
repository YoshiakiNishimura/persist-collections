use persist_bench::cast;
use persist_collections::{CachePolicy, DurableBPlusTree, MapChange, Postcard};
use redb::{Database, ReadableDatabase, TableDefinition};
use rusqlite::Connection;
use std::{env, error::Error, fs, time::Instant};

type Tree = DurableBPlusTree<u64, u64, Postcard>;
const TABLE: TableDefinition<u64, u64> = TableDefinition::new("items");
const OPS: u64 = 10_000;
fn key(i: u64, n: u64) -> u64 {
    (i * 7_919 + 17) % n
}
fn value(k: u64) -> u64 {
    k * 31 + 7
}
fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1000.0
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = env::args().collect();
    let engine = args.get(1).ok_or("engine: pc, sqlite or redb")?.as_str();
    let n: u64 = args.get(2).ok_or("missing count")?.parse()?;
    if ![10000, 1_000_000, 10_000_000].contains(&n) {
        return Err("expected 10000, 1000000 or 10000000".into());
    }
    let dir = tempfile::tempdir()?;
    let path = dir.path().join("data");
    let (load, read, update, reopen);
    let initial = (0..n).map(|k| (k, value(k)));
    let updates = (0..OPS).map(|i| key(i, n)).map(|k| (k, value(k) + 1));
    let check = |get: &mut dyn FnMut(u64) -> u64| {
        for i in 0..OPS {
            let k = key(i, n);
            assert_eq!(get(k), value(k));
        }
    };
    let verify = |get: &mut dyn FnMut(u64) -> u64| {
        for (k, v) in updates.clone() {
            assert_eq!(get(k), v);
        }
    };
    let depth = engine
        .strip_prefix("pc-top")
        .map(str::parse::<usize>)
        .transpose()?;
    let mode = if depth.is_some() { "pc-fast" } else { engine };
    match mode {
        "pc" | "pc-row" | "pc-fast" | "pc-pin" => {
            let mut db = Tree::open(dir.path(), 1)?;
            let t = Instant::now();
            if engine == "pc-row" {
                db.publish(
                    0,
                    initial.map(|(key, value)| MapChange::Associate { key, value }),
                )?;
            } else {
                db.load_sorted(0, initial)?;
            }
            load = ms(t);
            let t = Instant::now();
            if matches!(mode, "pc-fast" | "pc-pin") {
                let policy = if engine == "pc-pin" {
                    CachePolicy::Disabled
                } else {
                    CachePolicy::Branches {
                        pages: 4096,
                        bytes: 4 * 1024 * 1024,
                    }
                };
                let mut session = db.read_session(policy)?;
                if let Some(levels) = depth {
                    check(&mut |k| session.get_with_cache_depth(&k, levels).unwrap().unwrap());
                } else {
                    check(&mut |k| session.get(&k).unwrap().unwrap());
                }
                read = ms(t);
                eprintln!("{engine} {n} {:?}", session.stats());
            } else {
                check(&mut |k| db.get(&k).unwrap().unwrap());
                read = ms(t);
            }
            let t = Instant::now();
            if mode == "pc-fast" {
                let mut tx = db.begin_write();
                for (k, v) in updates.clone() {
                    tx.put(k, v);
                }
                tx.commit()?;
            } else {
                db.publish(
                    1,
                    updates
                        .clone()
                        .map(|(key, value)| MapChange::Associate { key, value }),
                )?;
            }
            update = ms(t);
            drop(db);
            let t = Instant::now();
            let db = Tree::open(dir.path(), 1)?;
            assert_eq!(db.get(&17)?, Some(value(17) + 1));
            reopen = ms(t);
            assert_eq!(db.len(), n);
            verify(&mut |k| db.get(&k).unwrap().unwrap());
        }
        "sqlite" => {
            let mut db = Connection::open(&path)?;
            db.execute_batch("PRAGMA journal_mode=DELETE; PRAGMA synchronous=FULL; CREATE TABLE items(k INTEGER PRIMARY KEY,v INTEGER NOT NULL)")?;
            let write = |db: &mut Connection,
                         rows: &mut dyn Iterator<Item = (u64, u64)>|
             -> rusqlite::Result<()> {
                let tx = db.transaction()?;
                {
                    let mut stmt = tx.prepare(
                        "INSERT INTO items VALUES(?1,?2) ON CONFLICT(k) DO UPDATE SET v=excluded.v",
                    )?;
                    for (k, v) in rows {
                        stmt.execute((cast::to_i64(k), cast::to_i64(v)))?;
                    }
                }
                tx.commit()
            };
            let t = Instant::now();
            write(&mut db, &mut initial.clone())?;
            load = ms(t);
            let sql = "SELECT v FROM items WHERE k=?1";
            {
                let t = Instant::now();
                let tx = db.transaction()?;
                let mut stmt = tx.prepare(sql)?;
                check(&mut |k| {
                    cast::to_u64(
                        stmt.query_row([cast::to_i64(k)], |r| r.get::<_, i64>(0))
                            .unwrap(),
                    )
                });
                read = ms(t);
            }
            let t = Instant::now();
            write(&mut db, &mut updates.clone())?;
            update = ms(t);
            drop(db);
            let t = Instant::now();
            let db = Connection::open(&path)?;
            assert_eq!(
                cast::to_u64(db.query_row(sql, [17], |r| r.get::<_, i64>(0))?),
                value(17) + 1
            );
            reopen = ms(t);
            let mut stmt = db.prepare(sql)?;
            verify(&mut |k| {
                cast::to_u64(
                    stmt.query_row([cast::to_i64(k)], |r| r.get::<_, i64>(0))
                        .unwrap(),
                )
            });
        }
        "redb" => {
            let db = Database::create(&path)?;
            let write = |rows: &mut dyn Iterator<Item = (u64, u64)>| -> Result<(), Box<dyn Error>> {
                let tx = db.begin_write()?;
                {
                    let mut tab = tx.open_table(TABLE)?;
                    for (k, v) in rows {
                        tab.insert(k, v)?;
                    }
                }
                tx.commit()?;
                Ok(())
            };
            write(&mut std::iter::empty())?;
            let t = Instant::now();
            write(&mut initial.clone())?;
            load = ms(t);
            {
                let t = Instant::now();
                let tx = db.begin_read()?;
                let tab = tx.open_table(TABLE)?;
                check(&mut |k| tab.get_owned(k).unwrap().unwrap().value());
                read = ms(t);
            }
            let t = Instant::now();
            write(&mut updates.clone())?;
            update = ms(t);
            drop(db);
            let t = Instant::now();
            let db = Database::open(&path)?;
            let tx = db.begin_read()?;
            let tab = tx.open_table(TABLE)?;
            assert_eq!(tab.get_owned(17)?.unwrap().value(), value(17) + 1);
            reopen = ms(t);
            verify(&mut |k| tab.get_owned(k).unwrap().unwrap().value());
        }
        _ => return Err("unknown engine".into()),
    }
    let bytes = fs::read_dir(dir.path())?
        .map(|e| e.unwrap().metadata().unwrap().len())
        .sum::<u64>();
    println!("{engine},{n},{load:.3},{read:.3},{update:.3},{reopen:.3},{bytes}");
    Ok(())
}
