//! See five_native.cc for the LMDB and RocksDB adapters.
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
use redb::{Database, Durability, ReadableDatabase, TableDefinition};
use rusqlite::Connection;
use std::{path::Path, time::Instant};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Tree = DurableBPlusTree<u64, u64, Postcard>;
const TABLE: TableDefinition<u64, u64> = TableDefinition::new("items");
fn key(i: u64) -> u64 {
    (i * 7919 + 17) % 100000
}
fn checks(updated: bool) -> impl Iterator<Item = (u64, u64)> {
    (0..if updated { 100000 } else { 10000 })
        .map(move |i| (key(i), key(i) * 31 + 7 + u64::from(updated && i < 1024)))
}
trait Store: Sized {
    fn open(dir: &Path, create: bool) -> Result<Self>;
    fn write(&mut self, load: bool, rows: impl Iterator<Item = (u64, u64)>) -> Result<()>;
    fn check(&mut self, updated: bool) -> Result<()>;
}
impl Store for Tree {
    fn open(dir: &Path, _: bool) -> Result<Self> {
        Ok(Tree::open(dir, 1)?)
    }
    fn write(&mut self, load: bool, rows: impl Iterator<Item = (u64, u64)>) -> Result<()> {
        if load {
            self.load_sorted(0, rows)?;
        } else {
            let mut tx = self.begin_write();
            for (k, v) in rows {
                tx.put(k, v);
            }
            tx.commit()?;
        }
        Ok(())
    }
    fn check(&mut self, updated: bool) -> Result<()> {
        let mut session = self.read_session(CachePolicy::Branches {
            pages: 4096,
            bytes: 4 << 20,
        })?;
        for (k, v) in checks(updated) {
            assert_eq!(session.get(&k)?, Some(v));
        }
        Ok(())
    }
}
impl Store for Connection {
    fn open(dir: &Path, create: bool) -> Result<Self> {
        let db = Connection::open(dir.join("data"))?;
        db.execute_batch("PRAGMA journal_mode=DELETE; PRAGMA synchronous=FULL;")?;
        if create {
            db.execute_batch("CREATE TABLE items(k INTEGER PRIMARY KEY,v INTEGER NOT NULL)")?;
        }
        Ok(db)
    }
    fn write(&mut self, _: bool, rows: impl Iterator<Item = (u64, u64)>) -> Result<()> {
        let tx = self.transaction()?;
        {
            let mut stmt = tx.prepare_cached(
                "INSERT INTO items VALUES(?1,?2) ON CONFLICT(k) DO UPDATE SET v=excluded.v",
            )?;
            for (k, v) in rows {
                stmt.execute((k as i64, v as i64))?;
            }
        }
        tx.commit()?;
        Ok(())
    }
    fn check(&mut self, updated: bool) -> Result<()> {
        let tx = self.transaction()?;
        let mut stmt = tx.prepare("SELECT v FROM items WHERE k=?1")?;
        for (k, v) in checks(updated) {
            assert_eq!(
                stmt.query_row([k as i64], |r| r.get::<_, i64>(0))?,
                v as i64
            );
        }
        Ok(())
    }
}
impl Store for Database {
    fn open(dir: &Path, create: bool) -> Result<Self> {
        let path = dir.join("data");
        if !create {
            return Ok(Database::open(path)?);
        }
        let mut db = Database::create(path)?;
        db.write(false, std::iter::empty())?;
        Ok(db)
    }
    fn write(&mut self, _: bool, rows: impl Iterator<Item = (u64, u64)>) -> Result<()> {
        let mut tx = self.begin_write()?;
        tx.set_durability(Durability::Immediate)?;
        {
            let mut table = tx.open_table(TABLE)?;
            for (k, v) in rows {
                table.insert(k, v)?;
            }
        }
        tx.commit()?;
        Ok(())
    }
    fn check(&mut self, updated: bool) -> Result<()> {
        let tx = self.begin_read()?;
        let table = tx.open_table(TABLE)?;
        for (k, v) in checks(updated) {
            assert_eq!(table.get_owned(k)?.unwrap().value(), v);
        }
        Ok(())
    }
}
fn run<S: Store>(dir: &Path, width: usize) -> Result<()> {
    let mut db = S::open(dir, true)?;
    let t = Instant::now();
    db.write(true, (0..100000).map(|k| (k, k * 31 + 7)))?;
    let load = t.elapsed().as_nanos();
    let t = Instant::now();
    db.check(false)?;
    let read = t.elapsed().as_nanos();
    let mut times = Vec::new();
    eprintln!("BEGIN-UPDATES");
    for start in (0..1024).step_by(width) {
        let t = Instant::now();
        db.write(
            false,
            (start..start + width as u64).map(|i| (key(i), key(i) * 31 + 8)),
        )?;
        times.push(t.elapsed().as_nanos());
    }
    eprintln!("END-UPDATES");
    drop(db);
    S::open(dir, false)?.check(true)?;
    times.sort_unstable();
    let n = times.len();
    println!(
        "{load},{read},{},{},{}",
        times.iter().sum::<u128>(),
        times[(n - 1) / 2],
        times[(n * 99 - 1) / 100]
    );
    Ok(())
}
fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().collect();
    let dir = Path::new(&args[2]);
    let width = args[3].parse()?;
    assert!(matches!(width, 1 | 128));
    match args[1].as_str() {
        "pc" => run::<Tree>(dir, width),
        "sqlite" => run::<Connection>(dir, width),
        "redb" => run::<Database>(dir, width),
        _ => panic!("unknown engine"),
    }
}
