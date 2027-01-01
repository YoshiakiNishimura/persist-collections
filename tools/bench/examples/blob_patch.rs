//! Single-client KV patch comparison. The caller owns a fresh directory.
use persist_bench::cast;
#[path = "support/probes.rs"]
mod probes;
use persist_collections::{BinaryValue, DurableBPlusTree, Postcard};
use redb::{Database, Durability, ReadableDatabase, TableDefinition};
use rusqlite::Connection;
use std::{
    io::{Read, Write},
    path::Path,
    time::Instant,
};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const TABLE: TableDefinition<u64, &[u8]> = TableDefinition::new("blob");
type Tree = DurableBPlusTree<u64, BinaryValue, Postcard>;
enum Store {
    Pc(Box<Tree>),
    Sql(Connection),
    Red(Database),
}
impl Store {
    fn open(engine: &str, path: &Path, create: bool) -> Result<Self> {
        let file = path.join("data");
        Ok(match engine {
            "pc" => Self::Pc(Box::new(Tree::open(path, 1)?)),
            "sqlite" => {
                let db = Connection::open(file)?;
                db.execute_batch("PRAGMA journal_mode=DELETE; PRAGMA synchronous=FULL;")?;
                if create {
                    db.execute_batch("CREATE TABLE b(k INTEGER PRIMARY KEY,v BLOB NOT NULL)")?;
                }
                Self::Sql(db)
            }
            "redb" => Self::Red(if create {
                Database::create(file)?
            } else {
                Database::open(file)?
            }),
            _ => panic!("unknown store"),
        })
    }
    fn read(&self, k: u64) -> Result<Vec<u8>> {
        Ok(match self {
            Self::Pc(t) => t.get(&k)?.unwrap().0,
            Self::Sql(db) => {
                db.query_row("SELECT v FROM b WHERE k=?", [cast::to_i64(k)], |r| r.get(0))?
            }
            Self::Red(db) => db
                .begin_read()?
                .open_table(TABLE)?
                .get_owned(k)?
                .unwrap()
                .value()
                .to_vec(),
        })
    }
    fn write(&mut self, start: u64, data: &[u8], size: usize) -> Result<()> {
        let rows = data
            .chunks_exact(size)
            .enumerate()
            .map(|(i, v)| (start + i as u64, v));
        match self {
            Self::Pc(t) => {
                let mut tx = t.begin_write();
                for (k, v) in rows {
                    tx.put(k, BinaryValue(v.to_vec()));
                }
                tx.commit()?;
            }
            Self::Sql(db) => {
                let tx = db.transaction()?;
                for (k, v) in rows {
                    tx.execute(
                        "INSERT INTO b VALUES(?,?) ON CONFLICT(k) DO UPDATE SET v=excluded.v",
                        (cast::to_i64(k), v),
                    )?;
                }
                tx.commit()?;
            }
            Self::Red(db) => {
                let mut tx = db.begin_write()?;
                tx.set_durability(Durability::Immediate)?;
                {
                    let mut table = tx.open_table(TABLE)?;
                    for (k, v) in rows {
                        table.insert(k, v)?;
                    }
                }
                tx.commit()?;
            }
        }
        Ok(())
    }
}
fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().collect();
    let path = Path::new(&args[2]);
    let size: usize = args[3].parse()?;
    let total: usize = args[4].parse()?;
    let patch: usize = args[5].parse()?;
    assert!(
        size > 0
            && patch > 0
            && total.is_multiple_of(size)
            && (size.is_multiple_of(patch) || patch.is_multiple_of(size))
    );
    let mut input = Vec::new();
    std::io::stdin().read_to_end(&mut input)?;
    if input.is_empty() {
        let db = Store::open(&args[1], path, false)?;
        let mut out = std::io::stdout().lock();
        for k in 0..total / size {
            out.write_all(&db.read(k as u64)?)?;
        }
        return Ok(());
    }
    let mut db = Store::open(&args[1], path, true)?;
    db.write(0, &input[..total], size)?;
    let mut probes = probes::Probes::load()?;
    let mut times = Vec::new();
    for update in input[total..].chunks_exact(8 + patch) {
        let pos = cast::to_usize(u64::from_le_bytes(update[..8].try_into()?));
        let k = (pos / size) as u64;
        let offset = pos % size;
        assert!(pos < total && patch <= total - pos && pos.is_multiple_of(patch));
        let t = Instant::now();
        if size <= patch {
            db.write(k, &update[8..], size)?;
        } else {
            let mut buf = db.read(k)?;
            buf[offset..offset + patch].copy_from_slice(&update[8..]);
            db.write(k, &buf, size)?;
        }
        times.push(t.elapsed().as_nanos());
        probes.verify(size, |k| db.read(k))?;
    }
    probes.report();
    for ns in times {
        println!("{ns}");
    }
    Ok(())
}
