//! Synthetic single-writer registration with one local durable commit per item.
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
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1);
        s >> 32
    };
    let body = (0..1024).map(|_| next() as u8).collect();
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
            stmt.execute((k as i64, v))?;
        }
    }
    tx.commit()
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    println!("round,engine,id,commit_ns,read_ns");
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
        let mut log = Vec::new();
        for id in 0..144 {
            let expected = item(id);
            for pc in [r % 2 == 0, r % 2 != 0] {
                let rows = expected.clone();
                let now = Instant::now();
                if pc {
                    publish(&mut t, rows)?;
                } else {
                    insert(&mut c, rows)?;
                }
                let elapsed = now.elapsed().as_nanos();
                let now = Instant::now();
                let body: Vec<u8> = if pc {
                    t.get(&id)?.unwrap()
                } else {
                    c.prepare_cached("SELECT v FROM kv WHERE k=?")?
                        .query_row([id as i64], |r| r.get(0))?
                };
                let read = now.elapsed().as_nanos();
                assert_eq!(body, expected[0].1);
                log.push((id, if pc { "pc" } else { "sqlite" }, elapsed, read));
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
        drop(t);
        drop(c);
        let t = Tree::open(&tree, 1)?;
        let c = Connection::open(&path)?;
        let mut expected: Vec<_> = (0..144).flat_map(item).collect();
        expected.sort();
        assert_eq!(t.range(&0, &u64::MAX)?, expected);
        let mut stmt = c.prepare("SELECT k,v FROM kv ORDER BY k")?;
        let sql = stmt
            .query_map([], |r| {
                Ok((r.get::<_, i64>(0)? as u64, r.get::<_, Vec<u8>>(1)?))
            })?
            .collect::<rusqlite::Result<Vec<_>>>()?;
        assert_eq!(sql, expected);
        for (id, e, w, q) in log {
            println!("{r},{e},{id},{w},{q}");
        }
    }
    Ok(())
}
