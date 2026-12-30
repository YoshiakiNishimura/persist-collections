//! Stock counts and request receipts share a single durable tree.
use persist_collections::{CachePolicy, DurableBPlusTree, MapChange, Postcard, ReadSession};
use serde::{Deserialize, Serialize};
use std::{env, io, path::Path};

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
enum Key {
    Location(u64),
    Request(u64),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
enum Record {
    Count(u64),
    Moved { from: u64, to: u64, qty: u64 },
}

type Stock = DurableBPlusTree<Key, Record, Postcard>;
const SCHEMA: u64 = 0x53544f434b02;
const USAGE: &str = "inventory DIR {put ID COUNT | move REQUEST FROM TO COUNT | list}";

fn invalid(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, message)
}
fn parse(s: &str) -> io::Result<u64> {
    s.parse().map_err(|_| invalid(USAGE))
}
fn put(id: u64, n: u64) -> MapChange<Key, Record> {
    MapChange::Associate {
        key: Key::Location(id),
        value: Record::Count(n),
    }
}
fn count(db: &mut ReadSession<Key, Record, Postcard>, id: u64) -> io::Result<u64> {
    match db.get(&Key::Location(id))? {
        Some(Record::Count(n)) => Ok(n),
        None => Ok(0),
        _ => Err(io::ErrorKind::InvalidData.into()),
    }
}

fn transfer(db: &mut Stock, request: u64, from: u64, to: u64, qty: u64) -> io::Result<()> {
    transfer_with_budget(db, request, from, to, qty, 64)
}

fn transfer_with_budget(
    db: &mut Stock,
    request: u64,
    from: u64,
    to: u64,
    qty: u64,
    attempts: u64,
) -> io::Result<()> {
    if from == to || qty == 0 {
        return Err(invalid("use different locations and a positive count"));
    }
    for _ in 0..attempts {
        let generation = db.generation();
        let key = Key::Request(request);
        let value = Record::Moved { from, to, qty };
        let mut view = match db.read_session(CachePolicy::All {
            pages: 16,
            bytes: 65536,
        }) {
            Ok(view) => view,
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                db.refresh()?;
                continue;
            }
            Err(e) => return Err(e),
        };
        if let Some(previous) = view.get(&key)? {
            return if previous == value {
                Ok(())
            } else {
                Err(invalid("request ID already used for another transfer"))
            };
        }
        let left = count(&mut view, from)?
            .checked_sub(qty)
            .ok_or_else(|| invalid("insufficient stock"))?;
        let right = count(&mut view, to)?
            .checked_add(qty)
            .ok_or_else(|| invalid("stock overflow"))?;
        drop(view);
        let mut tx = db.begin_write();
        tx.put(Key::Location(from), Record::Count(left));
        tx.put(Key::Location(to), Record::Count(right));
        tx.put(key, value);
        match tx.commit() {
            Ok(_) => return Ok(()),
            Err(e) if e.kind() == io::ErrorKind::WouldBlock && db.generation() != generation => {
                db.refresh()?;
                std::thread::yield_now();
            }
            Err(e) => return Err(e),
        }
    }
    Err(io::Error::new(io::ErrorKind::WouldBlock, "busy store"))
}

fn run(dir: &Path, args: &[String]) -> io::Result<()> {
    let mut db = Stock::open(dir, SCHEMA)?;
    match args {
        [cmd, id, n] if cmd == "put" => {
            db.publish(db.generation(), [put(parse(id)?, parse(n)?)])?;
        }
        [cmd, req, src, dst, n] if cmd == "move" => {
            transfer(&mut db, parse(req)?, parse(src)?, parse(dst)?, parse(n)?)?
        }
        [cmd] if cmd == "list" => {
            for row in db.range(&Key::Location(0), &Key::Location(u64::MAX))? {
                let (Key::Location(id), Record::Count(count)) = row else {
                    return Err(io::ErrorKind::InvalidData.into());
                };
                println!("{id}\t{count}");
            }
        }
        _ => return Err(invalid(USAGE)),
    }
    Ok(())
}

fn main() -> io::Result<()> {
    let mut args = env::args().skip(1);
    let dir = args.next().ok_or_else(|| invalid(USAGE))?;
    run(Path::new(&dir), &args.collect::<Vec<_>>())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn concurrent_transfers_preserve_stock() -> io::Result<()> {
        const WRITERS: u64 = 4;
        const PER_WRITER: u64 = 25;
        // A client may lose every race until the other writers finish.
        // Allow one conflict per competing publication, the shared request
        // and a final attempt. Keep the CLI's independent busy limit.
        const ATTEMPTS: u64 = (WRITERS - 1) * PER_WRITER + 2;
        let dir = tempfile::tempdir()?;
        let mut db = Stock::open(dir.path(), SCHEMA)?;
        db.publish(0, [put(1, 1000)])?;
        std::thread::scope(|scope| {
            for worker in 0..WRITERS {
                let path = dir.path();
                scope.spawn(move || {
                    let mut handle = Stock::open(path, SCHEMA).unwrap();
                    transfer_with_budget(&mut handle, 0, 1, 2, 1, ATTEMPTS).unwrap();
                    for i in 1..=PER_WRITER {
                        transfer_with_budget(
                            &mut handle,
                            worker * PER_WRITER + i,
                            1,
                            2,
                            1,
                            ATTEMPTS,
                        )
                        .unwrap();
                    }
                });
            }
        });
        let mut db = Stock::open(dir.path(), SCHEMA)?;
        transfer(&mut db, 0, 1, 2, 1)?;
        assert!(transfer(&mut db, 0, 1, 2, 2).is_err());
        assert!(transfer(&mut db, 101, 1, 2, 900).is_err());
        let mut view = db.read_session(CachePolicy::Disabled)?;
        assert_eq!((count(&mut view, 1)?, count(&mut view, 2)?), (899, 101));
        assert_eq!(db.generation(), 102);
        Ok(())
    }
}
