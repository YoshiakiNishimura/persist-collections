//! RocksDB and LMDB adapters for the same trace as `examples/five.rs`.
//!
//! Usage: `five_native <lmdb|rocksdb> <dir> <width> [insert|overwrite|pinned|points]`
//!
//! Every engine call is in the same place relative to the clocks as in the
//! C++ program this replaces. Option objects the C++ program built on the
//! stack are created once, before any clock starts.
use persist_bench::cast;
use persist_bench::native::{lmdb, rocks};
use std::{
    env,
    error::Error,
    io::{self, Read, Write},
    path::Path,
    time::Instant,
};

mod pinned;

type Res<T = ()> = Result<T, Box<dyn Error>>;

/// Keys of the base table and the multiplier of the key permutation.
const ROWS: u64 = 100_000;
const MAP_BYTES: usize = 512 << 20;

fn require(ok: bool) -> Res {
    if ok {
        Ok(())
    } else {
        Err("mismatched record".into())
    }
}

fn decode(bytes: &[u8]) -> Res<u64> {
    Ok(u64::from_be_bytes(
        bytes.try_into().map_err(|_| "mismatched record")?,
    ))
}

fn key(i: u64) -> u64 {
    (i * 7919 + 17) % ROWS
}

fn nanos(since: Instant) -> u64 {
    cast::to_u64(since.elapsed().as_nanos())
}

/// One read or write of a transaction: `(key, value)` is stored, or read and
/// compared.
type Op<'a> = &'a mut dyn FnMut(u64, u64) -> Res;

/// The operations the trace needs from an engine.
trait Store: Sized {
    fn open(path: &Path) -> Res<Self>;
    /// Run `body` inside one write transaction or one read snapshot.
    fn transaction(&mut self, write: bool, body: &mut dyn FnMut(Op) -> Res) -> Res;
    /// Run `ranges` with a scan of `[lo, hi]` that appends decoded rows.
    fn scan(&mut self) -> Res;
}

/// 200 range scans of 1,000 rows; the last 100 are reported.
fn run_ranges(mut scan: impl FnMut(u64, u64, &mut Vec<(u64, u64)>) -> Res) -> Res {
    let mut rows = Vec::with_capacity(1000);
    let mut times = Vec::new();
    let mut total = 0;
    for i in 0..200u64 {
        let lo = ((i % 100 * 7919 + 17) % 100_000) % 99_001;
        rows.clear();
        let start = Instant::now();
        scan(lo, lo + 999, &mut rows)?;
        let ns = nanos(start);
        require(rows.len() == 1000)?;
        for (j, row) in rows.iter().enumerate() {
            let k = lo + j as u64;
            require(*row == (k, k * 31 + 7))?;
        }
        if i >= 100 {
            times.push(ns);
            total += ns;
        }
    }
    times.sort_unstable();
    println!("{total},{},{}", times[49], times[98]);
    Ok(())
}

struct Lmdb {
    env: lmdb::Env,
}

impl Store for Lmdb {
    fn open(path: &Path) -> Res<Self> {
        Ok(Self {
            env: lmdb::Env::open(path, MAP_BYTES, 0)?,
        })
    }

    fn transaction(&mut self, write: bool, body: &mut dyn FnMut(Op) -> Res) -> Res {
        if write {
            let mut txn = self.env.write()?;
            let db = txn.dbi()?;
            body(&mut |k, v| Ok(txn.put(db, &k.to_be_bytes(), &v.to_be_bytes(), 0)?))?;
            txn.commit()?;
        } else {
            let txn = self.env.read()?;
            let db = txn.dbi()?;
            body(&mut |k, v| {
                let got = txn.get(db, &k.to_be_bytes())?.ok_or("missing key")?;
                require(got == v.to_be_bytes())
            })?;
        }
        Ok(())
    }

    fn scan(&mut self) -> Res {
        let txn = self.env.read()?;
        let db = txn.dbi()?;
        let mut cursor = txn.cursor(db)?;
        run_ranges(|lo, hi, rows| {
            let mut entry = cursor.seek(&lo.to_be_bytes())?;
            while let Some((k, v)) = entry {
                let k = decode(k)?;
                if k > hi {
                    break;
                }
                rows.push((k, decode(v)?));
                entry = cursor.next_entry()?;
            }
            Ok(())
        })
    }
}

struct Rocks {
    db: rocks::Db,
    sync: rocks::WriteOptions,
    /// Reused by every read transaction; `None` only while one is running.
    read: Option<rocks::ReadOptions<'static>>,
}

impl Store for Rocks {
    fn open(path: &Path) -> Res<Self> {
        let options = rocks::Options::uncompressed().create_if_missing(true);
        Ok(Self {
            db: rocks::Db::open(&options, path)?,
            sync: rocks::WriteOptions::new(true),
            read: Some(rocks::ReadOptions::latest()),
        })
    }

    fn transaction(&mut self, write: bool, body: &mut dyn FnMut(Op) -> Res) -> Res {
        if write {
            let mut batch = rocks::WriteBatch::new();
            body(&mut |k, v| {
                batch.put(&k.to_be_bytes(), &v.to_be_bytes());
                Ok(())
            })?;
            self.db.write(&self.sync, &mut batch)?;
        } else {
            let view = self.db.view(self.read.take().expect("read options"));
            let result = body(&mut |k, v| {
                let got = self
                    .db
                    .get(view.options(), &k.to_be_bytes())?
                    .ok_or("missing key")?;
                require(got.bytes() == v.to_be_bytes())
            });
            self.read = Some(view.release());
            result?;
        }
        Ok(())
    }

    fn scan(&mut self) -> Res {
        let latest = rocks::ReadOptions::latest();
        let mut iter = self.db.new_iterator(&latest);
        run_ranges(|lo, hi, rows| {
            iter.seek(&lo.to_be_bytes());
            while iter.valid() {
                let k = decode(iter.key())?;
                if k > hi {
                    break;
                }
                rows.push((k, decode(iter.value())?));
                iter.step();
            }
            Ok(iter.status()?)
        })
    }
}

fn number(name: &str) -> Res<Option<u64>> {
    env::var(name)
        .ok()
        .map(|text| Ok(text.parse()?))
        .transpose()
}

fn run<S: Store>(path: &Path, width: u64, stride: u64, offset: u64) -> Res {
    let mut db = S::open(path)?;
    let mut t = Instant::now();
    db.transaction(true, &mut |op| {
        for k in 0..ROWS {
            op(stride * k, k * 31 + 7)?;
        }
        Ok(())
    })?;
    if width == 0 {
        return db.scan();
    }
    let load = nanos(t);
    t = Instant::now();
    db.transaction(false, &mut |op| {
        for i in 0..10_000 {
            op(stride * key(i), key(i) * 31 + 7)?;
        }
        Ok(())
    })?;
    let read = nanos(t);
    let mut times = Vec::new();
    let mut total = 0;
    if width == 9 {
        times.reserve(1024);
        let (mut views, mut reads) = (0, 0);
        let start = Instant::now();
        for i in 0..1024u64 {
            let k = key(i);
            t = Instant::now();
            db.transaction(true, &mut |op| op(k, k * 31 + 8))?;
            let ns = nanos(t);
            times.push(ns);
            total += ns;
            t = Instant::now();
            db.transaction(false, &mut |op| {
                let r = Instant::now();
                for j in 0..9 {
                    let n = (i + j * 12347) % ROWS;
                    op(key(n), key(n) * 31 + 7 + u64::from(n <= i))?;
                }
                reads += nanos(r);
                Ok(())
            })?;
            views += nanos(t);
        }
        let wall = nanos(start);
        drop(db);
        let mut db = S::open(path)?;
        db.transaction(false, &mut |op| {
            for i in 0..ROWS {
                op(key(i), key(i) * 31 + 7 + u64::from(i < 1024))?;
            }
            Ok(())
        })?;
        times.sort_unstable();
        println!(
            "{wall},{},{reads},{total},{},{}",
            views - reads,
            times[511],
            times[1013]
        );
        return Ok(());
    }
    let detail = env::var_os("PC_INSERT_DETAIL").is_some() && offset != 0;
    let count = match number("PC_INSERT_COUNT")? {
        Some(count) if detail => count,
        _ => 1024,
    };
    require(count != 0 && count <= 1024 && count % width == 0)?;
    let ratio = number("PC_GROUP_READS")?.unwrap_or(0);
    require(ratio == 0 || (detail && width == 128 && (ratio == 1 || ratio == 9)))?;
    let mut lookups = Vec::with_capacity(cast::to_usize(count / width));
    times.reserve(cast::to_usize(count / width));
    eprintln!("BEGIN-UPDATES");
    let begin = Instant::now();
    let mut start = 0;
    while start < count {
        t = Instant::now();
        db.transaction(true, &mut |op| {
            for i in start..start + width {
                op(stride * key(i) + offset, key(i) * 31 + 8)?;
            }
            Ok(())
        })?;
        let ns = nanos(t);
        times.push(ns);
        total += ns;
        if ratio != 0 {
            t = Instant::now();
            db.transaction(false, &mut |op| {
                for i in start..start + width {
                    op(2 * key(i) + 1, key(i) * 31 + 8)?;
                    for j in 1..ratio {
                        let k = key(i + j * 12347);
                        op(2 * k, k * 31 + 7)?;
                    }
                }
                Ok(())
            })?;
            lookups.push(nanos(t));
        }
        start += width;
    }
    let wall = nanos(begin);
    eprintln!("END-UPDATES");
    drop(db);
    t = Instant::now();
    let mut db = S::open(path)?;
    let reopen = nanos(t);
    db.transaction(false, &mut |op| {
        for i in 0..ROWS {
            op(
                stride * key(i),
                key(i) * 31 + 7 + u64::from(offset == 0 && i < 1024),
            )?;
        }
        for i in 0..count * offset {
            op(stride * key(i) + 1, key(i) * 31 + 8)?;
        }
        Ok(())
    })?;
    let mut out = io::stdout().lock();
    if detail {
        writeln!(out, "{wall},0,{reopen}")?;
        for ns in times.iter().chain(&lookups) {
            writeln!(out, "{ns}")?;
        }
        return Ok(());
    }
    times.sort_unstable();
    writeln!(
        out,
        "{load},{read},{total},{},{}",
        times[(times.len() - 1) / 2],
        times[(times.len() * 99 - 1) / 100]
    )?;
    Ok(())
}

fn main() -> Res {
    let args: Vec<String> = env::args().skip(1).collect();
    let (engine, path, width, mode) = match args.as_slice() {
        [engine, path, width] => (engine.as_str(), Path::new(path), width.parse()?, ""),
        [engine, path, width, mode] => (
            engine.as_str(),
            Path::new(path),
            width.parse()?,
            mode.as_str(),
        ),
        _ => return Err("usage: five_native <lmdb|rocksdb> <dir> <width> [mode]".into()),
    };
    require(engine == "lmdb" || engine == "rocksdb")?;
    let lmdb = engine == "lmdb";
    match mode {
        "points" if lmdb => return pinned::points::<pinned::Lm>(path, width, &read_trace()?),
        "points" => return pinned::points::<pinned::Rd>(path, width, &read_trace()?),
        "pinned" if lmdb => return pinned::run::<pinned::Lm>(path, width),
        "pinned" => return pinned::run::<pinned::Rd>(path, width),
        _ => {}
    }
    require(matches!(width, 9 | 0 | 1 | 128))?;
    require(
        mode.is_empty()
            || ((width == 1 || width == 128) && mode == "insert")
            || (width == 1 && mode == "overwrite"),
    )?;
    let stride = if mode.is_empty() { 1 } else { 2 };
    let offset = u64::from(mode == "insert");
    if lmdb {
        run::<Lmdb>(path, width, stride, offset)
    } else {
        run::<Rocks>(path, width, stride, offset)
    }
}

/// The whitespace-separated numbers on standard input.
fn read_trace() -> Res<Vec<u64>> {
    let mut text = String::new();
    io::stdin().read_to_string(&mut text)?;
    text.split_ascii_whitespace()
        .map(|word| Ok(word.parse()?))
        .collect()
}
