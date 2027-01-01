//! RocksDB and LMDB single-writer registration: two uniqueness probes, then
//! one durable batch. Pair with `examples/register_five.rs`.
//!
//! Usage: `register_native <lmdb|rocksdb> <dir> <rows> <load|verify>` with
//! the rows on standard input.
//!
//! A lookup returns an owned copy of the value, made once from the engine's
//! bytes, as the C++ program this replaces returned a `std::string`.
use persist_bench::cast;
use persist_bench::native::{lmdb, rocks};
use std::{
    env,
    error::Error,
    io::{self, Read, Write},
    path::Path,
    process::ExitCode,
    thread,
    time::Instant,
};

#[path = "../../examples/five/clients.rs"]
mod clients;

type Res<T = ()> = Result<T, Box<dyn Error>>;
type Pair = (Vec<u8>, Vec<u8>);
/// One registration: a row and seven index entries.
type Tx = [Pair; PAIRS];
/// A scanned row. Its key is copied out of the engine without a heap
/// allocation, as the C++ program's 8-byte `std::string` keys were held inline.
type Rows = Vec<([u8; KEY_BYTES], Vec<u8>)>;

const PAIRS: usize = 8;
const KEY_BYTES: usize = 8;
const ROW_BYTES: usize = 1024;
const ENTRY_BYTES: usize = 8;
/// The first two keys of a registration must be new.
const UNIQUE_KEYS: usize = 2;
const LMDB_MAP_BYTES: usize = 1 << 30;
const LCG_MUL: u32 = 1_664_525;
const LCG_ADD: u32 = 1_013_904_223;
/// Lookups that `REGISTER_EXIT` times after reopening.
const REOPEN_PROBES: usize = 34;

fn require(ok: bool) -> Res {
    if ok {
        Ok(())
    } else {
        Err("registration mismatch".into())
    }
}

fn copied(key: &[u8]) -> Res<[u8; KEY_BYTES]> {
    Ok(key.try_into().map_err(|_| "unexpected key length")?)
}

fn nanos(since: Instant) -> u64 {
    cast::to_u64(since.elapsed().as_nanos())
}

fn flag(name: &str) -> bool {
    env::var_os(name).is_some()
}

/// Wait to be killed. The caller has reported what it measured.
fn park_forever() -> ! {
    loop {
        thread::park();
    }
}

trait Store: Sized {
    fn open(path: &Path, create: bool) -> Res<Self>;
    fn get(&self, key: &[u8]) -> Res<Option<Vec<u8>>>;
    /// Register `group` in one durable commit unless one of its unique keys
    /// exists. Returns whether it was registered.
    fn put(&self, group: &[Tx]) -> Res<bool>;
    /// Time range scans over the first key of each registration.
    fn ranges(&self, data: &[Tx]) -> Res;
    /// Finish background work whose cost belongs to the writes.
    fn drain(&self) -> Res;
}

/// Two passes of range scans; the second is reported.
fn scans(data: &[Tx], mut scan: impl FnMut(&[u8], &[u8], usize) -> Res<Rows>) -> Res {
    let mut seed = u32::from_be_bytes(data[0][0].1[..4].try_into()?);
    let mut times = Vec::new();
    for _ in 0..2 {
        times.clear();
        for _ in 0..256 {
            for width in [1usize, 8, 32, 256] {
                seed = seed.wrapping_mul(LCG_MUL).wrapping_add(LCG_ADD);
                let i = ((u64::from(seed) * (data.len() + 1 - width) as u64) >> 32) as usize;
                let start = Instant::now();
                let rows = scan(&data[i][0].0, &data[i + width - 1][0].0, width)?;
                times.push((width, i, nanos(start)));
                require(rows.len() == width)?;
                require(
                    rows.iter()
                        .zip(&data[i..])
                        .all(|(row, tx)| row.0 == *tx[0].0 && row.1 == tx[0].1),
                )?;
            }
        }
    }
    let mut out = io::stdout().lock();
    for (n, i, t) in times {
        writeln!(out, "{n},{i},{t}")?;
    }
    Ok(())
}

struct Rocks {
    db: rocks::Db,
    latest: rocks::ReadOptions<'static>,
    sync: rocks::WriteOptions,
}

impl Store for Rocks {
    fn open(path: &Path, create: bool) -> Res<Self> {
        let options = rocks::Options::uncompressed().create_if_missing(create);
        Ok(Self {
            db: rocks::Db::open(&options, path)?,
            latest: rocks::ReadOptions::latest(),
            sync: rocks::WriteOptions::new(true),
        })
    }

    fn get(&self, key: &[u8]) -> Res<Option<Vec<u8>>> {
        Ok(self
            .db
            .get(&self.latest, key)?
            .map(|value| value.bytes().to_vec()))
    }

    fn put(&self, group: &[Tx]) -> Res<bool> {
        for tx in group {
            if self.get(&tx[0].0)?.is_some() || self.get(&tx[1].0)?.is_some() {
                return Ok(false);
            }
        }
        let mut batch = rocks::WriteBatch::new();
        for (key, value) in group.iter().flatten() {
            batch.put(key, value);
        }
        self.db.write(&self.sync, &mut batch)?;
        Ok(true)
    }

    fn ranges(&self, data: &[Tx]) -> Res {
        let mut iter = self.db.new_iterator(&self.latest);
        scans(data, |lo, hi, n| {
            let mut out = Rows::with_capacity(n);
            iter.seek(lo);
            while iter.valid() && iter.key() <= hi {
                out.push((copied(iter.key())?, iter.value().to_vec()));
                iter.step();
            }
            iter.status()?;
            Ok(out)
        })
    }

    fn drain(&self) -> Res {
        Ok(self.db.flush()?)
    }
}

struct Lmdb {
    env: lmdb::Env,
    table: lmdb::Dbi,
}

impl Store for Lmdb {
    fn open(path: &Path, create: bool) -> Res<Self> {
        let flags = if create { 0 } else { lmdb::RDONLY };
        let env = lmdb::Env::open(path, LMDB_MAP_BYTES, flags)?;
        let txn = env.read()?;
        let table = txn.dbi()?;
        txn.commit()?;
        Ok(Self { env, table })
    }

    fn get(&self, key: &[u8]) -> Res<Option<Vec<u8>>> {
        let txn = self.env.read()?;
        Ok(txn.get(self.table, key)?.map(<[u8]>::to_vec))
    }

    fn put(&self, group: &[Tx]) -> Res<bool> {
        let mut txn = self.env.write()?;
        for tx in group {
            for (key, _) in &tx[..UNIQUE_KEYS] {
                if txn.get(self.table, key)?.is_some() {
                    return Ok(false);
                }
            }
        }
        for (key, value) in group.iter().flatten() {
            txn.put(self.table, key, value, 0)?;
        }
        txn.commit()?;
        Ok(true)
    }

    fn ranges(&self, data: &[Tx]) -> Res {
        let txn = self.env.read()?;
        let mut cursor = txn.cursor(self.table)?;
        scans(data, |lo, hi, n| {
            let mut out = Rows::with_capacity(n);
            let mut entry = cursor.seek(lo)?;
            while let Some((k, v)) = entry {
                if txn.cmp(self.table, k, hi).is_gt() {
                    break;
                }
                out.push((copied(k)?, v.to_vec()));
                entry = cursor.next_entry()?;
            }
            Ok(out)
        })
    }

    fn drain(&self) -> Res {
        Ok(())
    }
}

fn run<S: Store>(path: &Path, data: &[Tx], verify: bool) -> Res {
    let start_open = Instant::now();
    let db = S::open(path, !verify)?;
    if verify {
        if flag("REGISTER_RANGE") {
            db.ranges(data)?;
        }
        if flag("REGISTER_EXIT") {
            for j in 0..REOPEN_PROBES {
                let i = match j {
                    0 => 0,
                    1 => data.len() - 1,
                    _ => ((j - 2) * 173 + 19) % data.len(),
                };
                require(db.get(&data[i][0].0)?.as_ref() == Some(&data[i][0].1))?;
            }
            println!("{}", nanos(start_open));
        }
        for (key, value) in data.iter().flatten() {
            require(db.get(key)?.as_ref() == Some(value))?;
        }
        return Ok(());
    }
    let n = match env::var("REGISTER_WIDTH") {
        Ok(text) => text.parse()?,
        Err(_) => 1,
    };
    require(n != 0 && data.len().is_multiple_of(n))?;
    if let Ok(count) = env::var("REGISTER_CLIENTS") {
        // Returns only on failure; a successful run waits to be killed.
        clients::clients_run(|i, j| db.put(&data[i..j]), data.len(), count.parse()?, n)?;
        return Err("client queue stopped".into());
    }
    if flag("REGISTER_FIFO") {
        let mut ends = Vec::with_capacity(data.len() / n);
        let clock = Instant::now();
        for group in data.chunks_exact(n) {
            require(db.put(group)?)?;
            ends.push(nanos(clock));
        }
        let mut out = io::stdout().lock();
        for end in ends {
            writeln!(out, "{end}")?;
        }
        writeln!(out, "ready")?;
        out.flush()?;
        park_forever();
    }
    let mut times = Vec::new();
    for g in (0..data.len()).step_by(n) {
        let start = Instant::now();
        require(db.put(&data[g..g + n])?)?;
        let write = nanos(start);
        let mut reads = 0;
        for i in g..g + n {
            let old = &data[(i * 7919 + 17) % (i + 1)];
            let begin = Instant::now();
            let v = db.get(&old[0].0)?;
            reads += nanos(begin);
            require(v.as_ref() == Some(&old[0].1))?;
        }
        times.push((write, reads));
    }
    if let Ok(mode) = env::var("REGISTER_EXIT") {
        if mode == "kill" {
            println!("ready");
            io::stdout().flush()?;
            park_forever();
        }
        return require(mode == "close");
    }
    let mut bad = data[0].clone();
    bad[0].0 = vec![0xff; KEY_BYTES];
    require(!db.put(std::slice::from_ref(&bad))?)?;
    require(db.get(&bad[0].0)?.is_none())?;
    require(!db.put(&data[..1])?)?;
    let mut out = io::stdout().lock();
    if flag("REGISTER_DRAIN") {
        let start = Instant::now();
        db.drain()?;
        writeln!(out, "{}", nanos(start))?;
        out.flush()?;
    }
    for (write, reads) in times {
        writeln!(out, "{write},{reads}")?;
    }
    Ok(())
}

/// `rows` registrations from standard input, which must hold nothing else.
fn read_rows(rows: usize) -> Res<Vec<Tx>> {
    let mut input = io::stdin().lock();
    let mut field = |len: usize| -> Res<Vec<u8>> {
        let mut bytes = vec![0; len];
        input.read_exact(&mut bytes)?;
        Ok(bytes)
    };
    let mut data = Vec::with_capacity(rows);
    for _ in 0..rows {
        let mut tx: Tx = Default::default();
        for (i, pair) in tx.iter_mut().enumerate() {
            let key = field(KEY_BYTES)?;
            *pair = (key, field(if i == 0 { ROW_BYTES } else { ENTRY_BYTES })?);
        }
        data.push(tx);
    }
    require(input.read(&mut [0])? == 0)?;
    Ok(data)
}

fn main() -> Res<ExitCode> {
    let args: Vec<String> = env::args().skip(1).collect();
    let [engine, path, rows, mode] = args.as_slice() else {
        return Err("registration mismatch".into());
    };
    let data = read_rows(rows.parse()?)?;
    require(!data.is_empty())?;
    let verify = mode == "verify";
    require(verify || mode == "load")?;
    match engine.as_str() {
        "lmdb" => run::<Lmdb>(Path::new(path), &data, verify)?,
        "rocksdb" => run::<Rocks>(Path::new(path), &data, verify)?,
        _ => return Ok(ExitCode::FAILURE),
    }
    Ok(ExitCode::SUCCESS)
}
