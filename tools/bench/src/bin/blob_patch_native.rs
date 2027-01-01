//! RocksDB and LMDB adapters for the chunked-value patch trace of
//! `examples/blob_patch.rs`.
//!
//! Usage: `blob_patch_native <lmdb|rocksdb> <dir> <chunk> <total> <patch>`
//! with the initial bytes and the patches on standard input. With empty
//! input it writes the stored bytes to standard output instead.
//!
//! The exit status names the failed check, as in the C++ program this
//! replaces. A read returns an owned copy of the value, made once from the
//! engine's bytes inside the timed region.
use persist_bench::cast;
use persist_bench::native::{lmdb, rocks};
use std::{
    env,
    error::Error,
    fs,
    io::{self, Read, Write},
    path::Path,
    process::ExitCode,
    time::Instant,
};

type Res<T = ()> = Result<T, Box<dyn Error>>;

const LMDB_MAP_BYTES: usize = 512 << 20;
/// Each patch on standard input starts with its byte position.
const POSITION_BYTES: usize = 8;

trait Store: Sized {
    fn open(path: &Path, create: bool) -> Res<Self>;
    fn read(&self, k: u64) -> Res<Vec<u8>>;
    /// Store `data` as consecutive chunks of `size` bytes from key `k`, in
    /// one durable commit.
    fn write(&self, k: u64, data: &[u8], size: usize) -> Res;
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

    fn read(&self, k: u64) -> Res<Vec<u8>> {
        let value = self
            .db
            .get(&self.latest, &k.to_be_bytes())?
            .ok_or("missing chunk")?;
        Ok(value.bytes().to_vec())
    }

    fn write(&self, k: u64, data: &[u8], size: usize) -> Res {
        let mut batch = rocks::WriteBatch::new();
        for (k, chunk) in (k..).zip(data.chunks_exact(size)) {
            batch.put(&k.to_be_bytes(), chunk);
        }
        Ok(self.db.write(&self.sync, &mut batch)?)
    }
}

struct Lmdb {
    env: lmdb::Env,
}

impl Store for Lmdb {
    fn open(path: &Path, _create: bool) -> Res<Self> {
        Ok(Self {
            env: lmdb::Env::open(path, LMDB_MAP_BYTES, 0)?,
        })
    }

    fn read(&self, k: u64) -> Res<Vec<u8>> {
        let txn = self.env.read()?;
        let db = txn.dbi()?;
        Ok(txn
            .get(db, &k.to_be_bytes())?
            .ok_or("missing chunk")?
            .to_vec())
    }

    fn write(&self, k: u64, data: &[u8], size: usize) -> Res {
        let mut txn = self.env.write()?;
        let db = txn.dbi()?;
        for (k, chunk) in (k..).zip(data.chunks_exact(size)) {
            txn.put(db, &k.to_be_bytes(), chunk, 0)?;
        }
        Ok(txn.commit()?)
    }
}

fn nanos(since: Instant) -> u64 {
    cast::to_u64(since.elapsed().as_nanos())
}

fn run<S: Store>(path: &Path, size: usize, total: usize, patch: usize) -> Res<u8> {
    if size == 0 || total == 0 || patch == 0 || !total.is_multiple_of(size) {
        return Ok(2);
    }
    if !size.is_multiple_of(patch) && !patch.is_multiple_of(size) {
        return Ok(2);
    }
    let mut input = Vec::new();
    io::stdin().read_to_end(&mut input)?;
    let db = S::open(path, !input.is_empty())?;
    let mut out = io::stdout().lock();
    if input.is_empty() {
        for i in 0..(total / size) as u64 {
            out.write_all(&db.read(i)?)?;
        }
        return Ok(0);
    }
    let record = POSITION_BYTES + patch;
    if input.len() < total || !(input.len() - total).is_multiple_of(record) {
        return Ok(3);
    }
    db.write(0, &input[..total], size)?;
    let (mut times, mut probes) = (Vec::new(), Vec::new());
    let mut trace = Vec::new();
    let (mut offset, mut count) = (0, 0);
    if let Some(path) = env::var_os("PC_MIX_TRACE") {
        let (Ok(bytes), Ok(text)) = (fs::read(path), env::var("PC_MIX_COUNT")) else {
            return Ok(6);
        };
        trace = bytes;
        count = text.parse()?;
    }
    for record in input[total..].chunks_exact(record) {
        let (pos, src) = record.split_at(POSITION_BYTES);
        let pos = cast::to_usize(u64::from_le_bytes(pos.try_into()?));
        if pos >= total || !pos.is_multiple_of(patch) || patch > total - pos {
            return Ok(4);
        }
        let k = (pos / size) as u64;
        let t = Instant::now();
        if size <= patch {
            db.write(k, src, size)?;
        } else {
            let mut v = db.read(k)?;
            if v.len() != size {
                return Ok(5);
            }
            v[pos % size..pos % size + patch].copy_from_slice(src);
            db.write(k, &v, size)?;
        }
        times.push(nanos(t));
        for _ in 0..count {
            if trace.len() - offset < POSITION_BYTES + size {
                return Ok(7);
            }
            let id = u64::from_le_bytes(trace[offset..offset + POSITION_BYTES].try_into()?);
            let start = Instant::now();
            let value = db.read(id)?;
            probes.push(nanos(start));
            if trace[offset + POSITION_BYTES..offset + POSITION_BYTES + size] != value {
                return Ok(8);
            }
            offset += POSITION_BYTES + size;
        }
    }
    if offset != trace.len() {
        return Ok(9);
    }
    let mut err = io::stderr().lock();
    for t in probes {
        writeln!(err, "{t}")?;
    }
    for t in times {
        writeln!(out, "{t}")?;
    }
    Ok(0)
}

fn main() -> Res<ExitCode> {
    let args: Vec<String> = env::args().skip(1).collect();
    let [engine, path, size, total, patch] = args.as_slice() else {
        return Ok(ExitCode::from(1));
    };
    let (path, size, total, patch) = (
        Path::new(path),
        size.parse()?,
        total.parse()?,
        patch.parse()?,
    );
    let code = match engine.as_str() {
        "lmdb" => run::<Lmdb>(path, size, total, patch)?,
        "rocksdb" => run::<Rocks>(path, size, total, patch)?,
        _ => 1,
    };
    Ok(ExitCode::from(code))
}
