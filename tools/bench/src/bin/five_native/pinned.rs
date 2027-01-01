//! Two workloads that read at pinned snapshots: `run` holds an old and a new
//! snapshot across a write, and `points` replays the point-read trace of
//! `examples/five/points.rs` with the same clock positions.
use super::{Res, decode, nanos, require};
use persist_bench::cast;
use persist_bench::native::{lmdb, rocks};
use std::{cell::RefCell, io::Write, path::Path, time::Instant};

type Rows = Vec<(u64, u64)>;

const STEPS: u64 = 128;
const STRIDE: u64 = 128;
const COUNT: u64 = STEPS * STRIDE;
const MAP_BYTES: usize = 512 << 20;
/// `run` holds an old and a new snapshot at once.
const SIMULTANEOUS_PINS: usize = 2;

/// An engine that can hold several read snapshots while it writes.
pub(crate) trait Store: Sized {
    type Pin<'a>
    where
        Self: 'a;
    fn open(path: &Path) -> Res<Self>;
    /// Store `value` under `count` consecutive keys in one durable commit.
    fn write(&self, start: u64, count: u64, value: u64) -> Res;
    fn pin(&self) -> Res<Self::Pin<'_>>;
    fn release<'a>(&'a self, pin: Self::Pin<'a>);
    fn point(&self, pin: &Self::Pin<'_>, key: u64) -> Res<u64>;
    fn range(&self, pin: &Self::Pin<'_>, key: u64, width: u64) -> Res<Rows>;
}

/// LMDB opened with `MDB_NOTLS`, which lets this thread hold an old and a new
/// read transaction at once. The database handle is shared by all of them.
pub(crate) struct Lm {
    env: lmdb::Env,
    db: lmdb::Dbi,
}

impl Store for Lm {
    type Pin<'a> = lmdb::Txn<'a>;

    fn open(path: &Path) -> Res<Self> {
        let env = lmdb::Env::open(path, MAP_BYTES, lmdb::NOTLS)?;
        let txn = env.read()?;
        let db = txn.dbi()?;
        txn.commit()?;
        Ok(Self { env, db })
    }

    fn write(&self, start: u64, count: u64, value: u64) -> Res {
        let mut txn = self.env.write()?;
        for i in start..start + count {
            txn.put(self.db, &i.to_be_bytes(), &value.to_be_bytes(), 0)?;
        }
        Ok(txn.commit()?)
    }

    fn pin(&self) -> Res<lmdb::Txn<'_>> {
        Ok(self.env.read()?)
    }

    fn release<'a>(&'a self, pin: lmdb::Txn<'a>) {
        drop(pin);
    }

    fn point(&self, pin: &lmdb::Txn<'_>, key: u64) -> Res<u64> {
        decode(pin.get(self.db, &key.to_be_bytes())?.ok_or("missing key")?)
    }

    fn range(&self, pin: &lmdb::Txn<'_>, key: u64, width: u64) -> Res<Rows> {
        let mut cursor = pin.cursor(self.db)?;
        let mut out = Rows::new();
        for i in 0..width {
            let entry = if i == 0 {
                cursor.seek(&key.to_be_bytes())?
            } else {
                cursor.next_entry()?
            };
            let (k, v) = entry.ok_or("short range")?;
            out.push((decode(k)?, decode(v)?));
        }
        Ok(out)
    }
}

/// RocksDB with snapshots from `DB::GetSnapshot`.
pub(crate) struct Rd {
    db: rocks::Db,
    sync: rocks::WriteOptions,
    /// Read options for the pins, created before any clock starts.
    spare: RefCell<Vec<rocks::ReadOptions<'static>>>,
}

impl Store for Rd {
    type Pin<'a> = rocks::View<'a>;

    fn open(path: &Path) -> Res<Self> {
        let options = rocks::Options::uncompressed().create_if_missing(true);
        let spare = (0..SIMULTANEOUS_PINS)
            .map(|_| rocks::ReadOptions::latest())
            .collect();
        Ok(Self {
            db: rocks::Db::open(&options, path)?,
            sync: rocks::WriteOptions::new(true),
            spare: RefCell::new(spare),
        })
    }

    fn write(&self, start: u64, count: u64, value: u64) -> Res {
        let mut batch = rocks::WriteBatch::new();
        for i in start..start + count {
            batch.put(&i.to_be_bytes(), &value.to_be_bytes());
        }
        Ok(self.db.write(&self.sync, &mut batch)?)
    }

    fn pin(&self) -> Res<rocks::View<'_>> {
        let options = self.spare.borrow_mut().pop().ok_or("too many pins")?;
        Ok(self.db.view(options))
    }

    fn release<'a>(&'a self, pin: rocks::View<'a>) {
        self.spare.borrow_mut().push(pin.release());
    }

    fn point(&self, pin: &rocks::View<'_>, key: u64) -> Res<u64> {
        let value = self
            .db
            .get(pin.options(), &key.to_be_bytes())?
            .ok_or("missing key")?;
        decode(value.bytes())
    }

    fn range(&self, pin: &rocks::View<'_>, key: u64, width: u64) -> Res<Rows> {
        let mut iter = self.db.new_iterator(pin.options());
        let mut out = Rows::new();
        iter.seek(&key.to_be_bytes());
        while iter.valid() && (out.len() as u64) < width {
            out.push((decode(iter.key())?, decode(iter.value())?));
            iter.step();
        }
        iter.status()?;
        Ok(out)
    }
}

pub(crate) fn run<S: Store>(path: &Path, width: u64) -> Res {
    require(width == 16 || width == STRIDE)?;
    let mut samples = Vec::with_capacity(cast::to_usize(STEPS));
    let db = S::open(path)?;
    db.write(0, COUNT, 0)?;
    for i in 0..STEPS {
        let k = (i * 79 + 17) % STEPS * STRIDE;
        let start = Instant::now();
        let old = db.pin()?;
        require(db.point(&old, k)? == 0)?;
        let pin = nanos(start);
        let mut t = Instant::now();
        db.write(k, 1, 1)?;
        let commit = nanos(t);
        t = Instant::now();
        let fresh = db.pin()?;
        let x = db.point(&old, k)?;
        let a = db.range(&old, k, width)?;
        let y = db.point(&fresh, k)?;
        let b = db.range(&fresh, k, width)?;
        db.release(fresh);
        db.release(old);
        let read = nanos(t);
        samples.push([nanos(start), pin, commit, read]);
        require(x == 0 && y == 1 && a.len() as u64 == width && b.len() as u64 == width)?;
        for j in 0..width {
            require(a[cast::to_usize(j)] == (k + j, 0))?;
            require(b[cast::to_usize(j)] == (k + j, u64::from(j == 0)))?;
        }
    }
    drop(db);
    let start = Instant::now();
    let db = S::open(path)?;
    let mut out = std::io::stdout().lock();
    writeln!(out, "{}", nanos(start))?;
    let last = db.pin()?;
    for i in 0..COUNT {
        require(db.point(&last, i)? == u64::from(i % STRIDE == 0))?;
    }
    db.release(last);
    for [wall, pin, commit, read] in samples {
        writeln!(out, "{wall},{pin},{commit},{read}")?;
    }
    Ok(())
}

/// `trace` holds, for each of the 128 steps, the key to write and then
/// `width` keys to read.
pub(crate) fn points<S: Store>(path: &Path, width: u64, trace: &[u64]) -> Res {
    require(matches!(width, 1 | 19 | 99))?;
    let (steps, width) = (cast::to_usize(STEPS), cast::to_usize(width));
    require(trace.len() >= steps * (width + 1))?;
    let trace = &trace[..steps * (width + 1)];
    require(trace.iter().all(|&k| k < COUNT))?;
    let mut expected = vec![0u64; cast::to_usize(COUNT)];
    let mut answers = vec![0u64; steps * width];
    let mut times = vec![0u64; steps * width];
    let mut batches = vec![(0u64, 0u64); steps];
    let db = S::open(path)?;
    db.write(0, COUNT, 0)?;
    for i in 0..steps {
        let line = &trace[i * (width + 1)..(i + 1) * (width + 1)];
        let mut start = Instant::now();
        db.write(line[0], 1, i as u64 + 1)?;
        let write = nanos(start);
        start = Instant::now();
        let pin = db.pin()?;
        for j in 0..width {
            let key = line[j + 1];
            let t = Instant::now();
            let v = db.point(&pin, key)?;
            times[i * width + j] = nanos(t);
            answers[i * width + j] = v;
        }
        db.release(pin);
        batches[i] = (write, nanos(start));
        expected[cast::to_usize(line[0])] = i as u64 + 1;
        for j in 0..width {
            require(answers[i * width + j] == expected[cast::to_usize(line[j + 1])])?;
        }
    }
    drop(db);
    let db = S::open(path)?;
    let pin = db.pin()?;
    for i in 0..COUNT {
        require(db.point(&pin, i)? == expected[cast::to_usize(i)])?;
    }
    db.release(pin);
    let mut out = std::io::stdout().lock();
    writeln!(out, "0,0")?;
    for i in 0..steps {
        write!(out, "{},{}", batches[i].0, batches[i].1)?;
        for j in 0..width {
            write!(out, ",{}", times[i * width + j])?;
        }
        writeln!(out)?;
    }
    Ok(())
}
