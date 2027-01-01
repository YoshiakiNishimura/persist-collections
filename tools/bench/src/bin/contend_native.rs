//! RocksDB and LMDB adapters for the 256-operation read-modify-write trace
//! of `examples/contend.rs`.
//!
//! Usage: `contend_native <lmdb|rocksdb|mutex> <dir> <hot|shared|partition|…> [clients]`
//!
//! `rocksdb` uses an `OptimisticTransactionDB` and retries on a detected
//! conflict; `mutex` uses the same database with one process-wide lock
//! around each transaction. LMDB serializes writers itself.
//!
//! Each client thread creates the option objects it needs before the start
//! gate, where the C++ program this replaces built them on the stack.
use persist_bench::cast;
use persist_bench::native::{lmdb, rocks};
use std::{
    env,
    error::Error,
    path::Path,
    sync::{Barrier, Mutex},
    thread,
    time::{Duration, Instant},
};

type Res<T = ()> = Result<T, Box<dyn Error + Send + Sync>>;

/// Increments in one run, shared among the clients.
const OPERATIONS: u64 = 256;
const LMDB_MAP_BYTES: usize = 512 << 20;
/// A client gives up after this many failed attempts at one increment.
const RETRY_LIMIT: u64 = 1024;
/// Backoff after the n-th failure: a random wait of up to
/// `BACKOFF_MICROS << min(n - 1, BACKOFF_DOUBLINGS)` microseconds.
const BACKOFF_MICROS: u64 = 100;
const BACKOFF_DOUBLINGS: u64 = 6;
const LCG: u64 = 6_364_136_223_846_793_005;

fn require(ok: bool) -> Res {
    if ok {
        Ok(())
    } else {
        Err("invalid counter or retry limit".into())
    }
}

fn decode(bytes: &[u8]) -> Res<u64> {
    Ok(u64::from_be_bytes(
        bytes
            .try_into()
            .map_err(|_| "invalid counter or retry limit")?,
    ))
}

/// The shape of the trace, fixed by the command line and environment.
#[derive(Clone, Copy)]
struct Trace {
    clients: u64,
    /// Number of counters.
    domain: u64,
    /// Distance between the counters of two clients.
    stride: u64,
    range_width: u64,
    /// Each increment first reads a range of counters.
    intervals: bool,
    /// All clients read the same range.
    common: bool,
    /// LMDB reads the range with a cursor instead of point reads.
    streaming: bool,
}

impl Trace {
    fn first(&self, k: u64) -> u64 {
        if self.common { 0 } else { k }
    }

    fn width(&self) -> u64 {
        if self.intervals { self.range_width } else { 1 }
    }
}

trait Store: Sized + Sync {
    /// What one client thread keeps between its transactions.
    type Client;
    type Pin<'a>
    where
        Self: 'a;
    fn open(path: &Path, create: bool, trace: Trace) -> Res<Self>;
    fn client(&self) -> Self::Client;
    /// Add one to counter `k` after reading its range. `None` means the
    /// engine detected a conflict; `Some` carries the sum of the range.
    fn inc(&self, client: &mut Self::Client, k: u64) -> Res<Option<u64>>;
    fn get(&self, k: u64) -> Res<u64>;
    /// Hold a snapshot of the initial state for the whole run.
    fn pin(&self) -> Res<Self::Pin<'_>>;
    fn verify_pin(&self, pin: &Self::Pin<'_>) -> Res;
}

struct Lmdb {
    env: lmdb::Env,
    db: lmdb::Dbi,
    trace: Trace,
}

impl Lmdb {
    fn read(&self, txn: &lmdb::Txn<'_>, k: u64) -> Res<u64> {
        decode(
            txn.get(self.db, &k.to_be_bytes())?
                .ok_or("missing counter")?,
        )
    }
}

impl Store for Lmdb {
    type Client = ();
    type Pin<'a> = lmdb::Txn<'a>;

    fn open(path: &Path, create: bool, trace: Trace) -> Res<Self> {
        let env = lmdb::Env::open(path, LMDB_MAP_BYTES, 0)?;
        let mut txn = env.write()?;
        let db = txn.dbi()?;
        if create {
            for k in 0..trace.domain {
                txn.put(db, &k.to_be_bytes(), &0u64.to_be_bytes(), 0)?;
            }
        }
        txn.commit()?;
        Ok(Self { env, db, trace })
    }

    fn client(&self) {}

    fn inc(&self, (): &mut (), k: u64) -> Res<Option<u64>> {
        let trace = &self.trace;
        let mut txn = self.env.write()?;
        let (mut sum, mut value) = (0, 0);
        let start = trace.first(k);
        if trace.intervals && trace.streaming {
            let mut cursor = txn.cursor(self.db)?;
            let mut found = false;
            for offset in 0..trace.width() {
                let entry = if offset == 0 {
                    cursor.seek(&start.to_be_bytes())?
                } else {
                    cursor.next_entry()?
                };
                let (key, val) = entry.ok_or("missing counter")?;
                let i = decode(key)?;
                require(i == start + offset)?;
                let v = decode(val)?;
                sum += v;
                if i == k {
                    value = v;
                    found = true;
                }
            }
            require(found)?;
        } else {
            for i in start..start + trace.width() {
                let v = self.read(&txn, i)?;
                sum += v;
                if i == k {
                    value = v;
                }
            }
        }
        txn.put(self.db, &k.to_be_bytes(), &(value + 1).to_be_bytes(), 0)?;
        txn.commit()?;
        Ok(Some(sum))
    }

    fn get(&self, k: u64) -> Res<u64> {
        self.read(&self.env.read()?, k)
    }

    fn pin(&self) -> Res<lmdb::Txn<'_>> {
        Ok(self.env.read()?)
    }

    fn verify_pin(&self, pin: &lmdb::Txn<'_>) -> Res {
        for k in 0..self.trace.domain {
            require(self.read(pin, k)? == 0)?;
        }
        Ok(())
    }
}

/// RocksDB optimistic transactions; with `SERIAL`, under one lock.
struct Rocks<const SERIAL: bool> {
    db: rocks::OptimisticDb,
    sync: rocks::WriteOptions,
    /// Whether a transaction takes a snapshot when it begins.
    mode: rocks::TxnOptions,
    guard: Mutex<()>,
    trace: Trace,
}

impl<const SERIAL: bool> Store for Rocks<SERIAL> {
    /// Read options reused by every transaction of the client; `None` only
    /// while one is running.
    type Client = Option<rocks::ReadOptions<'static>>;
    type Pin<'a> = rocks::View<'a>;

    fn open(path: &Path, create: bool, trace: Trace) -> Res<Self> {
        let options = rocks::Options::uncompressed().create_if_missing(create);
        let db = rocks::OptimisticDb::open(&options, path)?;
        let sync = rocks::WriteOptions::new(true);
        if create {
            let mut batch = rocks::WriteBatch::new();
            for k in 0..trace.domain {
                batch.put(&k.to_be_bytes(), &0u64.to_be_bytes());
            }
            db.write(&sync, &mut batch)?;
        }
        Ok(Self {
            db,
            sync,
            mode: rocks::TxnOptions::new(trace.intervals),
            guard: Mutex::new(()),
            trace,
        })
    }

    fn client(&self) -> Self::Client {
        Some(rocks::ReadOptions::latest())
    }

    fn inc(&self, client: &mut Self::Client, k: u64) -> Res<Option<u64>> {
        let trace = &self.trace;
        let _lock = if SERIAL {
            Some(self.guard.lock().map_err(|_| "poisoned lock")?)
        } else {
            None
        };
        let mut txn = self.db.begin(&self.sync, &self.mode);
        let snapshot = trace.intervals.then(|| txn.snapshot());
        let options = client.take().ok_or("read options in use")?;
        let options = match &snapshot {
            Some(snapshot) => options.retarget(snapshot),
            None => options,
        };
        let (mut sum, mut value) = (0, 0);
        let mut busy = false;
        let mut failed = Ok(());
        for i in trace.first(k)..trace.first(k) + trace.width() {
            match txn.get_for_update(&options, &i.to_be_bytes()) {
                Ok(found) => match found.as_ref().map(|v| decode(v.bytes())) {
                    Some(Ok(x)) => {
                        sum += x;
                        if i == k {
                            value = x;
                        }
                    }
                    Some(Err(error)) => failed = Err(error),
                    None => failed = Err("missing counter".into()),
                },
                Err(error) if error.is_busy() => busy = true,
                Err(error) => failed = Err(error.into()),
            }
            if busy || failed.is_err() {
                break;
            }
        }
        *client = Some(options.detach());
        drop(snapshot);
        failed?;
        if busy {
            return Ok(None);
        }
        txn.put(&k.to_be_bytes(), &(value + 1).to_be_bytes())?;
        match txn.commit() {
            Ok(()) => Ok(Some(sum)),
            Err(error) if error.is_busy() || (!trace.intervals && error.is_try_again()) => Ok(None),
            Err(error) => Err(error.into()),
        }
    }

    fn get(&self, k: u64) -> Res<u64> {
        let latest = rocks::ReadOptions::latest();
        decode(
            self.db
                .get(&latest, &k.to_be_bytes())?
                .ok_or("missing counter")?
                .bytes(),
        )
    }

    fn pin(&self) -> Res<rocks::View<'_>> {
        Ok(self.db.view(rocks::ReadOptions::latest()))
    }

    fn verify_pin(&self, pin: &rocks::View<'_>) -> Res {
        for k in 0..self.trace.domain {
            let value = self
                .db
                .get(pin.options(), &k.to_be_bytes())?
                .ok_or("missing counter")?;
            require(decode(value.bytes())? == 0)?;
        }
        Ok(())
    }
}

/// What one client measured.
struct Outcome {
    times: Vec<u64>,
    sums: Vec<u64>,
    retries: u64,
    end: Instant,
}

fn client<S: Store>(db: &S, gate: &Barrier, id: u64, hot: bool, trace: Trace) -> Res<Outcome> {
    let mut seed = 17 + id;
    let per_client = cast::to_usize(OPERATIONS / trace.clients);
    let mut times = Vec::with_capacity(per_client);
    let (mut sums, mut retries) = (Vec::new(), 0);
    let mut state = db.client();
    let k = if hot { 0 } else { id * trace.stride };
    gate.wait();
    for _ in 0..per_client {
        let start = Instant::now();
        let mut n = 0;
        let sum = loop {
            if let Some(sum) = db.inc(&mut state, k)? {
                break sum;
            }
            n += 1;
            require(n < RETRY_LIMIT)?;
            seed = seed.wrapping_mul(LCG).wrapping_add(1);
            let cap = BACKOFF_MICROS << (n - 1).min(BACKOFF_DOUBLINGS);
            thread::sleep(Duration::from_micros((seed >> 32) % (cap + 1)));
        };
        if trace.intervals {
            sums.push(sum);
        }
        times.push(cast::to_u64(start.elapsed().as_nanos()));
        retries += n;
    }
    Ok(Outcome {
        times,
        sums,
        retries,
        end: Instant::now(),
    })
}

fn run<S: Store>(path: &Path, hot: bool, trace: Trace) -> Res {
    let db = S::open(path, true, trace)?;
    let gate = Barrier::new(cast::to_usize(trace.clients) + 1);
    let audit = env::var_os("PC_AUDIT").is_some();
    let (start, outcomes) = {
        let pin = match env::var_os("PC_PIN") {
            Some(_) => Some(db.pin()?),
            None => None,
        };
        if let Some(pin) = &pin {
            db.verify_pin(pin)?;
        }
        let measured = thread::scope(|scope| {
            let jobs: Vec<_> = (0..trace.clients)
                .map(|id| {
                    let (db, gate) = (&db, &gate);
                    scope.spawn(move || client(db, gate, id, hot, trace))
                })
                .collect();
            if audit {
                eprintln!("PC_BEGIN");
            }
            let start = Instant::now();
            gate.wait();
            let outcomes: Vec<_> = jobs
                .into_iter()
                .map(thread::ScopedJoinHandle::join)
                .collect();
            if audit {
                eprintln!("PC_END");
            }
            (start, outcomes)
        });
        if let Some(pin) = &pin {
            db.verify_pin(pin)?;
        }
        measured
    };
    let mut clients = Vec::new();
    for outcome in outcomes {
        clients.push(outcome.map_err(|_| "client panicked")??);
    }
    let end = clients.iter().map(|c| c.end).max().ok_or("no clients")?;
    let elapsed = end.duration_since(start).as_nanos();
    drop(db);
    let db = S::open(path, false, trace)?;
    let per_client = OPERATIONS / trace.clients;
    if trace.intervals {
        let mut combined = Vec::new();
        for c in &clients {
            require(c.sums.len() as u64 == per_client)?;
            if trace.common {
                combined.extend_from_slice(&c.sums);
            } else {
                require(c.sums.iter().copied().eq(0..per_client))?;
            }
        }
        combined.sort_unstable();
        require(combined.iter().copied().eq(0..combined.len() as u64))?;
    }
    for k in 0..trace.domain {
        let expected = if hot {
            if k == 0 { OPERATIONS } else { 0 }
        } else if k % trace.stride == 0 && k / trace.stride < trace.clients {
            per_client
        } else {
            0
        };
        require(db.get(k)? == expected)?;
    }
    let count: u64 = clients.iter().map(|c| c.retries).sum();
    let mut all: Vec<u64> = clients
        .iter()
        .flat_map(|c| c.times.iter().copied())
        .collect();
    all.sort_unstable();
    println!("{elapsed},{count},{},{},{}", all[127], all[253], all[255]);
    Ok(())
}

fn main() -> Res {
    let args: Vec<String> = env::args().skip(1).collect();
    let (engine, path, mode, clients) = match args.as_slice() {
        [engine, path, mode] => (engine.as_str(), Path::new(path), mode.as_str(), 4),
        [engine, path, mode, clients] => (
            engine.as_str(),
            Path::new(path),
            mode.as_str(),
            clients.parse()?,
        ),
        _ => return Err("usage: contend_native <engine> <dir> <mode> [clients]".into()),
    };
    require(matches!(clients, 1 | 4 | 8))?;
    let hot = mode == "hot";
    let common = mode == "shared";
    let intervals = common || mode == "partition";
    let range_width = match env::var("PC_RANGE_WIDTH") {
        Ok(text) => text.parse()?,
        Err(_) => clients,
    };
    require(range_width >= clients && range_width <= u64::MAX / clients)?;
    let trace = Trace {
        clients,
        domain: if intervals {
            clients * range_width
        } else {
            clients
        },
        stride: if intervals && !common { range_width } else { 1 },
        range_width,
        intervals,
        common,
        streaming: env::var_os("PC_STREAM").is_some(),
    };
    match engine {
        "lmdb" => run::<Lmdb>(path, hot, trace),
        "rocksdb" => run::<Rocks<false>>(path, hot, trace),
        "mutex" => run::<Rocks<true>>(path, hot, trace),
        _ => Err("invalid counter or retry limit".into()),
    }
}
