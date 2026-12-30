//! Pair with register_native.cc. One independent writer per temporary DB.
use persist_collections::{BinaryValue, CachePolicy, Postcard, RedoTree};
use redb::{Database, Durability, ReadableDatabase, ReadableTable, TableDefinition};
use rusqlite::{Connection, OptionalExtension, TransactionBehavior};
use std::{io::Read, path::Path, time::Instant};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Tx = [([u8; 8], Vec<u8>); 8];
type Pc = RedoTree<[u8; 8], BinaryValue, Postcard>;
const TABLE: TableDefinition<&[u8], &[u8]> = TableDefinition::new("kv");
type Row = ([u8; 8], Vec<u8>);
fn scans(
    data: &[Tx],
    mut scan: impl FnMut(&[u8; 8], &[u8; 8], usize) -> Result<Vec<Row>>,
) -> Result<()> {
    let mut seed = u32::from_be_bytes(data[0][0].1[..4].try_into()?);
    let mut times = Vec::new();
    for _ in 0..2 {
        times.clear();
        for _ in 0..256 {
            for width in [1, 8, 32, 256] {
                seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                let i = ((u64::from(seed) * (data.len() + 1 - width) as u64) >> 32) as usize;
                let expected = &data[i..i + width];
                let start = Instant::now();
                let rows = scan(&expected[0][0].0, &expected[width - 1][0].0, width)?;
                times.push((width, i, start.elapsed().as_nanos()));
                assert!(rows.iter().eq(expected.iter().map(|tx| &tx[0])));
            }
        }
    }
    for (n, i, t) in times {
        println!("{n},{i},{t}");
    }
    Ok(())
}
trait Store {
    fn drain(&mut self) -> Result<()> {
        Ok(())
    }
    fn ranges(&mut self, data: &[Tx]) -> Result<()>;
    fn put(&mut self, rows: &[Tx]) -> Result<bool>;
    fn get(&mut self, key: &[u8; 8]) -> Result<Option<Vec<u8>>>;
}
impl Store for Pc {
    fn drain(&mut self) -> Result<()> {
        self.checkpoint()?;
        assert_eq!(self.pending_usage()?.0, 0);
        Ok(())
    }
    fn ranges(&mut self, data: &[Tx]) -> Result<()> {
        let cached = std::env::var_os("REGISTER_CACHE").is_some();
        let policy = if cached {
            CachePolicy::All {
                pages: data.len(),
                bytes: data.len() * 2048,
            }
        } else {
            CachePolicy::Disabled
        };
        let mut session = self.read_session(policy)?;
        scans(data, |lo, hi, _| {
            Ok((if cached {
                session.range_cached(lo, hi)?
            } else {
                session.range(lo, hi)?
            })
            .into_iter()
            .map(|(k, v)| (k, v.0))
            .collect())
        })
    }
    fn get(&mut self, key: &[u8; 8]) -> Result<Option<Vec<u8>>> {
        Ok(self.lookup_reused(CachePolicy::Disabled)?(key)?.map(|x| x.0))
    }
    fn put(&mut self, rows: &[Tx]) -> Result<bool> {
        for row in rows {
            if self.get(&row[0].0)?.is_some() || self.get(&row[1].0)?.is_some() {
                return Ok(false);
            }
        }
        self.put_atomic(
            rows.iter()
                .flatten()
                .map(|(k, v)| (*k, BinaryValue(v.clone())))
                .collect(),
        )?;
        Ok(true)
    }
}
type Pipeline = persist_collections::PipelinedRedo<[u8; 8], BinaryValue, Postcard>;
impl Store for Pipeline {
    fn ranges(&mut self, _: &[Tx]) -> Result<()> {
        Err("registration-only pipeline".into())
    }
    fn get(&mut self, key: &[u8; 8]) -> Result<Option<Vec<u8>>> {
        Ok(self.lookup_reused(CachePolicy::Disabled)?(key)?.map(|x| x.0))
    }
    fn put(&mut self, rows: &[Tx]) -> Result<bool> {
        for row in rows {
            if self.get(&row[0].0)?.is_some() || self.get(&row[1].0)?.is_some() {
                return Ok(false);
            }
        }
        self.put_atomic(
            rows.iter()
                .flatten()
                .map(|(k, v)| (*k, BinaryValue(v.clone())))
                .collect(),
        )?;
        Ok(true)
    }
}
impl Store for Connection {
    fn drain(&mut self) -> Result<()> {
        let busy: i64 = self.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |r| r.get(0))?;
        assert_eq!(busy, 0);
        Ok(())
    }
    fn ranges(&mut self, data: &[Tx]) -> Result<()> {
        let tx = self.transaction()?;
        let mut query = tx.prepare("SELECT k,v FROM kv WHERE k BETWEEN ? AND ? ORDER BY k")?;
        scans(data, |lo, hi, n| {
            let mut out = Vec::with_capacity(n);
            let mut rows = query.query([lo.as_slice(), hi.as_slice()])?;
            while let Some(row) = rows.next()? {
                out.push((row.get_ref(0)?.as_blob()?.try_into()?, row.get(1)?));
            }
            Ok(out)
        })
    }
    fn get(&mut self, key: &[u8; 8]) -> Result<Option<Vec<u8>>> {
        Ok(self
            .prepare_cached("SELECT v FROM kv WHERE k=?")?
            .query_row([key.as_slice()], |r| r.get(0))
            .optional()?)
    }
    fn put(&mut self, rows: &[Tx]) -> Result<bool> {
        let tx = self.transaction_with_behavior(TransactionBehavior::Immediate)?;
        {
            let mut query = tx.prepare_cached("SELECT v FROM kv WHERE k=?")?;
            for (k, _) in rows.iter().flat_map(|r| &r[..2]) {
                if query.exists([k.as_slice()])? {
                    return Ok(false);
                }
            }
        }
        {
            let mut ins = tx.prepare_cached("INSERT INTO kv VALUES(?,?)")?;
            for (k, v) in rows.iter().flatten() {
                ins.execute((k.as_slice(), v.as_slice()))?;
            }
        }
        tx.commit()?;
        Ok(true)
    }
}
impl Store for Database {
    fn ranges(&mut self, data: &[Tx]) -> Result<()> {
        let tx = self.begin_read()?;
        let table = tx.open_table(TABLE)?;
        scans(data, |lo, hi, n| {
            let mut out = Vec::with_capacity(n);
            for item in table.range(lo.as_slice()..=hi.as_slice())? {
                let (k, v) = item?;
                out.push((k.value().try_into()?, v.value().to_vec()));
            }
            Ok(out)
        })
    }
    fn get(&mut self, key: &[u8; 8]) -> Result<Option<Vec<u8>>> {
        let tx = self.begin_read()?;
        let table = tx.open_table(TABLE)?;
        Ok(table.get(key.as_slice())?.map(|v| v.value().to_vec()))
    }
    fn put(&mut self, rows: &[Tx]) -> Result<bool> {
        let mut tx = self.begin_write()?;
        tx.set_durability(Durability::Immediate)?;
        {
            let mut table = tx.open_table(TABLE)?;
            for (k, _) in rows.iter().flat_map(|r| &r[..2]) {
                if table.get(k.as_slice())?.is_some() {
                    return Ok(false);
                }
            }
            for (k, v) in rows.iter().flatten() {
                table.insert(k.as_slice(), v.as_slice())?;
            }
        }
        tx.commit()?;
        Ok(true)
    }
}
// Identical FIFO owner for every engine. Input is indexed by dequeue order,
// so scheduling cannot change the sequence of keys written to storage.
fn clients_run(db: &mut impl Store, data: &[Tx], clients: usize, limit: usize) -> Result<()> {
    use std::{
        io::Write,
        sync::{Barrier, mpsc},
        thread,
    };
    const WARM: usize = 32;
    assert!(clients > 0 && limit > 0 && data.len() > WARM);
    let count = data.len() - WARM;
    assert!(count.is_multiple_of(clients));
    for item in &data[..WARM] {
        assert!(db.put(std::slice::from_ref(item))?);
    }
    let gate = Barrier::new(clients + 1);
    let (tx, rx) = mpsc::channel::<usize>();
    let mut ack = Vec::with_capacity(clients);
    let mut groups = Vec::with_capacity(count);
    let clock = Instant::now();
    let samples = thread::scope(|scope| -> Result<_> {
        let mut jobs = Vec::new();
        for id in 0..clients {
            let (reply, done) = mpsc::channel::<()>();
            ack.push(reply);
            let tx = tx.clone();
            let gate = &gate;
            jobs.push(scope.spawn(move || {
                let mut samples = Vec::with_capacity(count / clients);
                gate.wait();
                for _ in 0..count / clients {
                    let start = clock.elapsed().as_nanos();
                    tx.send(id).unwrap();
                    done.recv().unwrap();
                    samples.push((start, clock.elapsed().as_nanos()));
                }
                samples
            }));
        }
        drop(tx);
        let mut pending = Vec::with_capacity(clients);
        let mut pos = WARM;
        gate.wait();
        // Drop reply handles before scoped joins on all failure paths.
        let reply = ack;
        while pos < data.len() {
            pending.clear();
            pending.push(rx.recv()?);
            while pending.len() < limit {
                let Ok(id) = rx.try_recv() else { break };
                pending.push(id);
            }
            let end = pos + pending.len();
            assert!(db.put(&data[pos..end])?);
            groups.push(pending.len());
            for &id in &pending {
                reply[id].send(())?;
            }
            pos = end;
        }
        Ok(jobs
            .into_iter()
            .map(|job| job.join().unwrap())
            .collect::<Vec<_>>())
    })?;
    for n in groups {
        print!("{n} ");
    }
    println!();
    for times in samples {
        for (start, end) in times {
            println!("{start} {end}");
        }
    }
    println!("ready");
    std::io::stdout().flush()?;
    loop {
        thread::park();
    }
}
fn run(mut db: impl Store, data: &[Tx], verify: bool, start: Instant) -> Result<()> {
    if verify {
        if std::env::var_os("REGISTER_RANGE").is_some() {
            db.ranges(data)?;
        }
        if std::env::var_os("REGISTER_EXIT").is_some() {
            for i in [0, data.len() - 1]
                .into_iter()
                .chain((0..32).map(|j| (j * 173 + 19) % data.len()))
            {
                let (key, value) = &data[i][0];
                assert_eq!(db.get(key)?.as_ref(), Some(value));
            }
            println!("{}", start.elapsed().as_nanos());
        }
        for tx in data {
            for (k, v) in tx {
                assert_eq!(db.get(k)?.as_ref(), Some(v));
            }
        }
    } else {
        let mut times = Vec::with_capacity(data.len());
        let width = std::env::var("REGISTER_WIDTH")
            .unwrap_or_else(|_| "1".into())
            .parse::<usize>()?;
        assert!(width > 0 && data.len().is_multiple_of(width));
        if let Ok(c) = std::env::var("REGISTER_CLIENTS") {
            return clients_run(&mut db, data, c.parse()?, width);
        }
        if std::env::var_os("REGISTER_FIFO").is_some() {
            use std::io::Write;
            // Trace has distinct IDs and posting keys. No point reads between commits.
            let mut ends = Vec::with_capacity(data.len() / width);
            let clock = Instant::now();
            for group in data.chunks_exact(width) {
                assert!(db.put(group)?);
                ends.push(clock.elapsed().as_nanos());
            }
            for end in ends {
                println!("{end}");
            }
            println!("ready");
            std::io::stdout().flush()?;
            loop {
                std::thread::park();
            }
        }
        // Generated IDs and posting keys are distinct within every group.
        for (g, group) in data.chunks_exact(width).enumerate() {
            let start = Instant::now();
            assert!(db.put(group)?);
            let elapsed = start.elapsed().as_nanos();
            let mut reads = 0;
            for i in g * width..(g + 1) * width {
                let old = &data[(i * 7919 + 17) % (i + 1)][0];
                let start = Instant::now();
                let got = db.get(&old.0)?;
                reads += start.elapsed().as_nanos();
                assert_eq!(got.as_ref(), Some(&old.1));
            }
            times.push((elapsed, reads));
        }
        if let Ok(mode) = std::env::var("REGISTER_EXIT") {
            if mode == "kill" {
                use std::io::Write;
                println!("ready");
                std::io::stdout().flush()?;
                loop {
                    std::thread::park();
                }
            }
            assert_eq!(mode, "close");
            return Ok(());
        }
        let mut bad = data[0].clone();
        bad[0].0 = [255; 8];
        assert!(
            !db.put(std::slice::from_ref(&bad))?
                && db.get(&bad[0].0)?.is_none()
                && !db.put(&data[..1])?
        );
        if std::env::var_os("REGISTER_DRAIN").is_some() {
            let start = Instant::now();
            db.drain()?;
            println!("{}", start.elapsed().as_nanos());
        }
        for (w, q) in times {
            println!("{w},{q}");
        }
    }
    Ok(())
}
fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().collect();
    let dir = Path::new(&args[2]);
    let n: usize = args[3].parse()?;
    assert!(n > 0);
    let verify = match args[4].as_str() {
        "verify" => true,
        "load" => false,
        _ => panic!(),
    };
    let mut data = Vec::<Tx>::with_capacity(n);
    let mut input = std::io::stdin().lock();
    for _ in 0..n {
        let mut tx: Tx = Default::default();
        for (i, (k, v)) in tx.iter_mut().enumerate() {
            v.resize(if i == 0 { 1024 } else { 8 }, 0);
            input.read_exact(k)?;
            input.read_exact(v)?;
        }
        data.push(tx);
    }
    assert_eq!(input.read(&mut [0])?, 0);
    let file = dir.join("db");
    let start = Instant::now();
    match args[1].as_str() {
        "pc" if verify && std::env::var_os("REGISTER_OVERLAP").is_some() => {
            use persist_collections::{RedoLimits, RedoRecovery, RedoSync};
            run(
                Pc::open_with_recovery(
                    dir,
                    1,
                    RedoLimits {
                        keys: usize::MAX,
                        bytes: u64::MAX,
                    },
                    RedoSync::Data,
                    RedoRecovery::Overlap,
                )?,
                &data,
                verify,
                start,
            )
        }
        "pc" => run(Pc::open(dir, 1)?, &data, verify, start),
        "append" | "fixed" | "primed" | "primed_sync" => {
            use persist_collections::{RedoLayout, RedoLimits, RedoSync};
            let mode = args[1].as_str();
            let mut db = Pipeline::open_with_layout(
                dir,
                1,
                RedoLimits {
                    keys: n * 8 + 1,
                    bytes: (n * 2048) as u64,
                },
                if mode == "primed_sync" {
                    RedoSync::FileOnWrite
                } else {
                    RedoSync::Data
                },
                if mode == "append" {
                    RedoLayout::Append
                } else {
                    RedoLayout::Fixed
                },
            )?;
            if !verify && mode.starts_with("primed") {
                db.prime_empty_fixed(&mut vec![0; 65536])?;
            }
            if !verify {
                eprintln!("{}", start.elapsed().as_nanos());
            }
            run(db, &data, verify, start)
        }
        "sqlite" => {
            let db = Connection::open(file)?;
            if !verify {
                db.execute_batch("PRAGMA journal_mode=WAL;PRAGMA synchronous=FULL;CREATE TABLE kv(k BLOB PRIMARY KEY,v BLOB NOT NULL) WITHOUT ROWID;")?;
                assert_eq!(
                    db.query_row("PRAGMA journal_mode", [], |r| r.get::<_, String>(0))?,
                    "wal"
                );
                assert_eq!(
                    db.query_row("PRAGMA synchronous", [], |r| r.get::<_, i64>(0))?,
                    2
                );
            }
            run(db, &data, verify, start)
        }
        "redb" => {
            let db = if verify {
                Database::open(file)?
            } else {
                let db = Database::create(file)?;
                let tx = db.begin_write()?;
                tx.open_table(TABLE)?;
                tx.commit()?;
                db
            };
            run(db, &data, verify, start)
        }
        _ => panic!(),
    }
}
