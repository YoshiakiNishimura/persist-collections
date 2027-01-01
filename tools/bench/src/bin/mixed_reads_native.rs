//! RocksDB and LMDB point and range reads with the keys, values and query
//! order of `examples/mixed_reads.rs`.
//!
//! Usage: `mixed_reads_native <lmdb|rocksdb> <dir> <seed> <cache-MiB>`.
//! Seed 0 loads the table; any other seed opens it and runs the queries.
//!
//! A query returns owned rows. Each key and value is copied once from the
//! engine's bytes inside the timed region, as the C++ program this replaces
//! built `std::string` rows: one heap allocation for a value, none for a key.
use persist_bench::cast;
use persist_bench::native::{lmdb, rocks};
use std::{
    collections::HashSet,
    env,
    error::Error,
    fs,
    io::{self, Write},
    path::Path,
    process::ExitCode,
    time::Instant,
};

type Res<T = ()> = Result<T, Box<dyn Error>>;
/// A key is copied out of the engine without a heap allocation, as the C++
/// program's 8-byte `std::string` keys were held inline.
type Key = [u8; 8];
type Rows = Vec<(Key, Vec<u8>)>;

/// Rows of a range query in the default workload.
const WIDTH: u64 = 32;
const LMDB_MAP_BYTES: usize = 1 << 30;
/// The 32-bit congruential generator that picks rows.
const LCG_MUL: u32 = 1_664_525;
const LCG_ADD: u32 = 1_013_904_223;

struct Table {
    rows: u64,
    skew: bool,
}

impl Table {
    fn from_env() -> Self {
        Self {
            rows: if env::var_os("MIXED_LARGE").is_some() {
                262_144
            } else {
                32_768
            },
            skew: env::var_os("RANGE_SKEW").is_some(),
        }
    }

    fn value(&self, i: u64) -> Vec<u8> {
        let len = match self.skew {
            true if i < self.rows / 2 => 512,
            true => 1536,
            false => 1024,
        };
        i.to_le_bytes().repeat(len / 8)
    }
}

fn key(i: u64) -> Key {
    i.to_be_bytes()
}

fn copied(key: &[u8]) -> Res<Key> {
    Ok(key.try_into().map_err(|_| "unexpected key length")?)
}

fn nanos(since: Instant) -> u64 {
    cast::to_u64(since.elapsed().as_nanos())
}

fn advance(seed: &mut u32) -> u64 {
    *seed = seed.wrapping_mul(LCG_MUL).wrapping_add(LCG_ADD);
    u64::from(*seed)
}

fn flag(name: &str) -> bool {
    env::var_os(name).is_some()
}

fn print(samples: &[[u64; 3]]) -> Res {
    let mut out = io::stdout().lock();
    for [n, k, t] in samples {
        writeln!(out, "{n},{k},{t}")?;
    }
    Ok(())
}

fn print_points(setup: u64, samples: &[(u64, u64)]) -> Res {
    let mut out = io::stdout().lock();
    writeln!(out, "open,{setup}")?;
    for (id, t) in samples {
        writeln!(out, "{id},{t}")?;
    }
    Ok(())
}

/// `query(lo, hi, n)` returns the `n` rows with keys in `[lo, hi]`.
fn pairs(
    table: &Table,
    open: Instant,
    mut seed: u32,
    mut query: impl FnMut(&[u8], &[u8], u64) -> Res<Rows>,
) -> Res {
    let setup = nanos(open);
    let rows = table.rows;
    let mut point = |id: u64| -> Res<u64> {
        let k = key(id);
        let t = Instant::now();
        let out = query(&k, &k, 1)?;
        let ns = nanos(t);
        if out != [(k, table.value(id))] {
            return Err("bad point".into());
        }
        Ok(ns)
    };
    if let Some(path) = env::var_os("RANGE_REPEAT") {
        let text = fs::read_to_string(path)?;
        let ids = text
            .split_ascii_whitespace()
            .map(str::parse)
            .collect::<Result<Vec<u64>, _>>();
        let ids = ids.map_err(|_| "invalid trace")?;
        if ids.is_empty() {
            return Err("invalid trace".into());
        }
        let passes = if flag("RANGE_INDEPENDENT") { 1 } else { 3 };
        let mut samples = Vec::with_capacity(passes * ids.len());
        for _ in 0..passes {
            for &id in &ids {
                samples.push((id, point(id)?));
            }
        }
        return print_points(setup, &samples);
    }
    if flag("STARTUP_POINTS") {
        let mut seen = HashSet::new();
        let mut times = Vec::new();
        while times.len() < 1024 {
            let id = (advance(&mut seed) * rows) >> 32;
            if !seen.insert(id) {
                continue;
            }
            times.push((id, point(id)?));
        }
        return print_points(setup, &times);
    }
    let check = |first: u64, n: u64, got: &Rows| -> Res {
        if got.len() as u64 != n {
            return Err("range count".into());
        }
        for (k, row) in (first..).zip(got) {
            if row.0 != key(k) || row.1 != table.value(k) {
                return Err("bad row".into());
            }
        }
        Ok(())
    };
    let mut samples: Vec<[u64; 3]> = Vec::new();
    if flag("COLD_RANGES") {
        let variable = flag("RANGE_VARIABLE");
        let slot = if variable { 128 } else { WIDTH };
        let sizes = [8, 32, 128];
        let mix = env::var("RANGE_MIX").ok();
        let step: u64 = mix.as_deref().map_or(Ok(0), str::parse)?;
        let profile = flag("RANGE_PROFILE");
        if profile {
            eprintln!("BEGIN,{setup}");
        }
        let queries = match (&mix, variable) {
            (Some(_), _) => 301,
            (None, true) => 130,
            (None, false) => 129,
        };
        for j in 0..queries {
            let n = match (&mix, variable) {
                (Some(_), _) if step != 0 && j != 0 && j % step == 0 => {
                    sizes[((j / step - 1) % 3) as usize]
                }
                (Some(_), _) => 1,
                (None, true) => sizes[(j % 3) as usize],
                (None, false) => WIDTH,
            };
            let first = (advance(&mut seed) % (rows / slot)) * slot;
            let (lo, hi) = (key(first), key(first + n - 1));
            let t = Instant::now();
            let got = query(&lo, &hi, n)?;
            samples.push([n, first, nanos(t)]);
            check(first, n, &got)?;
        }
        if profile {
            eprintln!("END");
        }
        return print(&samples);
    }
    if flag("RANGE_SWEEP") {
        let initial = seed;
        let widths = [1, 8, 32, 128, 0];
        for _ in 0..2 {
            seed = initial;
            samples.clear();
            for j in 0..512 {
                let first = (advance(&mut seed) * (rows - 127)) >> 32;
                for i in 0..5 {
                    let code = widths[(i + j) % 5];
                    let n = if code == 0 { 32 } else { code };
                    let (lo, hi) = (key(first), key(first + n - 1));
                    let t = Instant::now();
                    let got = if code != 0 {
                        query(&lo, &hi, n)?
                    } else {
                        let mut got = Rows::with_capacity(32);
                        for id in first..first + n {
                            let k = key(id);
                            let mut point = query(&k, &k, 1)?;
                            if point.len() != 1 {
                                return Err("point count".into());
                            }
                            got.push(point.remove(0));
                        }
                        got
                    };
                    samples.push([code, first, nanos(t)]);
                    check(first, n, &got)?;
                }
            }
        }
        return print(&samples);
    }
    samples.reserve(8192);
    for _ in 0..2 {
        samples.clear();
        for _ in 0..4096 {
            for n in [1, WIDTH] {
                let first = (advance(&mut seed) * (rows + 1 - n)) >> 32;
                let (lo, hi) = (key(first), key(first + n - 1));
                let start = Instant::now();
                let got = query(&lo, &hi, n)?;
                samples.push([n, first, nanos(start)]);
                check(first, n, &got)?;
            }
        }
    }
    print(&samples)
}

fn run(engine: &str, path: &Path, seed: u32, budget: usize) -> Res<ExitCode> {
    let table = Table::from_env();
    let open = Instant::now();
    match engine {
        "lmdb" => {
            let flags = match (seed != 0, flag("STARTUP_NORDAHEAD")) {
                (false, _) => 0,
                (true, false) => lmdb::RDONLY,
                (true, true) => lmdb::RDONLY | lmdb::NORDAHEAD,
            };
            let env = lmdb::Env::open(path, LMDB_MAP_BYTES, flags)?;
            if seed == 0 {
                let mut txn = env.write()?;
                let db = txn.dbi()?;
                for i in 0..table.rows {
                    txn.put(db, &key(i), &table.value(i), lmdb::APPEND)?;
                }
                txn.commit()?;
            } else {
                let txn = env.read()?;
                let db = txn.dbi()?;
                let mut cursor = txn.cursor(db)?;
                pairs(&table, open, seed, |lo, hi, n| {
                    let mut out = Rows::with_capacity(cast::to_usize(n));
                    if n == 1 {
                        let v = txn.get(db, lo)?.ok_or("missing key")?;
                        out.push((copied(lo)?, v.to_vec()));
                    } else {
                        let mut entry = cursor.seek(lo)?;
                        while let Some((k, v)) = entry {
                            if txn.cmp(db, k, hi).is_gt() {
                                break;
                            }
                            out.push((copied(k)?, v.to_vec()));
                            entry = cursor.next_entry()?;
                        }
                    }
                    Ok(out)
                })?;
            }
        }
        "rocksdb" => {
            let options = rocks::Options::uncompressed()
                .block_cache(budget)
                .create_if_missing(seed == 0);
            let db = rocks::Db::open(&options, path)?;
            if seed == 0 {
                let mut batch = rocks::WriteBatch::new();
                for i in 0..table.rows {
                    batch.put(&key(i), &table.value(i));
                }
                db.write(&rocks::WriteOptions::new(true), &mut batch)?;
                db.flush()?;
            } else {
                let view = db.view(rocks::ReadOptions::latest());
                let mut iter = db.new_iterator(view.options());
                pairs(&table, open, seed, |lo, hi, n| {
                    let mut out = Rows::with_capacity(cast::to_usize(n));
                    if n == 1 {
                        let v = db.get(view.options(), lo)?.ok_or("missing key")?;
                        out.push((copied(lo)?, v.bytes().to_vec()));
                    } else {
                        iter.seek(lo);
                        while iter.valid() && iter.key() <= hi {
                            out.push((copied(iter.key())?, iter.value().to_vec()));
                            iter.step();
                        }
                        iter.status()?;
                    }
                    Ok(out)
                })?;
            }
        }
        _ => return Ok(ExitCode::FAILURE),
    }
    Ok(ExitCode::SUCCESS)
}

fn main() -> Res<ExitCode> {
    let args: Vec<String> = env::args().skip(1).collect();
    let [engine, path, seed, budget] = args.as_slice() else {
        return Ok(ExitCode::FAILURE);
    };
    run(
        engine,
        Path::new(path),
        seed.parse()?,
        budget.parse::<usize>()? << 20,
    )
}
