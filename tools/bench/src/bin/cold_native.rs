//! RocksDB and LMDB random point reads of fixed-size rows. Pair with
//! `examples/cold.rs`.
//!
//! Usage: `cold_native <lmdb|lmdb-random|rocksdb> <dir> <load|profile|read>`
//!
//! A read returns an owned copy of the value, made once from the engine's
//! bytes inside the timed region, as the C++ program this replaces returned
//! a `std::string`.
use persist_bench::cast;
use persist_bench::native::{lmdb, rocks};
use std::{env, error::Error, fs, io::Write, path::Path, process::ExitCode, time::Instant};

type Res<T = ()> = Result<T, Box<dyn Error>>;

/// Rows in the table.
const ROWS: u64 = 1 << 18;
const VALUE_BYTES: usize = 1024;
const LMDB_MAP_BYTES: usize = 2 << 30;
const ROCKS_BLOCK_CACHE_BYTES: usize = 4 << 20;
const ROCKS_LOAD_BATCH: u64 = 8192;
const DEFAULT_PROBES: u64 = 2048;
const FIRST_SEED: u64 = 17;
/// Multiplier of the 64-bit congruential generator that picks keys.
const LCG: u64 = 6_364_136_223_846_793_005;

fn key(k: u64) -> [u8; 8] {
    k.to_be_bytes()
}

fn value(k: u64) -> Vec<u8> {
    let mut v = Vec::with_capacity(VALUE_BYTES);
    for i in 0..(VALUE_BYTES / 8) as u64 {
        v.extend_from_slice(&(k * 131 + i).to_le_bytes());
    }
    v
}

/// Bytes this process has caused to be read from storage.
fn io_bytes() -> Res<u64> {
    let text = fs::read_to_string("/proc/self/io")?;
    let line = text
        .lines()
        .find_map(|line| line.strip_prefix("read_bytes:"));
    Ok(line.ok_or("no read_bytes")?.trim().parse()?)
}

fn nanos(since: Instant) -> u64 {
    cast::to_u64(since.elapsed().as_nanos())
}

fn number(name: &str, default: u64) -> Res<u64> {
    env::var(name).map_or(Ok(default), |text| Ok(text.parse()?))
}

fn next_key(state: &mut u64) -> u64 {
    *state = state.wrapping_mul(LCG).wrapping_add(1);
    *state >> 46
}

/// Total, median, 99th and 99.9th percentile of `times`, then `bytes`.
fn report(times: &mut [u64], bytes: u64) {
    let n = times.len();
    times.sort_unstable();
    println!(
        "{},{},{},{},{bytes}",
        times.iter().sum::<u64>(),
        times[(n - 1) / 2],
        times[(n * 99 - 1) / 100],
        times[(n * 999 - 1) / 1000]
    );
}

fn batches(mut read_batch: impl FnMut(&[u64]) -> Res<Vec<Vec<u8>>>) -> Res {
    let count = number("PC_PROBES", DEFAULT_PROBES)?;
    let width = number("PC_BATCH_SIZE", 0)?;
    let second = number("PC_SECOND_SEED", FIRST_SEED)?;
    if count == 0 || count > ROWS || width == 0 || count % width != 0 {
        return Err("invalid batch".into());
    }
    let (n, width) = (cast::to_usize(count / width), cast::to_usize(width));
    let reorder = env::var_os("PC_SORT_KEYS").is_some();
    for mut state in [FIRST_SEED, second] {
        let before = io_bytes()?;
        let mut times = Vec::new();
        for _ in 0..n {
            let keys: Vec<u64> = (0..width).map(|_| next_key(&mut state)).collect();
            let start = Instant::now();
            let got = if reorder {
                let mut order: Vec<usize> = (0..width).collect();
                order.sort_by_key(|&a| (keys[a], a));
                let sorted: Vec<u64> = order.iter().map(|&a| keys[a]).collect();
                let rows = read_batch(&sorted)?;
                if rows.len() != width {
                    return Err("batch size".into());
                }
                let mut got = vec![Vec::new(); width];
                for (row, &at) in rows.into_iter().zip(&order) {
                    got[at] = row;
                }
                got
            } else {
                read_batch(&keys)?
            };
            times.push(nanos(start));
            if got.len() != width {
                return Err("batch size".into());
            }
            if got.iter().zip(&keys).any(|(got, &k)| *got != value(k)) {
                return Err("wrong batch value".into());
            }
        }
        let bytes = io_bytes()? - before;
        report(&mut times, bytes);
    }
    Ok(())
}

fn probe(mut get: impl FnMut(u64) -> Res<Vec<u8>>) -> Res {
    if env::var_os("PC_BATCH_SIZE").is_some() {
        return batches(|keys| keys.iter().map(|&k| get(k)).collect());
    }
    let count = number("PC_PROBES", DEFAULT_PROBES)?;
    if count == 0 || count > ROWS {
        return Err("probe count out of range".into());
    }
    let second = number("PC_SECOND_SEED", FIRST_SEED)?;
    let mut trace = Vec::new();
    if let Some(path) = env::var_os("PC_POINT_TRACE") {
        let text = fs::read_to_string(path)?;
        trace = text
            .split_ascii_whitespace()
            .map(str::parse)
            .collect::<Result<Vec<u64>, _>>()?;
        if trace.len() != 2 * cast::to_usize(count) || trace.iter().any(|&k| k >= ROWS) {
            return Err("invalid point trace".into());
        }
    }
    let mut traced = trace.iter();
    for mut state in [FIRST_SEED, second] {
        let mut times = Vec::with_capacity(cast::to_usize(count));
        let before = io_bytes()?;
        for _ in 0..count {
            let drawn = next_key(&mut state);
            let k = traced.next().copied().unwrap_or(drawn);
            let start = Instant::now();
            let got = get(k)?;
            times.push(nanos(start));
            if got != value(k) {
                return Err("wrong value".into());
            }
        }
        let bytes = io_bytes()? - before;
        report(&mut times, bytes);
    }
    if env::var_os("PC_LIVE_ANON").is_some() {
        let status = fs::read_to_string("/proc/self/status")?;
        let line = status
            .lines()
            .find_map(|line| line.strip_prefix("RssAnon:"));
        let kib = line.and_then(|rest| rest.split_ascii_whitespace().next());
        println!("{}", kib.ok_or("missing anonymous RSS")?.parse::<u64>()?);
    }
    Ok(())
}

fn run(engine: &str, path: &Path, mode: &str) -> Res<ExitCode> {
    let load = mode == "load";
    let profile = mode == "profile";
    let before = if profile { io_bytes()? } else { 0 };
    let start = Instant::now();
    let opened = || -> Res {
        if profile {
            println!("{},{}", nanos(start), io_bytes()? - before);
        }
        Ok(())
    };
    match engine {
        "lmdb" | "lmdb-random" => {
            let flags = if engine == "lmdb-random" {
                lmdb::NORDAHEAD
            } else {
                0
            };
            let env = lmdb::Env::open(path, LMDB_MAP_BYTES, flags)?;
            if load {
                let mut txn = env.write()?;
                let db = txn.dbi()?;
                for i in 0..ROWS {
                    txn.put(db, &key(i), &value(i), lmdb::APPEND)?;
                }
                txn.commit()?;
            } else {
                let txn = env.read()?;
                let db = txn.dbi()?;
                opened()?;
                probe(|i| Ok(txn.get(db, &key(i))?.ok_or("missing key")?.to_vec()))?;
            }
        }
        "rocksdb" => {
            let options = rocks::Options::uncompressed()
                .create_if_missing(load)
                .block_cache(ROCKS_BLOCK_CACHE_BYTES);
            let db = rocks::Db::open(&options, path)?;
            if load {
                let sync = rocks::WriteOptions::new(true);
                for first in (0..ROWS).step_by(cast::to_usize(ROCKS_LOAD_BATCH)) {
                    let mut batch = rocks::WriteBatch::new();
                    for k in first..first + ROCKS_LOAD_BATCH {
                        batch.put(&key(k), &value(k));
                    }
                    db.write(&sync, &mut batch)?;
                }
                db.flush()?;
                db.compact_all();
            } else {
                let latest = rocks::ReadOptions::latest();
                opened()?;
                if env::var_os("PC_BATCH_SIZE").is_some() {
                    batches(|keys| {
                        let storage: Vec<[u8; 8]> = keys.iter().map(|&k| key(k)).collect();
                        let slices: Vec<&[u8]> = storage.iter().map(<[u8; 8]>::as_slice).collect();
                        let values = db.multi_get(&latest, &slices)?;
                        let copy = |v: &Option<rocks::Pinned>| {
                            Ok(v.as_ref().ok_or("missing key")?.bytes().to_vec())
                        };
                        values.iter().map(copy).collect()
                    })?;
                } else {
                    probe(|i| {
                        Ok(db
                            .get(&latest, &key(i))?
                            .ok_or("missing key")?
                            .bytes()
                            .to_vec())
                    })?;
                }
            }
        }
        _ => return Ok(ExitCode::FAILURE),
    }
    std::io::stdout().flush()?;
    Ok(ExitCode::SUCCESS)
}

fn main() -> Res<ExitCode> {
    let args: Vec<String> = env::args().skip(1).collect();
    let [engine, path, mode] = args.as_slice() else {
        return Ok(ExitCode::FAILURE);
    };
    run(engine, Path::new(path), mode)
}
