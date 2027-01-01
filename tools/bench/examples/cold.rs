//! Linux fixed-size random point reads. Pair with src/bin/cold_native.rs and the `cold` driver (`lab run cold`).
use persist_bench::cast;
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
use redb::{Database, ReadableDatabase, TableDefinition};
use rusqlite::Connection;
use std::{path::Path, time::Instant};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const TABLE: TableDefinition<u64, &[u8]> = TableDefinition::new("items");
const N: u64 = 1 << 18;
#[cfg(target_env = "gnu")]
fn trim() {
    unsafe extern "C" {
        fn malloc_trim(pad: usize) -> i32;
    }
    // SAFETY: glibc accepts any padding; this isolated benchmark uses its system allocator.
    unsafe {
        malloc_trim(0);
    }
}
fn ordered(keys: &[u64], enabled: bool) -> Option<(Vec<u64>, Vec<usize>)> {
    if !enabled {
        return None;
    }
    let mut order: Vec<_> = (0..keys.len()).collect();
    order.sort_unstable_by_key(|&i| (keys[i], i));
    Some((order.iter().map(|&i| keys[i]).collect(), order))
}
fn restore<T: Default>(values: Vec<T>, schedule: Option<(Vec<u64>, Vec<usize>)>) -> Vec<T> {
    let Some((_, order)) = schedule else {
        return values;
    };
    assert_eq!(values.len(), order.len());
    let mut out: Vec<T> = std::iter::repeat_with(T::default)
        .take(values.len())
        .collect();
    for (i, v) in order.into_iter().zip(values) {
        out[i] = v;
    }
    out
}
fn value(k: u64) -> Vec<u8> {
    let mut bytes = vec![0; 1024];
    for (i, part) in bytes.as_chunks_mut::<8>().0.iter_mut().enumerate() {
        part.copy_from_slice(&(k * 131 + i as u64).to_le_bytes());
    }
    bytes
}
fn io_bytes() -> u64 {
    std::fs::read_to_string("/proc/self/io")
        .unwrap()
        .lines()
        .find_map(|s| s.strip_prefix("read_bytes: "))
        .unwrap()
        .parse()
        .unwrap()
}
fn probe(open: Option<(u64, Instant)>, mut get: impl FnMut(u64) -> Result<Vec<u8>>) -> Result<()> {
    if let Some((before, start)) = open {
        let ns = start.elapsed().as_nanos();
        println!("{ns},{}", io_bytes() - before);
    }
    let changed = std::env::args().nth(3).as_deref() == Some("updated");
    let count = match std::env::var("PC_PROBES") {
        Ok(v) => v.parse::<usize>()?,
        Err(_) => 2048,
    };
    assert!((1..=cast::to_usize(N)).contains(&count));
    let second_seed = match std::env::var("PC_SECOND_SEED") {
        Ok(v) => v.parse::<u64>()?,
        Err(_) => 17,
    };
    if let Ok(width) = std::env::var("PC_BATCH_SIZE") {
        let width = width.parse::<usize>()?;
        assert!(!changed && width > 0 && count.is_multiple_of(width));
        let n = count / width;
        let sort_keys = std::env::var_os("PC_SORT_KEYS").is_some();
        for mut state in [17u64, second_seed] {
            let before = io_bytes();
            let mut times = Vec::new();
            for _ in 0..n {
                let keys: Vec<_> = (0..width)
                    .map(|_| {
                        state = state
                            .wrapping_mul(6_364_136_223_846_793_005)
                            .wrapping_add(1);
                        state >> 46
                    })
                    .collect();
                let start = Instant::now();
                let schedule = ordered(&keys, sort_keys);
                let got = schedule
                    .as_ref()
                    .map_or(&keys, |p| &p.0)
                    .iter()
                    .copied()
                    .map(&mut get)
                    .collect::<Result<Vec<_>>>()?;
                let got = restore(got, schedule);
                times.push(start.elapsed().as_nanos());
                for (k, v) in keys.into_iter().zip(got) {
                    assert_eq!(v, value(k));
                }
            }
            let bytes = io_bytes() - before;
            times.sort_unstable();
            println!(
                "{},{},{},{},{bytes}",
                times.iter().sum::<u128>(),
                times[n.div_ceil(2) - 1],
                times[(99 * n).div_ceil(100) - 1],
                times[(999 * n).div_ceil(1000) - 1]
            );
        }
        return Ok(());
    }
    let trace = if let Some(path) = std::env::var_os("PC_POINT_TRACE") {
        let input = std::fs::read_to_string(path)?;
        let keys = input
            .split_whitespace()
            .map(str::parse::<u64>)
            .collect::<std::result::Result<Vec<_>, _>>()?;
        assert_eq!(keys.len(), 2 * count);
        assert!(keys.iter().all(|k| *k < N));
        Some(keys)
    } else {
        None
    };
    let mut keys = trace.iter().flatten();
    for mut state in [17u64, second_seed] {
        let mut times = Vec::with_capacity(count);
        let before = io_bytes();
        for _ in 0..count {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1);
            let k = keys.next().copied().unwrap_or(state >> 46);
            let t = Instant::now();
            let got = get(k)?;
            times.push(t.elapsed().as_nanos());
            let mut expected = value(k);
            if changed && k % 64 == 0 {
                expected[0] ^= 1;
            }
            assert_eq!(got, expected);
        }
        let bytes = io_bytes() - before;
        times.sort_unstable();
        println!(
            "{},{},{},{},{bytes}",
            times.iter().sum::<u128>(),
            times[count.div_ceil(2) - 1],
            times[(count * 99).div_ceil(100) - 1],
            times[(count * 999).div_ceil(1000) - 1]
        );
    }
    if std::env::var_os("PC_LIVE_ANON").is_some() {
        let status = std::fs::read_to_string("/proc/self/status")?;
        let anon = status
            .lines()
            .find_map(|line| line.strip_prefix("RssAnon:"))
            .and_then(|line| line.split_whitespace().next())
            .ok_or("missing anonymous RSS")?;
        println!("{anon}");
    }
    Ok(())
}
fn faults() -> (u64, u64) {
    let stat = std::fs::read_to_string("/proc/self/stat").unwrap();
    let fields: Vec<_> = stat
        .rsplit_once(')')
        .unwrap()
        .1
        .split_whitespace()
        .collect();
    (fields[7].parse().unwrap(), fields[9].parse().unwrap())
}
// The harness exclusively owns a quiescent sorted load. Measure cache
// residency without touching file bytes before the lookup probes.
fn residency(dir: &Path, len: u64, split: usize) -> Result<()> {
    let mut files = std::fs::read_dir(dir)?.collect::<std::io::Result<Vec<_>>>()?;
    files.retain(|f| f.file_name().as_encoded_bytes().starts_with(b"pages."));
    assert_eq!(files.len(), 1);
    let file = std::fs::File::open(files[0].path())?;
    // SAFETY: the benchmark owns the immutable file until this map drops.
    let map = unsafe { memmap2::Mmap::map(&file)? };
    assert_eq!(map.len() as u64, len);
    // SAFETY: sysconf only reads its argument, a valid constant.
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
    let page = usize::try_from(page)?;
    let mut bits = vec![0u8; map.len().div_ceil(page)];
    // SAFETY: mincore receives a live page-aligned mapping and one output
    // byte per page including the tail. It does not write to the mapping.
    if unsafe {
        libc::mincore(
            map.as_ptr().cast_mut().cast(),
            map.len(),
            bits.as_mut_ptr().cast(),
        )
    } != 0
    {
        return Err(std::io::Error::last_os_error().into());
    }
    let missing = |slice: &[u8]| slice.iter().filter(|b| **b & 1 == 0).count();
    let n = split / page;
    println!(
        "{},{},{},{}",
        bits.len(),
        missing(&bits),
        missing(&bits[..n]),
        missing(&bits[bits.len() - n..])
    );
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().collect();
    let dir = Path::new(&args[2]);
    if args[3] == "estimate" {
        let count: u64 = args[4].parse()?;
        let unit: std::num::NonZeroU32 = args[5].parse()?;
        let allowance: u64 = args[6].parse()?;
        if !(1..=N).contains(&count) {
            return Err("invalid sample count".into());
        }
        let start = Instant::now();
        let sample = (0..count).map(|i| {
            let k = i * N / count;
            (k, value(k))
        });
        let policy =
            persist_collections::LeafPlacement::estimate_predicted::<u64, Vec<u8>, Postcard>(
                sample,
                N,
                (unit.get() as usize).try_into()?,
                unit,
                0,
                allowance,
            )?;
        let ns = start.elapsed().as_nanos();
        let persist_collections::LeafPlacement::Adaptive {
            dense_bytes,
            boundary_bytes,
            ..
        } = policy
        else {
            unreachable!()
        };
        println!("{dense_bytes},{boundary_bytes},{ns}");
        return Ok(());
    }
    let load = args[3] == "load";
    let open = (args[3] == "profile").then(|| (io_bytes(), Instant::now()));
    match args[1].as_str() {
        "pc" if !load && std::env::var_os("PC_BINARY").is_some() => {
            let tree =
                DurableBPlusTree::<u64, persist_collections::BinaryValue, Postcard>::open(dir, 1)?;
            let mut view = tree.read_session(if std::env::var_os("PC_NO_BRANCH").is_some() {
                CachePolicy::Disabled
            } else {
                CachePolicy::Branches {
                    pages: 4096,
                    bytes: 4 << 20,
                }
            })?;
            let mut initial_cut = 0;
            if let Ok(width) = std::env::var("PC_WARM_SCRATCH") {
                let started = Instant::now();
                let mut scratch = vec![0; width.parse()?];
                let mut rotate = std::env::var("PC_ROTATE").ok();
                if let Ok(path) = std::env::var("PC_HISTORY") {
                    let mut previous = tree.read_session(CachePolicy::Disabled)?;
                    previous.advise_access(persist_collections::AccessPattern::Random)?;
                    let unit = std::env::var("PC_PAGE_PREFIX")?.parse()?;
                    let mut heat = previous.leaf_heat(10.try_into()?)?;
                    for key in std::fs::read_to_string(path)?.split_whitespace() {
                        let k: u64 = key.parse()?;
                        assert_eq!(
                            previous.observe_binary(&k, unit, &mut heat)?.unwrap().0,
                            value(k)
                        );
                    }
                    drop(previous);
                    let predicted = view.observed_pivot(
                        &heat,
                        128.try_into()?,
                        (scratch.len() as u64).try_into()?,
                    )?;
                    if rotate.as_deref() == Some("auto") {
                        rotate = Some(predicted.to_string());
                    }
                    println!(
                        "{},{},{}",
                        heat.samples(),
                        predicted,
                        started.elapsed().as_nanos()
                    );
                }
                let bytes = if let Some(pivot) = &rotate {
                    initial_cut = pivot.parse()?;
                    view.warm_rotated(initial_cut, &mut scratch)?
                } else if let Ok(costs) = std::env::var("PC_WARM_COSTS") {
                    let field = |i: usize| -> Result<u64> {
                        Ok(costs
                            .split(',')
                            .nth(i)
                            .ok_or("missing calibration")?
                            .parse()?)
                    };
                    view.warm_if_beneficial(
                        persist_collections::WarmPolicy {
                            available_bytes: field(0)?,
                            cold_touches: field(1)?,
                            cold_ns: field(2)?,
                            hot_ns: field(3)?,
                            setup_ns: field(4)?,
                        },
                        &mut scratch,
                    )?
                } else {
                    let limit = std::env::var("PC_WARM_LIMIT")
                        .ok()
                        .map(|s| s.parse())
                        .transpose()?
                        .unwrap_or(u64::MAX);
                    let start = if std::env::var_os("PC_WARM_TAIL").is_some() {
                        view.page_file_len().saturating_sub(limit)
                    } else {
                        0
                    };
                    view.warm_range(start, limit, &mut scratch)?
                };
                drop(scratch);
                println!("{bytes},{}", started.elapsed().as_nanos());
                if rotate.is_some() {
                    residency(dir, bytes, std::env::var("PC_BAND")?.parse()?)?;
                }
            }
            let pattern = if std::env::var_os("PC_NORMAL").is_some()
                || std::env::var("PC_MAPPING").as_deref() == Ok("normal")
            {
                persist_collections::AccessPattern::Normal
            } else {
                persist_collections::AccessPattern::Random
            };
            view.advise_access(if std::env::var_os("PC_FILE_NORMAL").is_some() {
                persist_collections::AccessPattern::Normal
            } else {
                pattern
            })?;
            let unit: std::num::NonZeroU64 = std::env::var("PC_PAGE_PREFIX")?.parse()?;
            if std::env::var_os("PC_MAPPING").is_some() {
                let pattern = if std::env::var_os("PC_MAP_NORMAL").is_some() {
                    persist_collections::AccessPattern::Normal
                } else {
                    pattern
                };
                // SAFETY: the driver owns a private, quiescent database for the entire probe.
                unsafe { view.map_committed(pattern)? };
            }
            if let Ok(mode) = std::env::var("PC_BATCH_PLAN") {
                use persist_collections::{BinaryBatch, adaptive::AdaptivePrefetch};
                let count: usize = std::env::var("PC_PROBES")?.parse()?;
                let width: usize = std::env::var("PC_BATCH_SIZE")?.parse()?;
                assert!(width > 0 && count >= width && count.is_multiple_of(width));
                let keys = std::env::var("PC_HINT_WINDOW")?.parse::<std::num::NonZeroUsize>()?;
                let scheduled = std::env::var_os("PC_BATCH_TRACE").is_some();
                let trace = if scheduled {
                    let input = std::fs::read_to_string(std::env::var("PC_POINT_TRACE")?)?;
                    let rows = input
                        .split_whitespace()
                        .map(str::parse::<u64>)
                        .collect::<std::result::Result<Vec<_>, _>>()?;
                    assert_eq!(rows.len(), 2 * count);
                    rows
                } else {
                    Vec::new()
                };
                let mut stream = trace.into_iter();
                let mut issued = 0;
                let mut advised = 0;
                let mut pages = 0;
                let mut accepted = 0;
                let bytes = unit.get().checked_mul(keys.get() as u64).unwrap()
                    * if scheduled { 2 } else { 1 };
                let mut controller =
                    AdaptivePrefetch::new(true, std::env::var("PC_HINT_PERIOD")?.parse()?, 0)
                        .unwrap();
                let (before, start) = open.unwrap();
                println!("{},{}", start.elapsed().as_nanos(), io_bytes() - before);
                for mut state in [17u64, std::env::var("PC_SECOND_SEED")?.parse()?] {
                    let before = io_bytes();
                    let mut times = Vec::new();
                    let n = count / width;
                    let sort_keys = std::env::var_os("PC_SORT_KEYS").is_some();
                    for batch in 0..n {
                        let request: Vec<_> = (0..width)
                            .map(|_| {
                                if scheduled {
                                    return stream.next().unwrap();
                                }
                                state = state
                                    .wrapping_mul(6_364_136_223_846_793_005)
                                    .wrapping_add(1);
                                state >> 46
                            })
                            .collect();
                        let start = Instant::now();
                        let original = request;
                        let schedule = ordered(&original, sort_keys);
                        let request = schedule.as_ref().map_or(&original, |p| &p.0);
                        let plan = match mode.as_str() {
                            "direct" => BinaryBatch::Direct,
                            "planned" | "pipeline" => {
                                let mut hint = |input: &[u64]| {
                                    let plan = view.plan_key_prefixes(
                                        input,
                                        unit,
                                        unit,
                                        bytes * (width / keys) as u64,
                                    );
                                    pages += plan.pages();
                                    if plan.pages() >= 2 {
                                        issued += plan.requests();
                                        advised += 1;
                                    }
                                    accepted += plan.issue_if(2);
                                };
                                if mode == "planned" || batch == 0 {
                                    hint(request);
                                }
                                // Offline trace only. Do not cross a measured pass.
                                if mode == "pipeline" && batch + 1 < n {
                                    hint(&stream.as_slice()[..width]);
                                }
                                BinaryBatch::Direct
                            }
                            "merged" => BinaryBatch::Ahead { keys, bytes },
                            "ahead" => BinaryBatch::Ahead { keys, bytes },
                            "adaptive" => BinaryBatch::Adaptive {
                                keys,
                                bytes,
                                controller: &mut controller,
                            },
                            _ => panic!("unknown batch plan"),
                        };
                        let got = if scheduled && matches!(mode.as_str(), "merged" | "adaptive") {
                            advised += usize::from(match &plan {
                                BinaryBatch::Adaptive { controller, .. } => {
                                    controller.should_hint()
                                }
                                _ => true,
                            });
                            view.get_binary_batch_with_prefix(request, unit, plan, unit)?
                        } else {
                            if scheduled && mode == "ahead" {
                                advised += 1;
                            }
                            view.get_binary_batch(request, unit, plan)?
                        };
                        let got = restore(got, schedule);
                        times.push(start.elapsed().as_nanos());
                        let request = original;
                        assert_eq!(got.len(), request.len());
                        for (row, k) in got.into_iter().zip(request) {
                            assert_eq!(row.unwrap().0, value(k));
                        }
                    }
                    let bytes = io_bytes() - before;
                    times.sort_unstable();
                    println!(
                        "{},{},{},{},{bytes}",
                        times.iter().sum::<u128>(),
                        times[n.div_ceil(2) - 1],
                        times[(99 * n).div_ceil(100) - 1],
                        times[(999 * n).div_ceil(1000) - 1]
                    );
                }
                if scheduled {
                    let status = std::fs::read_to_string("/proc/self/status")?;
                    let anon = status
                        .lines()
                        .find_map(|line| line.strip_prefix("RssAnon:"))
                        .unwrap()
                        .split_whitespace()
                        .next()
                        .unwrap();
                    println!("{anon}");
                    println!("{advised},{pages},{issued},{accepted}");
                }
                return Ok(());
            }
            if let Ok(window) = std::env::var("PC_WINDOW") {
                let window: usize = window.parse()?;
                let (before, start) = open.unwrap();
                println!("{},{}", start.elapsed().as_nanos(), io_bytes() - before);
                let arm = std::env::var("PC_ADAPT_HINT").unwrap_or_default();
                let mut controller = arm.strip_prefix("paired").map(|p| {
                    persist_collections::adaptive::AdaptivePrefetch::new(
                        true,
                        p.parse().unwrap(),
                        0,
                    )
                    .unwrap()
                });
                for phase in 0..2 {
                    let initial = faults();
                    let mut count = 0;
                    let mut state = 17u64;
                    let mut times = Vec::new();
                    let before = io_bytes();
                    for _ in 0..32 {
                        let keys: [u64; 64] = std::array::from_fn(|_| {
                            state = state
                                .wrapping_mul(6_364_136_223_846_793_005)
                                .wrapping_add(1);
                            state >> 46
                        });
                        let t = Instant::now();
                        let window = match arm.as_str() {
                            "" => window,
                            "never" => 0,
                            "always" => keys.len(),
                            "phase" => {
                                if phase == 0 {
                                    keys.len()
                                } else {
                                    0
                                }
                            }
                            _ => {
                                if controller.as_ref().unwrap().should_hint() {
                                    keys.len()
                                } else {
                                    0
                                }
                            }
                        };
                        count += usize::from(window != 0);
                        let mut results = Vec::with_capacity(keys.len());
                        for chunk in keys.chunks(if window == 0 { keys.len() } else { window }) {
                            if window != 0 {
                                view.prefetch_keys(chunk, unit);
                            }
                            for k in chunk {
                                results.push(view.get_binary(k, unit)?.unwrap().0);
                            }
                        }
                        if let Some(c) = &mut controller {
                            c.observe(keys.len().try_into().unwrap(), t.elapsed());
                        }
                        times.push(t.elapsed().as_nanos());
                        for (k, v) in keys.into_iter().zip(results) {
                            assert_eq!(v, value(k));
                        }
                    }
                    let bytes = io_bytes() - before;
                    let after = faults();
                    let extra = if arm.is_empty() {
                        String::new()
                    } else {
                        format!(",{count},{},{}", after.0 - initial.0, after.1 - initial.1)
                    };
                    times.sort_unstable();
                    println!(
                        "{},{},{},{},{bytes}{extra}",
                        times.iter().sum::<u128>(),
                        times[15],
                        times[31],
                        times[31]
                    );
                }
                return Ok(());
            }
            if let Ok(mode) = std::env::var("PC_VALUE_CACHE") {
                use persist_collections::result_cache::{Group, Plan, Replacement};
                let mut entries = std::env::var("PC_VALUE_ENTRIES")?.parse()?;
                use persist_collections::{
                    AccessPattern,
                    result_cache::{PageHandoff, PayloadBudget},
                };
                let handoff = std::env::var_os("PC_HANDOFF").is_some();
                let normal = std::env::var_os("PC_BYPASS_NORMAL").is_some();
                let mut policy = PageHandoff {
                    release: None,
                    bypass_access: if normal {
                        AccessPattern::Normal
                    } else {
                        AccessPattern::Random
                    },
                    cached_access: AccessPattern::Random,
                };
                if std::env::var_os("PC_TRIM").is_some() {
                    #[cfg(target_env = "gnu")]
                    {
                        policy.release = Some(trim);
                    }
                    #[cfg(not(target_env = "gnu"))]
                    return Err("requires glibc".into());
                }
                if let Ok(reserve) = std::env::var("PC_RESERVE") {
                    entries = PayloadBudget {
                        available: std::env::var("PC_LIMIT")?.parse()?,
                        reserve: reserve.parse()?,
                        bytes_per_entry: value(0).len().try_into()?,
                    }
                    .entries();
                }
                let plan = match mode.as_str() {
                    "fifo" => Plan::Local(Replacement::Fifo),
                    "lru" => Plan::Local(Replacement::Lru),
                    "bypass" => Plan::Bypass,
                    _ => return Err("invalid result cache policy".into()),
                };
                let group = Group::new(view, 0);
                let mut reader = group.reader(plan, entries);
                let mut sampled = 0usize;
                let mut prior = reader.sample();
                let mut decisions = String::new();
                let phase = std::env::var_os("PC_PHASE").is_some();
                if let Ok(window) = std::env::var("PC_LOCALITY_WINDOW") {
                    let width = window.parse::<usize>()?;
                    let slots = std::env::var("PC_PAGE_SLOTS")?.parse()?;
                    let mut sample = Default::default();
                    assert!(width > 0 && width <= std::env::var("PC_PROBES")?.parse::<usize>()?);
                    let period = std::env::var("PC_REPEAT")
                        .map_or(Ok(usize::MAX), |s| s.parse::<usize>())?;
                    assert!(period >= 2 * width);
                    let mut position = 0usize;
                    probe(open, |k| {
                        let observe = position % period < 2 * width;
                        position += 1;
                        if observe {
                            let v = reader.sample_binary(&k, unit, &mut sample)?;
                            sampled += 1;
                            if sampled.is_multiple_of(width) {
                                let prev = reader.sample();
                                prior.hits += prev.hits;
                                prior.misses += prev.misses;
                                prior.bypasses += prev.bypasses;
                                prior.evictions += prev.evictions;
                                let chosen = if handoff {
                                    let (plan, hint) = reader.adapt_pages(
                                        std::mem::take(&mut sample),
                                        slots,
                                        Replacement::Fifo,
                                        &policy,
                                    );
                                    hint?;
                                    plan
                                } else {
                                    reader.adapt_locality(
                                        std::mem::take(&mut sample),
                                        slots,
                                        Replacement::Fifo,
                                    )
                                };
                                if phase {
                                    decisions.push(if chosen == Plan::Bypass { 'B' } else { 'F' });
                                }
                            }
                            Ok(v.unwrap().0)
                        } else {
                            Ok(reader.get_binary(&k, unit)?.unwrap().0)
                        }
                    })?;
                } else {
                    probe(open, |k| Ok(reader.get_binary(&k, unit)?.unwrap().0))?;
                }
                let mut stats = reader.sample();
                stats.hits += prior.hits;
                stats.misses += prior.misses;
                stats.evictions += prior.evictions;
                stats.bypasses += prior.bypasses;
                println!(
                    "{},{},{},{}",
                    stats.hits, stats.misses, stats.bypasses, stats.evictions
                );
                if phase {
                    println!("{decisions}");
                    if handoff {
                        let status = std::fs::read_to_string("/proc/self/status")?;
                        println!(
                            "{}",
                            status
                                .lines()
                                .find_map(|s| s.strip_prefix("RssAnon:"))
                                .unwrap()
                                .split_whitespace()
                                .next()
                                .unwrap()
                        );
                    }
                }
                return Ok(());
            }
            if let Ok(limit) = std::env::var("PC_CORRECTION") {
                let limit: u64 = limit.parse()?;
                let mut heat = view.leaf_heat(10.try_into()?)?;
                let mut requests = 0;
                let mut spent = 0;
                let mut fetched = 0;
                let mut worst = 0;
                let reserve = std::env::var_os("PC_RECLAIM_PROBE").is_some();
                let before_faults = faults();
                probe(open, |k| {
                    let start = Instant::now();
                    requests += 1;
                    let v = if limit > 0 && requests <= 128 {
                        view.observe_binary(&k, unit, &mut heat)?
                    } else {
                        view.get_binary(&k, unit)?
                    };
                    if limit > 0 && requests == 128 {
                        let t = Instant::now();
                        if let Some(range) =
                            view.warm_correction(&heat, 128.try_into()?, initial_cut, limit, limit)?
                        {
                            let mut buf = vec![0; std::env::var("PC_WARM_SCRATCH")?.parse()?];
                            if reserve {
                                // Only in the private, fully synced, immutable benchmark.
                                // Middle pages are outside both hot regions for this trace.
                                let files =
                                    std::fs::read_dir(dir)?.collect::<std::io::Result<Vec<_>>>()?;
                                let path = files
                                    .iter()
                                    .find(|f| {
                                        f.file_name().as_encoded_bytes().starts_with(b"pages.")
                                    })
                                    .ok_or("missing page file")?
                                    .path();
                                let file = std::fs::File::open(path)?;
                                let offset = (view.page_file_len() / 2 / unit) * unit.get();
                                let len = range.end - range.start;
                                assert!(
                                    offset >= range.end && offset + len <= view.page_file_len()
                                );
                                rustix::fs::fadvise(
                                    &file,
                                    offset,
                                    std::num::NonZeroU64::new(len),
                                    rustix::fs::Advice::DontNeed,
                                )?;
                            }
                            fetched =
                                view.warm_range(range.start, range.end - range.start, &mut buf)?;
                        }
                        spent = t.elapsed().as_nanos();
                    }
                    worst = worst.max(start.elapsed().as_nanos());
                    Ok(v.unwrap().0)
                })?;
                if std::env::var_os("PC_FAULT_PROBE").is_some() {
                    let after = faults();
                    println!(
                        "{},{}",
                        after.0 - before_faults.0,
                        after.1 - before_faults.1
                    );
                }
                println!("{fetched},{spent},{worst}");
                return Ok(());
            }
            if std::env::var_os("PC_SPANS").is_some() {
                let seen = std::cell::Cell::new(0usize);
                let crossed = std::cell::Cell::new(0usize);
                let hints = std::env::var("PC_SPAN_HINT").ok();
                let keys = if hints.is_some() {
                    std::fs::read_to_string(std::env::var("PC_POINT_TRACE")?)?
                        .split_whitespace()
                        .map(str::parse::<u64>)
                        .collect::<std::result::Result<Vec<_>, _>>()?
                } else {
                    Vec::new()
                };
                let mut accepted = 0;
                let before = faults();
                probe(open, |k| {
                    if let Some(plan) = hints.as_deref() {
                        let i = seen.get();
                        assert_eq!(keys[i], k);
                        const WINDOW: usize = 8;
                        if i.is_multiple_of(WINDOW) {
                            let chunk = &keys[i..keys.len().min(i + WINDOW)];
                            accepted += match plan {
                                "dense" => 0,
                                "first" => view.prefetch_keys(chunk, unit),
                                "span" => view.prefetch_key_prefixes(chunk, unit),
                                "capped" | "merged" => {
                                    let pages = if plan == "capped" { WINDOW } else { 2 * WINDOW };
                                    view.prefetch_bounded_prefixes(
                                        chunk,
                                        unit,
                                        unit,
                                        unit.get() * pages as u64,
                                    )
                                }
                                _ => panic!("bad hint"),
                            };
                        }
                    }
                    Ok(view
                        .get_binary_with_span(&k, unit, |range| {
                            seen.set(seen.get() + 1);
                            if range.start / unit != (range.end - 1) / unit {
                                crossed.set(crossed.get() + 1);
                            }
                        })?
                        .unwrap()
                        .0)
                })?;
                let after = faults();
                println!(
                    "{},{},{},{}",
                    seen.get(),
                    crossed.get(),
                    after.0 - before.0,
                    after.1 - before.1
                );
                if hints.is_some() {
                    println!("{accepted}");
                }
                return Ok(());
            }
            if std::env::var_os("PC_BORROW").is_some() {
                return probe(open, |k| Ok(view.get_binary(&k, unit)?.unwrap().0));
            }
            probe(open, |k| {
                Ok(view.get_with_page_prefix(&k, usize::MAX, unit)?.unwrap().0)
            })?;
        }
        "pc" => {
            let mut tree = DurableBPlusTree::<u64, Vec<u8>, Postcard>::open(dir, 1)?;
            if let Ok(unit) = std::env::var("PC_LEAF_BOUNDARY") {
                tree = if let Ok(divisor) = std::env::var("PC_GAP_DIVISOR") {
                    tree.with_leaf_padding_budget(
                        unit.parse()?,
                        divisor.parse()?,
                        std::env::var("PC_GAP_CAP")?.parse()?,
                    )
                } else if let Ok(budget) = std::env::var("PC_LAYOUT_BUDGET") {
                    tree.with_leaf_placement(persist_collections::LeafPlacement::Adaptive {
                        unit: unit.parse()?,
                        budget: budget.parse()?,
                        dense_bytes: std::env::var("PC_DENSE_ESTIMATE")?.parse()?,
                        boundary_bytes: std::env::var("PC_BOUNDARY_ESTIMATE")?.parse()?,
                    })
                } else {
                    tree.with_leaf_boundary(Some(unit.parse()?))
                };
            }
            if args[3] == "repack" {
                tree.load_sorted(0, (0..N).map(|k| (k, value(k))))?;
                if let Ok(bytes) = std::env::var("PC_LEAF_BYTES") {
                    tree = if std::env::var_os("PC_PREDICT").is_some() {
                        tree.with_predicted_leaf_budget(bytes.parse()?)
                    } else {
                        tree.with_leaf_budget(bytes.parse()?)
                    };
                }
                let start = Instant::now();
                let mut tx = tree.begin_write();
                for k in (0..N).step_by(64) {
                    let mut v = value(k);
                    v[0] ^= 1;
                    tx.put(k, v);
                }
                let generation = tx.commit()?;
                let write = start.elapsed().as_nanos();
                let start = Instant::now();
                tree.compact(generation)?;
                println!("{write},{}", start.elapsed().as_nanos());
                let mut view = tree.read_session(CachePolicy::Disabled)?;
                let mut n = 0;
                view.try_visit_range(&0, &u64::MAX, |k, v| {
                    assert_eq!(k, n);
                    let mut expected = value(k);
                    if k % 64 == 0 {
                        expected[0] ^= 1;
                    }
                    assert_eq!(v, expected);
                    n += 1;
                    Ok(())
                })?;
                assert_eq!(n, N);
            } else if load {
                let entries = (0..N).map(|k| (k, value(k)));
                if let Ok(bytes) = std::env::var("PC_LEAF_BYTES") {
                    if std::env::var_os("PC_PREDICT").is_some() {
                        tree.with_predicted_leaf_budget(bytes.parse()?)
                            .load_sorted(0, entries)?;
                    } else {
                        tree.load_sorted_with_leaf_budget(0, entries, bytes.parse()?)?;
                    }
                } else {
                    tree.load_sorted(0, entries)?;
                }
            } else {
                let mut view = tree.read_session(CachePolicy::Branches {
                    pages: 4096,
                    bytes: 4 << 20,
                })?;
                if std::env::var_os("PC_RANDOM").is_some() {
                    view.advise_access(persist_collections::AccessPattern::Random)?;
                }
                if let Ok(unit) = std::env::var("PC_PAGE_PREFIX") {
                    let page = unit.parse()?;
                    probe(open, |k| {
                        Ok(view.get_with_page_prefix(&k, usize::MAX, page)?.unwrap())
                    })?;
                } else {
                    probe(open, |k| Ok(view.get(&k)?.unwrap()))?;
                }
            }
        }
        "sqlite" => {
            let mut db = Connection::open(dir.join("data"))?;
            db.execute_batch(
                "PRAGMA synchronous=FULL; PRAGMA cache_size=-4096; PRAGMA mmap_size=0;",
            )?;
            let tx = db.transaction()?;
            if load {
                tx.execute_batch("CREATE TABLE items(k INTEGER PRIMARY KEY,v BLOB NOT NULL)")?;
                {
                    let mut stmt = tx.prepare("INSERT INTO items VALUES(?1,?2)")?;
                    for k in 0..N {
                        stmt.execute((cast::to_i64(k), value(k)))?;
                    }
                }
                tx.commit()?;
            } else {
                let mut stmt = tx.prepare("SELECT v FROM items WHERE k=?1")?;
                probe(open, |k| {
                    Ok(stmt.query_row([cast::to_i64(k)], |r| r.get(0))?)
                })?;
            }
        }
        "redb" => {
            let mut builder = Database::builder();
            builder.set_cache_size(4 << 20);
            let path = dir.join("data");
            if load {
                let db = builder.create(path)?;
                let tx = db.begin_write()?;
                {
                    let mut tab = tx.open_table(TABLE)?;
                    for k in 0..N {
                        tab.insert(k, value(k).as_slice())?;
                    }
                }
                tx.commit()?;
            } else {
                let db = builder.open(path)?;
                let tx = db.begin_read()?;
                let tab = tx.open_table(TABLE)?;
                probe(open, |k| Ok(tab.get_owned(k)?.unwrap().value().to_vec()))?;
            }
        }
        _ => panic!("unknown engine"),
    }
    Ok(())
}

#[test]
fn repeated_keys_retain_each_input_slot() {
    let keys = [7, 5, 7, 1];
    let plan = ordered(&keys, true);
    assert_eq!(plan.as_ref().unwrap().0, [1, 5, 7, 7]);
    assert_eq!(restore(vec![3, 1, 0, 2], plan), [0, 1, 2, 3]);
    assert_eq!(restore(vec![1, 2], ordered(&[1, 2], false)), [1, 2]);
    assert!(restore(Vec::<u64>::new(), ordered(&[], true)).is_empty());
}
