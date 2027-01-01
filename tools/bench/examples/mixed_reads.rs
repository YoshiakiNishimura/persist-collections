//! Warm single-reader comparison. Pair with src/bin/mixed_reads_native.rs and src/experiments/mixed_reads.rs.
use persist_bench::cast;
#[cfg(feature = "alloc-probe")]
#[path = "mixed_reads/alloc_probe.rs"]
mod alloc_probe;
use persist_collections::{BinaryValue, CachePolicy, DurableBPlusTree, PageEviction, Postcard};
use redb::{Database, ReadableDatabase, ReadableTable, TableDefinition};
use rusqlite::Connection;
use std::{env, path::Path, time::Instant};
fn row_count() -> u64 {
    if env::var_os("MIXED_LARGE").is_some() {
        262_144
    } else {
        32768
    }
}
const WIDTH: u64 = 32;
type Key = [u8; 8];
type Row = (Key, Vec<u8>);
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
fn row(i: u64) -> Row {
    static SKEW: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if *SKEW.get_or_init(|| env::var_os("RANGE_SKEW").is_some()) {
        return (
            i.to_be_bytes(),
            i.to_le_bytes().repeat(if i < 131_072 { 64 } else { 192 }),
        );
    }
    (i.to_be_bytes(), i.to_le_bytes().repeat(128))
}
fn pairs(
    open: Instant,
    mut seed: u32,
    mut query: impl FnMut(Key, Option<Key>) -> Result<Vec<Row>>,
) -> Result<()> {
    let setup = open.elapsed().as_nanos();
    let count = row_count();
    if let Some(path) = env::var_os("RANGE_REPEAT") {
        let ids = std::fs::read_to_string(path)?
            .lines()
            .map(str::parse::<u64>)
            .collect::<std::result::Result<Vec<_>, _>>()?;
        assert!(!ids.is_empty());
        let passes = if env::var_os("RANGE_INDEPENDENT").is_some() {
            1
        } else {
            3
        };
        let mut samples = Vec::with_capacity(passes * ids.len());
        for _ in 0..passes {
            #[cfg(feature = "alloc-probe")]
            let mut counts = (0u64, 0u64, 0usize);
            for &id in &ids {
                let key = id.to_be_bytes();
                let t = Instant::now();
                #[cfg(feature = "alloc-probe")]
                let before = alloc_probe::snapshot();
                let out = query(key, None)?;
                #[cfg(feature = "alloc-probe")]
                {
                    let after = alloc_probe::snapshot();
                    counts.0 += after.0 - before.0;
                    counts.1 += after.1 - before.1;
                    counts.2 += out[0].1.len();
                }
                samples.push((id, t.elapsed().as_nanos()));
                assert_eq!(out, [row(id)]);
            }
            #[cfg(feature = "alloc-probe")]
            eprintln!("alloc,{},{},{},{}", ids.len(), counts.0, counts.1, counts.2);
        }
        println!("open,{setup}");
        for (id, t) in samples {
            println!("{id},{t}");
        }
        return Ok(());
    }
    #[cfg(target_os = "linux")]
    if let Ok(percent) = env::var("WARM_SHUFFLE") {
        let percent: usize = percent.parse()?;
        assert!(percent <= 100);
        let n = 32768usize;
        let base = u64::from(seed.wrapping_mul(2_654_435_761)) % (count - n as u64 + 1);
        let mut keys: Vec<_> = (base..base + n as u64).collect();
        // Shuffle only the selected slots, preserving the key multiset.
        let slots: Vec<_> = (0..n)
            .filter(|i| i * percent / 100 != (i + 1) * percent / 100)
            .collect();
        for i in (1..slots.len()).rev() {
            seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            let j = ((u64::from(seed) * (i + 1) as u64) >> 32) as usize;
            keys.swap(slots[i], slots[j]);
        }
        for &id in &keys {
            assert_eq!(query(id.to_be_bytes(), None)?, [row(id)]);
        }
        let mut times = Vec::with_capacity(n);
        let before = counters()?;
        for &id in &keys {
            let key = id.to_be_bytes();
            let t = Instant::now();
            let out = query(key, None)?;
            times.push(t.elapsed().as_nanos());
            assert_eq!(out, [row(id)]);
        }
        let after = counters()?;
        println!("warm,{},{}", after[0] - before[0], after[1] - before[1]);
        for (k, t) in keys.into_iter().zip(times) {
            println!("{k},{t}");
        }
        return Ok(());
    }
    if env::var_os("STARTUP_POINTS").is_some() {
        let mut seen = std::collections::HashSet::new();
        let mut times = Vec::new();
        while times.len() < 1024 {
            seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            let id = (u64::from(seed) * count) >> 32;
            if !seen.insert(id) {
                continue;
            }
            let k = id.to_be_bytes();
            let t = Instant::now();
            let out = query(k, None)?;
            times.push((id, t.elapsed().as_nanos()));
            assert_eq!(out, [row(id)]);
        }
        println!("open,{setup}");
        for (id, t) in times {
            println!("{id},{t}");
        }
        return Ok(());
    }
    if env::var_os("COLD_RANGES").is_some() {
        let variable = env::var_os("RANGE_VARIABLE").is_some();
        let mut samples = Vec::new();
        let mix = env::var("RANGE_MIX")
            .ok()
            .map(|x| x.parse::<usize>())
            .transpose()?;
        if env::var_os("RANGE_PAUSE").is_some() {
            // The parent verifies residency of its own fixture before allowing reads.
            eprintln!("READY,{setup}");
            let mut ack = String::new();
            std::io::stdin().read_line(&mut ack)?;
            assert_eq!(ack, "go\n");
        }
        let audit = env::var_os("RANGE_PROFILE").is_some();
        if audit {
            eprintln!("BEGIN,{setup}");
        }
        for j in 0..if mix.is_some() {
            301
        } else if variable {
            130
        } else {
            129
        } {
            seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            let width = match mix {
                Some(0) => 1,
                Some(step) if j == 0 || j % step != 0 => 1,
                Some(step) => [8, 32, 128][(j / step - 1) % 3],
                None if variable => [8, 32, 128][j % 3],
                None => WIDTH,
            };
            let slot = if variable { 128 } else { WIDTH };
            let first = (u64::from(seed) % (count / slot)) * slot;
            let lo = first.to_be_bytes();
            let hi = (first + width - 1).to_be_bytes();
            let t = Instant::now();
            let rows = query(lo, (width != 1).then_some(hi))?;
            samples.push((width, first, t.elapsed().as_nanos()));
            assert!(rows.into_iter().eq((first..first + width).map(row)));
        }
        if audit {
            eprintln!("END");
        }
        for (width, k, t) in samples {
            println!("{width},{k},{t}");
        }
        return Ok(());
    }
    if env::var_os("RANGE_SWEEP").is_some() {
        let mut samples = Vec::new();
        let initial = seed;
        for _ in 0..2 {
            samples.clear();
            seed = initial;
            for j in 0..512 {
                seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                let first = (u64::from(seed) * (count - 127)) >> 32;
                let mut widths = [1u64, 8, 32, 128, 0];
                widths.rotate_left(j % 5);
                for code in widths {
                    let n = if code == 0 { 32 } else { code };
                    let lo = first.to_be_bytes();
                    let hi = (n > 1).then(|| (first + n - 1).to_be_bytes());
                    let t = Instant::now();
                    let rows = if code == 0 {
                        let mut rows = Vec::with_capacity(32);
                        for id in first..first + n {
                            rows.extend(query(id.to_be_bytes(), None)?);
                        }
                        rows
                    } else {
                        query(lo, hi)?
                    };
                    samples.push((code, first, t.elapsed().as_nanos()));
                    assert!(rows.into_iter().eq((first..first + n).map(row)));
                }
            }
        }
        for (code, k, t) in samples {
            println!("{code},{k},{t}");
        }
        return Ok(());
    }
    let mut samples = Vec::with_capacity(8192);
    for _ in 0..2 {
        samples.clear();
        for _ in 0..4096 {
            for width in [1, WIDTH] {
                seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                let first = (u64::from(seed) * (count + 1 - width)) >> 32;
                let lo = first.to_be_bytes();
                let hi = (width > 1).then(|| (first + width - 1).to_be_bytes());
                let start = Instant::now();
                let result = query(lo, hi)?;
                samples.push((width, first, start.elapsed().as_nanos()));
                assert!(result.into_iter().eq((first..first + width).map(row)));
            }
        }
    }
    for (width, k, t) in samples {
        println!("{width},{k},{t}");
    }
    Ok(())
}
#[cfg(target_os = "linux")]
fn counters() -> Result<[u64; 3]> {
    let io = std::fs::read_to_string("/proc/self/io")?;
    let bytes = io
        .lines()
        .find_map(|l| l.strip_prefix("read_bytes:"))
        .ok_or("no read counter")?
        .trim()
        .parse()?;
    let mut usage = std::mem::MaybeUninit::<libc::rusage>::uninit();
    // SAFETY: getrusage initializes the entire output on success.
    let usage = unsafe {
        if libc::getrusage(libc::RUSAGE_SELF, usage.as_mut_ptr()) != 0 {
            return Err(std::io::Error::last_os_error().into());
        }
        usage.assume_init()
    };
    Ok([
        bytes,
        cast::to_u64(usage.ru_majflt),
        cast::to_u64(usage.ru_minflt),
    ])
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args().collect();
    let dir = Path::new(&args[2]);
    let path = dir.join("db");
    let seed = args[3].parse::<u32>()?;
    let budget = args[4].parse::<usize>()? << 20;
    let open = Instant::now();
    let input = (0..row_count()).map(row);
    match args[1].as_str() {
        "pc"
        | "fifo"
        | "mapped_leaf"
        | "mapped_index"
        | "mapped"
        | "branch"
        | "mapped_branch"
        | "point_branch"
        | "mapped_point_branch"
        | "mapped_borrow_branch"
        | "borrow_branch" => {
            let mut db = DurableBPlusTree::<Key, BinaryValue, Postcard>::open(dir, 1)?;
            if seed == 0 {
                let entries = input.map(|(k, v)| (k, BinaryValue(v)));
                if let Some(limit) = env::var_os("MIXED_LEAF_BYTES") {
                    if env::var_os("MIXED_PREDICT").is_some() {
                        db = db.with_predicted_leaf_budget(
                            limit.to_str().ok_or("invalid budget")?.parse()?,
                        );
                    }
                    if let Ok(policy) = env::var("MIXED_PADDING") {
                        let unit = limit.to_str().ok_or("bad unit")?.parse()?;
                        db = match policy.as_str() {
                            "full" => db.with_leaf_boundary(Some(unit)),
                            "packed" => db,
                            divisor => {
                                let d: std::num::NonZeroU32 = divisor.parse()?;
                                let cap = row_count() * 1024 / u64::from(d.get());
                                db.with_leaf_padding_budget(unit, d, cap)
                            }
                        };
                    }
                    db.load_sorted_with_leaf_budget(
                        0,
                        entries,
                        limit.to_str().ok_or("invalid budget")?.parse()?,
                    )?;
                } else {
                    db.load_sorted(0, entries)?;
                }
            } else {
                let eviction = if args[1] == "fifo" {
                    PageEviction::Fifo
                } else {
                    PageEviction::BranchPriority
                };
                let branches = args[1].ends_with("branch");
                let policy = if matches!(args[1].as_str(), "mapped_index" | "mapped_leaf") {
                    CachePolicy::Disabled
                } else if branches {
                    CachePolicy::Branches {
                        pages: usize::MAX,
                        bytes: budget,
                    }
                } else {
                    CachePolicy::All {
                        pages: usize::MAX,
                        bytes: budget,
                    }
                };
                let mut view = db.read_session_with_eviction(policy, eviction)?;
                #[cfg(target_os = "linux")]
                if env::var_os("MIXED_RANDOM_IO").is_some() {
                    view.advise_access(persist_collections::AccessPattern::Random)?;
                }
                #[cfg(target_os = "linux")]
                if let Ok(size) = env::var("STARTUP_SCRATCH") {
                    let bytes = size.parse()?;
                    assert!(view.configure_aligned_reads(bytes, bytes));
                }
                #[cfg(target_os = "linux")]
                let access = {
                    use persist_collections::AccessPattern;
                    persist_collections::IndexAccess {
                        build: match args.get(5).map(String::as_str) {
                            Some("normal") => AccessPattern::Normal,
                            Some("sequential") => AccessPattern::Sequential,
                            Some("random") | None => AccessPattern::Random,
                            _ => return Err("invalid mapping advice".into()),
                        },
                        query: AccessPattern::Random,
                    }
                };
                if args[1].starts_with("mapped") {
                    // SAFETY: the harness owns each private temporary store
                    // and the writer exited before any read-only trials.
                    #[cfg(target_os = "linux")]
                    unsafe {
                        view.map_committed(access.query)?;
                    }
                    #[cfg(not(target_os = "linux"))]
                    return Err("mapped trial requires Linux mmap".into());
                }
                #[cfg(target_os = "linux")]
                if let Ok(batch) = env::var("PAIRED_BATCH") {
                    use persist_collections::adaptive::PairedLatency;
                    let mut control =
                        PairedLatency::new(false, env::var("PAIRED_PERIOD")?.parse()?, 0).unwrap();
                    let unit = env::var("PAIRED_UNIT")?.parse()?;
                    let batch: usize = batch.parse()?;
                    let auto = env::var_os("PAIRED_AUTO").is_some();
                    let measured = env::var_os("PAIRED_OBSERVED").is_some();
                    let extended = env::var_os("PAIRED_SHIFT").is_some();
                    let mut heat = persist_collections::adaptive::ReadHeat::new(
                        2.try_into().unwrap(),
                        env::var("PAIRED_PERIOD")?.parse()?,
                        0,
                    )
                    .unwrap();
                    let mut keys: Vec<_> = (0..32768u64)
                        .map(|i| (i + u64::from(seed)).to_be_bytes())
                        .collect();
                    let mut rng = seed;
                    for i in (1..keys.len()).rev() {
                        rng = rng.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                        keys.swap(i, ((u64::from(rng) * (i + 1) as u64) >> 32) as usize);
                    }
                    for phase in 0..if extended { 5 } else { 3 } {
                        if phase == 3 {
                            for k in &mut keys {
                                *k = (u64::from_be_bytes(*k) + row_count() / 2).to_be_bytes();
                            }
                        }
                        let mut warm = 0;
                        let before = counters()?;
                        let mut elapsed = 0;
                        let mut mapped = 0;
                        for group in keys.chunks(batch) {
                            let t = Instant::now();
                            let (rows, path) = if measured {
                                warm += usize::from(heat.warm());
                                view.observed_binary_batch(group, unit, &mut heat)?
                            } else if auto {
                                view.adaptive_binary_batch(
                                    group,
                                    unit,
                                    phase != 0 && phase != 3,
                                    &mut control,
                                )?
                            } else {
                                (
                                    view.get_binary_batch(
                                        group,
                                        unit,
                                        persist_collections::BinaryBatch::Direct,
                                    )?,
                                    args[1].starts_with("mapped"),
                                )
                            };
                            elapsed += t.elapsed().as_nanos();
                            mapped += usize::from(path);
                            assert_eq!(rows.len(), group.len());
                            for (k, v) in group.iter().zip(rows) {
                                assert_eq!(v.unwrap().0, row(u64::from_be_bytes(*k)).1);
                            }
                        }
                        let after = counters()?;
                        println!(
                            "{phase},{elapsed},{mapped},{},{}{}",
                            after[0] - before[0],
                            after[1] - before[1],
                            if extended {
                                format!(",{warm}")
                            } else {
                                String::new()
                            }
                        );
                    }
                    return Ok(());
                }
                #[cfg(target_os = "linux")]
                if args[1] == "mapped_leaf" {
                    let profile = args.len() > 5;
                    let before = if profile { counters()? } else { [0; 3] };
                    let start = Instant::now();
                    let index = if profile {
                        view.mapped_leaf_index_with_access(budget, access)?
                    } else {
                        view.mapped_leaf_index(budget)?
                    }
                    .ok_or("leaf budget exceeded")?;
                    let elapsed = start.elapsed().as_nanos();
                    println!("index,{elapsed},{}", index.reserved_bytes());
                    let mid = if profile { counters()? } else { [0; 3] };
                    let query_start = Instant::now();
                    pairs(open, seed, |k, end| match end {
                        None => Ok(vec![(k, index.get(&k)?.unwrap().to_vec())]),
                        Some(last) => {
                            let mut rows = Vec::with_capacity(cast::to_usize(WIDTH));
                            index.visit(&k, &last, |key, v| rows.push((key, v.to_vec())))?;
                            Ok(rows)
                        }
                    })?;
                    if profile {
                        let ns = query_start.elapsed().as_nanos();
                        let after = counters()?;
                        println!(
                            "profile,{ns},{},{},{},{},{},{}",
                            mid[0] - before[0],
                            mid[1] - before[1],
                            mid[2] - before[2],
                            after[0] - mid[0],
                            after[1] - mid[1],
                            after[2] - mid[2]
                        );
                    }
                    return Ok(());
                }
                #[cfg(target_os = "linux")]
                if args[1] == "mapped_index" {
                    let start = Instant::now();
                    let index = view
                        .mapped_binary_index(budget)?
                        .ok_or("index budget exceeded")?;
                    let elapsed = start.elapsed().as_nanos();
                    println!("index,{elapsed},{}", index.reserved_bytes());
                    return pairs(open, seed, |k, end| match end {
                        None => Ok(vec![(k, index.get(&k).unwrap().to_vec())]),
                        Some(last) => Ok(index
                            .range(&k, &last)
                            .iter()
                            .map(|&(k, v)| (k, v.to_vec()))
                            .collect()),
                    });
                }
                #[cfg(unix)]
                let aligned = env::var_os("RANGE_ALIGNED").is_some();
                let mut windows = env::var("RANGE_WINDOW")
                    .ok()
                    .map(|n| -> Result<_> {
                        let boundary = env::var("RANGE_BOUNDARY")
                            .ok()
                            .map(|b| b.parse())
                            .transpose()?;
                        Ok(persist_collections::ScanBuffers::dual(n.parse()?, 0)?
                            .with_leaf_boundary(boundary)
                            .with_aligned_descent(env::var_os("RANGE_EARLY").is_some()))
                    })
                    .transpose()?;
                #[cfg(unix)]
                let density = env::var("RANGE_DENSITY")
                    .ok()
                    .map(|v| v.parse())
                    .transpose()?;
                #[cfg(unix)]
                let layout = env::var("RANGE_BOUNDARY")
                    .ok()
                    .map(|v| v.parse())
                    .transpose()?;
                #[cfg(unix)]
                let mut learned = if let Ok(regions) = env::var("RANGE_LEARN") {
                    let count: usize = regions.parse()?;
                    (0..count)
                        .map(|_| {
                            persist_collections::LeafDensity::new(layout.unwrap(), density.unwrap())
                        })
                        .collect::<Vec<_>>()
                } else {
                    Vec::new()
                };
                #[cfg(unix)]
                let shift: i8 = env::var("RANGE_SHIFT")
                    .unwrap_or_default()
                    .parse()
                    .unwrap_or(0);
                let borrowed = args[1].contains("borrow");
                let point = borrowed || args[1].contains("point");
                // SAFETY: sysconf reads a system constant, no pointer arguments.
                let unit = std::num::NonZeroU64::new(u64::try_from(unsafe {
                    libc::sysconf(libc::_SC_PAGESIZE)
                })?)
                .unwrap();
                if let Ok(limit) = env::var("RANGE_FIFO") {
                    use persist_collections::result_cache::{Group, Plan, Replacement};
                    let group = Group::new(view, 0);
                    let limit = limit.parse::<usize>()?;
                    let mut reader = group.reader(Plan::Local(Replacement::Fifo), limit);
                    if let Ok(hint) = env::var("RANGE_PHASE") {
                        let boundary = env::var("RANGE_BOUNDARY")?.parse::<usize>()?;
                        let fifo = Plan::Local(Replacement::Fifo);
                        let (initial, next) = match hint.as_str() {
                            "first" => (fifo, Plan::Bypass),
                            "last" => (Plan::Bypass, fifo),
                            "never" => (Plan::Bypass, Plan::Bypass),
                            "always" => (fifo, fifo),
                            _ => return Err("invalid phase hint".into()),
                        };
                        let streaming = env::var_os("RANGE_STREAM_LEAF").is_some();
                        reader.switch(initial);
                        let mut requests = 0;
                        return pairs(open, seed, |k, end| {
                            assert!(end.is_none());
                            if requests == boundary && reader.plan() != next {
                                reader.switch(next);
                            }
                            requests += 1;
                            let value = if streaming {
                                reader.get_binary_streaming(&k, unit)?
                            } else {
                                reader.get_binary(&k, unit)?
                            }
                            .ok_or("missing fixture key")?;
                            Ok(vec![(k, value.0)])
                        });
                    }
                    if let Ok(divisor) = env::var("RANGE_SHADOW") {
                        use persist_collections::result_cache::ShadowFifo;
                        let divisor = divisor.parse::<std::num::NonZeroUsize>()?.get();
                        let slots = (limit / divisor).try_into()?;
                        let mut shadow = ShadowFifo::new(slots, (limit / divisor / 4).try_into()?);
                        reader.switch(Plan::Bypass);
                        return pairs(open, seed, |k, end| {
                            assert!(end.is_none());
                            let value =
                                reader.get_binary(&k, unit)?.ok_or("missing fixture key")?;
                            if u64::from_be_bytes(k).is_multiple_of(divisor as u64)
                                && let Some(plan) = shadow.observe(&k, 1, 1)
                                && reader.plan() != plan
                            {
                                reader.switch(plan);
                            }
                            Ok(vec![(k, value.0)])
                        });
                    }
                    let mut marks = env::var_os("RANGE_SECOND").map(|_| vec![None; limit]);
                    return pairs(open, seed, |k, end| {
                        assert!(end.is_none());
                        let value = if let Some(tags) = &mut marks {
                            reader.get_binary_with_admission(&k, unit, |key, _| {
                                let slot =
                                    cast::to_usize(u64::from_be_bytes(*key) % tags.len() as u64);
                                tags[slot].replace(*key) == Some(*key)
                            })?
                        } else {
                            reader.get_binary(&k, unit)?
                        }
                        .ok_or("missing fixture key")?;
                        Ok(vec![(k, value.0)])
                    });
                }
                if env::var_os("MIXED_AUDIT").is_some() {
                    let mut prev = None;
                    let mut leaves = 0;
                    let mut crossing = 0;
                    let boundary = env::var("MIXED_LEAF_BYTES")
                        .ok()
                        .map(|x| x.parse::<std::num::NonZeroU64>())
                        .transpose()?;
                    let mut total = 0;
                    let mut branches = 0;
                    for id in 0..row_count() {
                        let span = std::cell::Cell::new(None);
                        let (k, v) = row(id);
                        let got = view
                            .get_binary_with_span(&k, unit, |r| span.set(Some(r)))?
                            .unwrap();
                        assert_eq!(got.0, v);
                        let r = span.take().ok_or("no leaf span")?;
                        if prev.as_ref() != Some(&r) {
                            if let Some(last) = prev {
                                assert!(last.end <= r.start);
                            }
                            leaves += 1;
                            let alignment = boundary.unwrap_or(unit);
                            if id == 0 {
                                branches = view.stats().pages;
                            }
                            total += r.end - r.start;
                            crossing += u64::from(r.start / alignment != (r.end - 1) / alignment);
                            prev = Some(r);
                        }
                    }
                    if boundary.is_some() {
                        println!("{leaves},{crossing},{total},{branches}");
                    } else {
                        println!("{leaves},{crossing}");
                    }
                    return Ok(());
                }
                #[cfg(unix)]
                if env::var_os("STARTUP_TAIL").is_some() {
                    use std::os::unix::fs::FileExt;
                    // Private, immutable bulk-loaded fixture: leaves precede branch levels.
                    let file = std::fs::File::open(dir.join("pages.0"))?;
                    let end = file.metadata()?.len();
                    let size = budget.min(usize::try_from(end)?);
                    file.read_exact_at(&mut vec![0; size], end - size as u64)?;
                }
                #[cfg(unix)]
                if env::var_os("STARTUP_RETAIN").is_some() {
                    assert_eq!(view.cache_committed_tail(budget)?, budget);
                }
                let trace_leaves = env::var_os("RANGE_SPANS").is_some();
                let mut spans = Vec::new();
                let before = view.stats();
                pairs(open, seed, |k, end| match end {
                    None => Ok(vec![(
                        k,
                        (if trace_leaves {
                            let span = std::cell::Cell::new(None);
                            let value =
                                view.get_binary_with_span(&k, unit, |r| span.set(Some(r)))?;
                            spans.push(span.take().ok_or("no leaf address")?);
                            value
                        } else if point {
                            view.get_binary(&k, unit)?
                        } else {
                            view.get(&k)?
                        })
                        .unwrap()
                        .0,
                    )]),
                    #[cfg(unix)]
                    Some(last) if windows.is_some() => {
                        let buffers = windows.as_mut().unwrap();
                        if !learned.is_empty() {
                            let mut rows = Vec::new();
                            let start = u64::from_be_bytes(k);
                            let index = usize::from(learned.len() > 1 && start >= 131_072);
                            let estimate = u64::from_be_bytes(last) - start + 1;
                            let estimate = match shift {
                                -1 => estimate.div_ceil(2),
                                0 => estimate,
                                1 => estimate.saturating_mul(2),
                                _ => return Err("bad shift".into()),
                            };
                            view.try_visit_range_planned(
                                &k,
                                &last,
                                estimate.try_into()?,
                                buffers,
                                &mut learned[index],
                                |key, v| {
                                    rows.push((key, v.0));
                                    Ok(())
                                },
                            )?;
                            return Ok(rows);
                        }
                        if let (Some(rows), Some(bytes)) = (density, layout) {
                            let count = u64::from_be_bytes(last) - u64::from_be_bytes(k) + 1;
                            buffers.plan_range(count.try_into()?, rows, bytes);
                        }
                        let mut rows = Vec::new();
                        view.try_visit_range_cached(&k, &last, buffers, |key, v| {
                            rows.push((key, v.0));
                            Ok(())
                        })?;
                        Ok(rows)
                    }
                    #[cfg(unix)]
                    Some(last) if aligned => Ok(view
                        .range_binary_with_boundary(&k, &last, unit)?
                        .into_iter()
                        .map(|(k, v)| (k, v.0))
                        .collect()),
                    Some(last) => Ok((if borrowed {
                        view.range_binary(&k, &last)?
                    } else {
                        view.range_cached(&k, &last)?
                    })
                    .into_iter()
                    .map(|(k, v)| (k, v.0))
                    .collect()),
                })?;
                if trace_leaves {
                    let stats = view.stats();
                    eprintln!(
                        "CACHE,{},{}",
                        stats.misses - before.misses,
                        stats.hits - before.hits
                    );
                    for s in spans {
                        eprintln!("SPAN,{},{}", s.start, s.end);
                    }
                }
            }
        }
        "sqlite" => {
            let mut db = Connection::open(path)?;
            if let Ok(page) = env::var("STARTUP_SQL_PAGE") {
                let bytes = page.parse::<u32>()?;
                if seed == 0 {
                    db.pragma_update(None, "page_size", bytes)?;
                }
                let actual: u32 = db.pragma_query_value(None, "page_size", |r| r.get(0))?;
                assert_eq!(bytes, actual);
            }
            db.execute_batch(&format!("PRAGMA journal_mode=WAL;PRAGMA synchronous=FULL;PRAGMA mmap_size=0;PRAGMA cache_size=-{};",budget/1024))?;
            let tx = db.transaction()?;
            if seed == 0 {
                tx.execute_batch(if env::var_os("STARTUP_ROWID").is_some() {
                    "CREATE TABLE kv(k BLOB NOT NULL PRIMARY KEY,v BLOB NOT NULL);"
                } else {
                    "CREATE TABLE kv(k BLOB PRIMARY KEY,v BLOB NOT NULL) WITHOUT ROWID;"
                })?;
                {
                    let mut ins = tx.prepare("INSERT INTO kv VALUES(?,?)")?;
                    for (k, v) in input {
                        ins.execute((k.as_slice(), v))?;
                    }
                }
                tx.commit()?;
                if env::var_os("STARTUP_SQL_PAGE").is_some() {
                    db.execute_batch("VACUUM;PRAGMA wal_checkpoint(TRUNCATE);")?;
                }
            } else {
                let mut get = tx.prepare("SELECT v FROM kv WHERE k=?")?;
                let mut scan =
                    tx.prepare("SELECT k,v FROM kv WHERE k BETWEEN ? AND ? ORDER BY k")?;
                pairs(open, seed, |k, end| {
                    let Some(last) = end else {
                        return Ok(vec![(k, get.query_row([k.as_slice()], |r| r.get(0))?)]);
                    };
                    let mut out = Vec::with_capacity(cast::to_usize(WIDTH));
                    let mut rows = scan.query([k.as_slice(), last.as_slice()])?;
                    while let Some(r) = rows.next()? {
                        out.push((r.get_ref(0)?.as_blob()?.try_into()?, r.get(1)?));
                    }
                    Ok(out)
                })?;
            }
        }
        "redb" => {
            const TABLE: TableDefinition<&[u8], &[u8]> = TableDefinition::new("kv");
            let mut builder = Database::builder();
            builder.set_cache_size(budget);
            if seed == 0 {
                let db = builder.create(path)?;
                let tx = db.begin_write()?;
                {
                    let mut t = tx.open_table(TABLE)?;
                    for (k, v) in input {
                        t.insert(k.as_slice(), v.as_slice())?;
                    }
                }
                tx.commit()?;
            } else {
                let db = builder.open(path)?;
                let tx = db.begin_read()?;
                let t = tx.open_table(TABLE)?;
                pairs(open, seed, |k, end| {
                    let Some(last) = end else {
                        return Ok(vec![(k, t.get(k.as_slice())?.unwrap().value().to_vec())]);
                    };
                    let mut out = Vec::with_capacity(cast::to_usize(WIDTH));
                    for pair in t.range(k.as_slice()..=last.as_slice())? {
                        let (key, value) = pair?;
                        out.push((key.value().try_into()?, value.value().to_vec()));
                    }
                    Ok(out)
                })?;
            }
        }
        _ => panic!("unknown engine"),
    }
    Ok(())
}
