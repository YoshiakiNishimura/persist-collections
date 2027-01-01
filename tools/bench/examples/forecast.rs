//! Repeated variable-size epochs. Feed the initial image and all patches via stdin.
#[path = "support/probes.rs"]
mod probes;
use persist_collections::{
    BinaryValue, CachePolicy, PipelinedRedo, Postcard, RedoLayout, RedoLimits, RedoSync,
    adaptive::{ByteForecast, WindowPeak},
};
use std::{
    io::{self, Read, Write},
    time::Instant,
};
fn main() -> io::Result<()> {
    let args: Vec<_> = std::env::args().collect();
    let plan = args[1].as_str();
    let counts: Vec<usize> = args[3].split(',').map(|n| n.parse().unwrap()).collect();
    let stop: usize = args[4].parse().unwrap();
    let width: usize = args.get(5).map_or(1, |w| w.parse().unwrap());
    assert!(matches!(width, 1 | 4 | 8));
    let size = 4096;
    let total = 1 << 20;
    let cap = total as u64;
    let mut buf = Vec::new();
    io::stdin().read_to_end(&mut buf)?;
    let escaped = std::env::var_os("PC_MIX_ESCAPE").is_some();
    let opened = Instant::now();
    let mut db = PipelinedRedo::<u64, BinaryValue, Postcard>::open_with_layout(
        &args[2],
        1,
        RedoLimits {
            keys: total / size,
            bytes: cap,
        },
        RedoSync::Data,
        if plan == "append" {
            RedoLayout::Append
        } else if escaped {
            RedoLayout::Escaped
        } else {
            RedoLayout::Fixed
        },
    )?;
    if buf.is_empty() {
        if args.get(6).is_some_and(|s| s == "open-time") {
            eprintln!("{}", opened.elapsed().as_nanos());
        }
        let mut out = io::stdout().lock();
        for (i, (key, value)) in db
            .read_session(CachePolicy::Disabled)?
            .range(&0, &u64::MAX)?
            .into_iter()
            .enumerate()
        {
            assert_eq!(key, i as u64);
            assert_eq!(value.0.len(), size);
            out.write_all(&value.0)?;
        }
        return Ok(());
    }
    let mut probes = probes::Probes::load()?;
    db.load_sorted(
        buf[..total]
            .chunks_exact(size)
            .enumerate()
            .map(|(i, b)| (i as u64, BinaryValue(b.to_vec()))),
    )?;
    if let Ok(rounds) = std::env::var("PC_MIX_AGE") {
        for k in 0..rounds.parse::<usize>().unwrap() {
            let i = k % (total / size);
            db.put(
                i as u64,
                BinaryValue(buf[i * size..(i + 1) * size].to_vec()),
            )?;
            db.checkpoint()?;
        }
    }
    let extent = usize::try_from(db.lookup_base_extent()).unwrap();
    let fit = std::env::var_os("PC_MIX_EXTENT").is_some();
    let diag = std::env::var_os("PC_MIX_DIAG");
    let mut samples = Vec::new();
    let policy = if std::env::var_os("PC_MIX_CACHE").is_some() {
        CachePolicy::All {
            pages: total / size,
            bytes: if fit { extent } else { total },
        }
    } else {
        CachePolicy::Disabled
    };
    if std::env::var_os("PC_MIX_TRACE").is_some() {
        db = db.with_frozen_cache(policy).with_cache_handoff();
        if std::env::var_os("PC_MIX_INHERIT").is_some() {
            db = db.with_pinned_page_reuse();
        }
    }
    let mut warm_ns = 0;
    if std::env::var_os("PC_MIX_WARM").is_some() {
        let t = Instant::now();
        if std::env::var_os("PC_MIX_LIVE").is_some() {
            let stats = db
                .try_warm_live_base(total / size, extent)?
                .expect("fresh live set fits");
            warm_ns = t.elapsed().as_nanos();
            if let Some(path) = std::env::var_os("PC_MIX_ACCOUNT") {
                std::fs::write(
                    path,
                    format!("{extent},{},{},{warm_ns}", stats.pages, stats.bytes),
                )?;
            }
        } else {
            db.warm_lookup_paths(policy, 0..(total / size) as u64)?;
            warm_ns = t.elapsed().as_nanos();
            if let Some(path) = std::env::var_os("PC_MIX_ACCOUNT") {
                let stats = db.lookup_stats().unwrap();
                std::fs::write(
                    path,
                    format!("{extent},{},{},{warm_ns}", stats.pages, stats.bytes),
                )?;
            }
        }
    }
    let storage = std::env::var("PC_MIX_STORAGE").ok();
    let repeat = std::env::var_os("PC_MIX_REPEAT").is_some();
    let bounded_tail = std::env::var_os("PC_MIX_TAIL").is_some();
    let rotate_ready = std::env::var_os("PC_MIX_PREPARE").is_some();
    if rotate_ready {
        db = db.with_preparation().with_fixed_priming();
    }
    let mut scratch = vec![0; size];
    let mut peak = WindowPeak::<4>::new(
        cap,
        if plan == "warm_peak" { cap / 2 } else { 0 },
        size as u64,
    );
    let mut forecast = ByteForecast::new(
        if plan == "append" { 0 } else { cap },
        if plan == "warm_avg" { cap / 2 } else { 0 },
        if matches!(plan, "ewma" | "warm_avg") {
            4
        } else {
            1
        }
        .try_into()
        .unwrap(),
    );
    let mut rows = buf[total..].chunks_exact(width * size + 8);
    let mut stats = vec![];
    let mut done = 0;
    let epochs = counts.len();
    let mut prepare_next = true;
    let coalesce = plan == "coalesce";
    for (epoch, count) in counts.into_iter().enumerate() {
        let mut times = Vec::with_capacity(count);
        let t = Instant::now();
        let pipeline = plan == "pipeline";
        let background = matches!(plan, "spare" | "half" | "full");
        let successor = background && epoch + 1 < epochs;
        let hint = match plan {
            "pipeline" | "capacity" | "bounded" | "drain" => {
                if epoch == 0 {
                    // Uniform bytes escape two of 256 symbols. Priming
                    // takes units of two physical bytes and is only a hint.
                    let prefix =
                        if escaped && matches!(storage.as_deref(), Some("expected" | "predict")) {
                            (cap + cap.div_ceil(128)).div_ceil(2)
                        } else {
                            cap
                        };
                    db.prime_fixed_prefix(prefix, &mut scratch)?;
                    if let Some(mode) = &storage {
                        match mode.as_str() {
                            "predict" => db.predict_escaped_spares(prefix, vec![0; size])?,
                            "reserve" => db.reserve_fixed_spares()?,
                            "half" => db.repeat_fixed_preparation(cap / 2, vec![0; size])?,
                            "sparse" => {}
                            "full" | "expected" => {
                                db.repeat_fixed_preparation(prefix, vec![0; size])?;
                            }
                            _ => panic!("unknown storage"),
                        }
                        db.start_preparation()?;
                    } else if repeat {
                        db.repeat_fixed_preparation(cap, vec![0; size])?;
                        db.start_preparation()?;
                    } else if epochs > 1 || rotate_ready {
                        db.start_fixed_preparation(cap, vec![0; size])?;
                    }
                }
                cap
            }
            "coalesce" => {
                if epoch == 0 {
                    db.prime_empty_fixed(&mut scratch)?;
                }
                if prepare_next && epoch + 1 < epochs {
                    db.start_fixed_preparation(cap, vec![0; size])?;
                }
                0
            }
            "spare" | "half" | "full" => {
                let next = match plan {
                    "spare" => 0,
                    "half" => cap / 2,
                    _ => cap,
                };
                if epoch == 0 {
                    db.prime_empty_fixed(&mut scratch)?;
                }
                if successor {
                    db.start_fixed_preparation(next, vec![0; size])?;
                }
                if epoch == 0 { cap } else { next }
            }
            "dense" => {
                db.prime_empty_fixed(&mut scratch)?;
                cap
            }
            "append" => 0,
            "peak" | "warm_peak" => db.prime_predicted(&peak, &mut scratch)?,
            "last" | "ewma" | "warm_avg" => db.prime_predicted(&forecast, &mut scratch)?,
            _ => panic!("unknown plan"),
        };
        let prime = t.elapsed().as_nanos() + std::mem::take(&mut warm_ns);
        for _ in 0..count {
            let row = rows.next().unwrap();
            let k = u64::from_le_bytes(row[..8].try_into().unwrap());
            let t = Instant::now();
            if width == 1 {
                db.put(k, BinaryValue(row[8..].to_vec()))?;
            } else {
                let batch = row[8..]
                    .chunks_exact(size)
                    .enumerate()
                    .map(|(j, v)| (k + j as u64, BinaryValue(v.to_vec())))
                    .collect();
                if bounded_tail {
                    db.put_atomic_with_remaining(batch, rows.len() as u64)?;
                } else {
                    db.put_atomic(batch)?;
                }
            }
            times.push(t.elapsed().as_nanos());
            if diag.is_some() {
                let mut prev = db.lookup_stats().unwrap_or_default();
                probes.verify_timed(size, |k| -> io::Result<_> {
                    let start = Instant::now();
                    let value = db.lookup_reused(policy)?(&k)?.unwrap().0;
                    let ns = start.elapsed().as_nanos();
                    let stats = db.lookup_stats().unwrap_or_default();
                    samples.push((
                        k,
                        stats.hits - prev.hits,
                        stats.misses - prev.misses,
                        stats.evictions - prev.evictions,
                        stats.bytes,
                        stats.pages,
                    ));
                    prev = stats;
                    Ok((value, ns))
                })?;
            } else {
                probes.verify(size, |k| -> io::Result<_> {
                    Ok(db.lookup_reused(policy)?(&k)?.unwrap().0)
                })?;
            }
            done += 1;
            if done == stop {
                std::process::exit(73)
            }
        }
        let t = Instant::now();
        if matches!(plan, "bounded" | "drain") && epoch + 1 == epochs {
            let retained =
                db.close_with_replay_budget(if plan == "bounded" { cap / 8 } else { 0 })?;
            stats.push((hint, retained, prime, t.elapsed().as_nanos(), times));
            break;
        }
        let actual = if matches!(plan, "capacity" | "bounded" | "drain") && epoch + 1 < epochs {
            0
        } else if coalesce && epoch + 1 < epochs {
            prepare_next = db.checkpoint_if(|_, bytes| bytes >= cap / 4)?;
            u64::from(prepare_next)
        } else if pipeline && epoch + 1 < epochs {
            if epoch + 2 < epochs {
                assert!(db.start_checkpoint_preparing_fixed(cap, vec![0; size])?);
            } else {
                assert!(db.start_checkpoint()?);
            }
            0
        } else if successor {
            assert!(db.checkpoint_prepared()?);
            0 // no forecast sample on prepared handoff
        } else if matches!(plan, "peak" | "warm_peak") {
            db.checkpoint_observed(&mut peak)?
        } else {
            db.checkpoint_observed(&mut forecast)?
        };
        stats.push((hint, actual, prime, t.elapsed().as_nanos(), times));
    }
    if let Some(path) = diag {
        let mut out = io::BufWriter::new(std::fs::File::create(path)?);
        for (k, h, m, e, b, p) in samples {
            writeln!(out, "{k},{h},{m},{e},{b},{p},{extent}")?;
        }
        out.flush()?;
    }
    probes.report();
    assert!(rows.next().is_none() && rows.remainder().is_empty());
    for (hint, actual, prime, ck, times) in stats {
        for ns in times {
            println!("{hint},{actual},{prime},{ck},{ns}");
        }
    }
    Ok(())
}
