//! Hold multiple views of the same sealed segment across publication.
use persist_bench::cast;
use persist_collections::{CachePolicy, PipelinedRedo, Postcard, RedoLayerCache, RedoLimits};
use std::{env, io, time::Instant};

const KEYS: usize = 32;
fn rss() -> usize {
    std::fs::read_to_string("/proc/self/status")
        .unwrap()
        .lines()
        .find_map(|line| line.strip_prefix("VmRSS:"))
        .unwrap()
        .split_whitespace()
        .next()
        .unwrap()
        .parse()
        .unwrap()
}
fn main() -> io::Result<()> {
    let args: Vec<_> = env::args().collect();
    let size: usize = args[3].parse().unwrap();
    let n: usize = args[4].parse().unwrap();
    let open = || {
        PipelinedRedo::<u64, Vec<u8>, Postcard>::open(
            &args[1],
            1,
            RedoLimits {
                keys: KEYS,
                bytes: ((size + 128) * KEYS) as u64,
            },
        )
    };
    let mut db = open()?;
    db.load_sorted([(0, vec![0; size]), (1, vec![0; size])])?;
    db.put_group(
        (1..=KEYS as u64)
            .map(|k| (k, vec![cast::low_u8(k); size]))
            .collect(),
    )?;
    if env::var_os("PC_PIN_BASE").is_some() {
        db.checkpoint()?;
    }
    db.put(33, vec![33; size])?;
    db.put(1, vec![99; size])?;
    let mut cache = RedoLayerCache::default();
    macro_rules! measure {
        ($pin:expr) => {{
            let mut views = Vec::with_capacity(n);
            let mut times = Vec::with_capacity(n);
            let before = rss();
            for _ in 0..n {
                let t = Instant::now();
                views.push($pin?);
                times.push(t.elapsed().as_nanos());
            }
            let held = rss();
            db.put(1, vec![100; size])?;
            db.checkpoint()?;
            let mut reads = 0;
            for view in &mut views {
                let t = Instant::now();
                let one = view.get(&1)?.unwrap();
                let rows = view.range(&0, &15)?;
                reads += t.elapsed().as_nanos();
                assert_eq!(one, vec![99; size]);
                assert!(rows.into_iter().eq(
                    (0..16).map(|k| (k, vec![if k == 1 { 99 } else { cast::low_u8(k) }; size]))
                ));
                assert_eq!(view.get(&33)?, Some(vec![33; size]));
            }
            let t = Instant::now();
            drop(views);
            drop(cache);
            let release = t.elapsed().as_nanos();
            println!(
                "{before},{held},{reads},{release},{}",
                times
                    .iter()
                    .map(u128::to_string)
                    .collect::<Vec<_>>()
                    .join(",")
            );
        }};
    }
    match args[2].as_str() {
        "shared" => measure!(db.shared_read_session(CachePolicy::Disabled, &mut cache)),
        "copy" => measure!(db.read_session(CachePolicy::Disabled)),
        _ => panic!(),
    }
    drop(db);
    let mut after = open()?.read_session(CachePolicy::Disabled)?;
    assert!(
        after
            .range(&0, &33)?
            .into_iter()
            .eq((0..34).map(|k| (k, vec![if k == 1 { 100 } else { cast::low_u8(k) }; size])))
    );
    Ok(())
}
