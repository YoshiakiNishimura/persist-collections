//! A single synchronous write, followed by a batch of independent point reads.
use super::{
    CachePolicy, Connection, Database, Instant, Path, Postcard, ReadableDatabase, Result, Store,
    TABLE,
};
use persist_bench::cast;
use persist_collections::{PipelinedRedo, RedoLayout, RedoLimits, RedoSync};

const N: usize = 16384;
const STEPS: usize = 128;

pub(super) fn run(dir: &Path, engine: &str, width: usize) -> Result<()> {
    assert!(matches!(width, 1 | 19 | 99));
    let trace: Vec<u64> = std::io::read_to_string(std::io::stdin())?
        .split_whitespace()
        .map(str::parse)
        .collect::<std::result::Result<_, _>>()?;
    assert_eq!(trace.len(), STEPS * (1 + width));
    let initial = || (0..N as u64).map(|k| (k, 0));
    let mut expected = vec![0u64; N];
    let mut answers = vec![0; STEPS * width];
    let mut times = vec![0; answers.len()];
    let classify = std::env::var_os("PC_POINT_CLASSES").is_some();
    let mut labels = Vec::new();
    let mut probes = Vec::with_capacity(STEPS);
    let mut batch = Vec::with_capacity(STEPS);
    macro_rules! measure {
        ($db:ident,$open:expr,$setup:block,$key:ident,$value:ident,$write:block,$prepare:block,$record:block,$end:block) => {{
            let begin=Instant::now();
            $setup
            let startup=begin.elapsed().as_nanos();
            for (i,line) in trace.chunks_exact(width+1).enumerate(){
                let $key=line[0];
                let $value=(i+1) as u64;
                let start=Instant::now();
                $write
                let write=start.elapsed().as_nanos();
                macro_rules! points {
                    ($q:ident,$expr:expr)=>{{
                        for (j,&$q) in line[1..].iter().enumerate(){
                            let t=Instant::now();
                            let result=$expr;
                            times[i*width+j]=t.elapsed().as_nanos();
                            answers[i*width+j]=result;
                        }
                    }}
                }
                let reads=Instant::now();
                {
                    $prepare
                }
                let read=reads.elapsed().as_nanos();
                batch.push((write,read));
                $record
                expected[cast::to_usize($key)]=$value;
                for (j,k) in line[1..].iter().enumerate(){assert_eq!(answers[i*width+j],expected[cast::to_usize(*k)]);}
            }
            let start=Instant::now();
            $end
            let drain=start.elapsed().as_nanos();
            drop($db);
            let mut reopened=$open;
            reopened.probe(expected.iter().enumerate().map(|(k,v)|(k as u64,*v)))?;
            println!("{startup},{drain}");
        }}
    }
    match engine {
        "plain" | "branch" | "frozen" | "hot" | "reuse" | "carry" | "keep" | "move" => {
            let open = || {
                PipelinedRedo::<u64, u64, Postcard>::open_with_layout(
                    dir,
                    1,
                    RedoLimits {
                        keys: 32,
                        bytes: 64 * 1024,
                    },
                    RedoSync::Data,
                    RedoLayout::Fixed,
                )
            };
            let mut db = open()?;
            if std::env::var_os("PC_FROZEN_MAP").is_some() {
                // SAFETY: benchmark owns the private directory exclusively.
                db = unsafe { db.with_frozen_mapping(persist_collections::AccessPattern::Random) };
            }
            if let Ok(mode) = std::env::var("PC_PREFAULT") {
                use persist_collections::FrozenPrefault;
                let bytes = std::env::var("PC_PREFAULT_BYTES")?.parse()?;
                db = db.with_frozen_prefault(match mode.as_str() {
                    "inline" => FrozenPrefault::Inline { bytes },
                    "worker" => FrozenPrefault::Worker { bytes },
                    _ => panic!("unknown prefault mode"),
                });
            }
            if std::env::var_os("PC_INHERIT").is_some() {
                db = db.with_pinned_page_reuse();
            }
            if std::env::var_os("PC_PRIME_SPARE").is_some() {
                db = db.with_fixed_priming();
            }
            db.load_sorted(initial())?;
            let reuse = matches!(engine, "reuse" | "carry" | "keep" | "move");
            if matches!(engine, "carry" | "move") {
                db = db.with_cache_handoff();
            }
            let policy = if matches!(engine, "keep" | "move") {
                CachePolicy::All {
                    pages: 4096,
                    bytes: 4 << 20,
                }
            } else if engine == "plain" {
                CachePolicy::Disabled
            } else {
                CachePolicy::Branches {
                    pages: 4096,
                    bytes: 4 << 20,
                }
            };
            db = db.with_frozen_cache(match engine {
                "frozen" | "carry" | "reuse" | "keep" | "move" => policy,
                "hot" => CachePolicy::All {
                    pages: 4096,
                    bytes: 4 << 20,
                },
                _ => CachePolicy::Disabled,
            });

            measure!(
                db,
                open()?,
                {
                    db.start_preparation()?;
                    db.wait_for_preparation()?;
                },
                k,
                v,
                {
                    db.put(k, v)?;
                },
                {
                    if classify && reuse && db.frozen_stats().is_some() {
                        // Diagnostic replay only. Reacquire the borrowed closure
                        // per point so stats can be read without timing hooks.
                        points!(q, {
                            let before = db.frozen_stats().unwrap();
                            let result = db.lookup_reused(policy)?(&q)?.unwrap();
                            let after = db.frozen_stats().unwrap();
                            labels.push((after.hits - before.hits, after.misses - before.misses));
                            result
                        });
                    } else if reuse {
                        let mut get = db.lookup_reused(policy)?;
                        points!(q, get(&q)?.unwrap());
                    } else {
                        let mut get = db.lookup(policy)?;
                        points!(q, get(&q)?.unwrap());
                    }
                },
                {
                    if let Some(stats) = db.frozen_stats() {
                        probes.push(stats);
                    }
                },
                {
                    assert!(db.checkpoint_prepared()?);
                }
            );
        }
        "redb" => {
            let mut db = <Database as Store>::open(dir, true)?;
            db.write(true, initial())?;
            measure!(
                db,
                <Database as Store>::open(dir, false)?,
                {},
                k,
                v,
                {
                    db.write(false, std::iter::once((k, v)))?;
                },
                {
                    let tx = db.begin_read()?;
                    let table = tx.open_table(TABLE)?;
                    points!(q, table.get_owned(q)?.unwrap().value());
                },
                {},
                {}
            );
        }
        "sqlite" => {
            let mut db = <Connection as Store>::open(dir, true)?;
            assert_eq!(
                db.query_row("PRAGMA journal_mode=WAL", [], |r| r.get::<_, String>(0))?,
                "wal"
            );
            db.write(true, initial())?;
            measure!(
                db,
                <Connection as Store>::open(dir, false)?,
                {},
                k,
                v,
                {
                    db.write(false, std::iter::once((k, v)))?;
                },
                {
                    let tx = db.transaction()?;
                    let mut stmt = tx.prepare_cached("SELECT v FROM items WHERE k=?1")?;
                    points!(
                        q,
                        cast::to_u64(stmt.query_row([cast::to_i64(q)], |r| r.get::<_, i64>(0))?)
                    );
                },
                {},
                {}
            );
        }
        _ => panic!(),
    }
    if classify {
        for (hits, misses) in labels {
            eprintln!("{hits},{misses}");
        }
    }
    if std::env::var_os("PC_POINT_STATS").is_some() {
        for p in probes {
            eprintln!(
                "{},{},{},{},{}",
                p.hits, p.misses, p.evictions, p.pages, p.bytes
            );
        }
    }
    for (i, (w, r)) in batch.into_iter().enumerate() {
        print!("{w},{r}");
        for t in &times[i * width..(i + 1) * width] {
            print!(",{t}");
        }
        println!();
    }
    Ok(())
}
