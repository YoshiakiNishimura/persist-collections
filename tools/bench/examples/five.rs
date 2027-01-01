use persist_bench::cast;
#[cfg(target_os = "linux")]
#[path = "five/points.rs"]
mod points;
// See src/bin/five_native for the LMDB and RocksDB adapters.
#[path = "five/pinned.rs"]
mod pinned;
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
use redb::{Database, Durability, ReadableDatabase, TableDefinition};
use rusqlite::Connection;
use std::{path::Path, time::Instant};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Tree = DurableBPlusTree<u64, u64, Postcard>;
const TABLE: TableDefinition<u64, u64> = TableDefinition::new("items");
fn key(i: u64) -> u64 {
    (i * 7919 + 17) % 100_000
}
fn checks(updated: bool) -> impl Iterator<Item = (u64, u64)> {
    (0..if updated { 100_000 } else { 10000 })
        .map(move |i| (key(i), key(i) * 31 + 7 + u64::from(updated && i < 1024)))
}
fn ranges(mut scan: impl FnMut(u64, u64, &mut Vec<(u64, u64)>) -> Result<()>) -> Result<()> {
    let mut rows = Vec::with_capacity(1000);
    let mut times = Vec::with_capacity(100);
    for i in 0..200 {
        let lo = key(i % 100) % 99001;
        rows.clear();
        let t = Instant::now();
        scan(lo, lo + 999, &mut rows)?;
        let ns = t.elapsed().as_nanos();
        assert!(
            rows.iter()
                .copied()
                .eq((lo..lo + 1000).map(|k| (k, k * 31 + 7)))
        );
        if i >= 100 {
            times.push(ns);
        }
    }
    times.sort_unstable();
    println!("{},{},{}", times.iter().sum::<u128>(), times[49], times[98]);
    Ok(())
}
trait Store: Sized {
    fn drain(&mut self) -> Result<()> {
        Ok(())
    }

    fn open(dir: &Path, create: bool) -> Result<Self>;
    fn write(&mut self, load: bool, rows: impl Iterator<Item = (u64, u64)>) -> Result<()>;
    fn probe(&mut self, rows: impl Iterator<Item = (u64, u64)>) -> Result<u128>;
    fn ranges(&mut self) -> Result<()>;
}
#[cfg(target_os = "linux")]
impl Store for persist_collections::RedoTree<u64, u64, Postcard> {
    fn open(dir: &Path, _: bool) -> Result<Self> {
        if let Ok(keys) = std::env::var("PC_REDO_KEYS") {
            let db = Self::open_with_sync(
                dir,
                1,
                persist_collections::RedoLimits {
                    keys: keys.parse()?,
                    bytes: 64 * 1024, // 64 KiB workload cap retained from section 272
                },
                if std::env::var_os("PC_SYNC_WRITE").is_some() {
                    persist_collections::RedoSync::FileOnWrite
                } else {
                    persist_collections::RedoSync::Data
                },
            )?;
            return Ok(if let Ok(n) = std::env::var("PC_CHECKPOINT_BUFFER") {
                db.with_checkpoint_buffer(n.parse()?)
            } else {
                db
            });
        }
        Ok(Self::open(dir, 1)?)
    }
    fn drain(&mut self) -> Result<()> {
        self.checkpoint()?;
        assert_eq!(self.pending_usage()?, (0, 0));
        Ok(())
    }
    fn ranges(&mut self) -> Result<()> {
        Err("redo benchmark requires mixed mode".into())
    }
    fn write(&mut self, load: bool, mut rows: impl Iterator<Item = (u64, u64)>) -> Result<()> {
        if load {
            self.load_sorted(rows)?;
            if std::env::var_os("PC_MAP_BASE").is_some() {
                // SAFETY: the mixed-groups driver owns this private temporary store,
                // and no writer directly touches its private base.
                unsafe {
                    self.map_lookup(
                        CachePolicy::Branches {
                            pages: 4096,
                            bytes: 4 << 20,
                        },
                        persist_collections::AccessPattern::Normal,
                    )?;
                }
            }
        } else {
            if rows.size_hint().0 > 1 {
                return Ok(self.put_group(rows.collect())?);
            }
            let (k, v) = rows.next().unwrap();
            assert!(rows.next().is_none());
            self.put(k, v)?;
        }
        Ok(())
    }
    fn probe(&mut self, rows: impl Iterator<Item = (u64, u64)>) -> Result<u128> {
        let policy = CachePolicy::Branches {
            pages: 4096,
            bytes: 4 << 20,
        };
        if std::env::var_os("PC_RETAIN").is_some() {
            let mut get = self.lookup_reused(policy)?;
            let t = Instant::now();
            for (k, v) in rows {
                assert_eq!(get(&k)?, Some(v));
            }
            return Ok(t.elapsed().as_nanos());
        }
        let mut get = self.lookup(policy)?;
        let t = Instant::now();
        for (k, v) in rows {
            assert_eq!(get(&k)?, Some(v));
        }
        Ok(t.elapsed().as_nanos())
    }
}
#[cfg(target_os = "linux")]
impl Store for persist_collections::PipelinedRedo<u64, u64, Postcard> {
    fn open(dir: &Path, _: bool) -> Result<Self> {
        if let Ok(keys) = std::env::var("PC_REDO_KEYS") {
            let db = Self::open(
                dir,
                1,
                persist_collections::RedoLimits {
                    keys: keys.parse()?,
                    bytes: 64 * 1024, // 64 KiB workload cap retained from section 272
                },
            )?;
            return Ok(if std::env::var_os("PC_PREPARE").is_some() {
                db.with_preparation()
            } else {
                db
            });
        }
        Err("set PC_REDO_KEYS".into())
    }
    fn drain(&mut self) -> Result<()> {
        self.checkpoint()?;

        Ok(())
    }
    fn ranges(&mut self) -> Result<()> {
        Err("redo benchmark requires mixed mode".into())
    }
    fn write(&mut self, load: bool, mut rows: impl Iterator<Item = (u64, u64)>) -> Result<()> {
        if load {
            self.load_sorted(rows)?;
        } else {
            if rows.size_hint().0 > 1 {
                return Ok(self.put_group(rows.collect())?);
            }
            let (k, v) = rows.next().unwrap();
            assert!(rows.next().is_none());
            self.put(k, v)?;
        }
        Ok(())
    }
    fn probe(&mut self, rows: impl Iterator<Item = (u64, u64)>) -> Result<u128> {
        let mut get = self.lookup(CachePolicy::Branches {
            pages: 4096,
            bytes: 4 << 20,
        })?;
        let t = Instant::now();
        for (k, v) in rows {
            assert_eq!(get(&k)?, Some(v));
        }
        Ok(t.elapsed().as_nanos())
    }
}
impl Store for Tree {
    fn ranges(&mut self) -> Result<()> {
        let cached = std::env::var_os("PC_SCAN_CACHE").is_some();
        let mut session = self.read_session(if cached {
            CachePolicy::Branches {
                pages: 4096,
                bytes: 4 << 20,
            }
        } else {
            CachePolicy::Disabled
        })?;
        let mut buf = persist_collections::ScanBuffers::dual(16384, 16384)?;
        ranges(|lo, hi, out| {
            let emit = |k, v| {
                out.push((k, v));
                Ok(())
            };
            if cached {
                session.try_visit_range_cached(&lo, &hi, &mut buf, emit)?;
            } else {
                session.try_visit_range_buffered(&lo, &hi, &mut buf, emit)?;
            }
            Ok(())
        })
    }

    fn open(dir: &Path, _: bool) -> Result<Self> {
        let tree = Tree::open(dir, 1)?;
        #[cfg(target_os = "linux")]
        if std::env::var_os("PC_ANCHOR_DATA").is_some() {
            return Ok(tree.with_anchor_sync(persist_collections::AnchorSync::Data));
        }
        Ok(tree)
    }
    fn write(&mut self, load: bool, rows: impl Iterator<Item = (u64, u64)>) -> Result<()> {
        if load {
            self.load_sorted(0, rows)?;
        } else {
            let mut tx = self.begin_write();
            for (k, v) in rows {
                tx.put(k, v);
            }
            tx.commit()?;
        }
        Ok(())
    }
    fn probe(&mut self, rows: impl Iterator<Item = (u64, u64)>) -> Result<u128> {
        let mut session = self.read_session(CachePolicy::Branches {
            pages: 4096,
            bytes: 4 << 20,
        })?;
        let t = Instant::now();
        for (k, v) in rows {
            assert_eq!(session.get(&k)?, Some(v));
        }
        Ok(t.elapsed().as_nanos())
    }
}
impl Store for Connection {
    fn ranges(&mut self) -> Result<()> {
        let tx = self.transaction()?;
        let mut q = tx.prepare("SELECT k,v FROM items WHERE k BETWEEN ?1 AND ?2 ORDER BY k")?;
        ranges(|lo, hi, out| {
            let mut r = q.query((cast::to_i64(lo), cast::to_i64(hi)))?;
            while let Some(row) = r.next()? {
                out.push((
                    cast::to_u64(row.get::<_, i64>(0)?),
                    cast::to_u64(row.get::<_, i64>(1)?),
                ));
            }
            Ok(())
        })
    }

    fn open(dir: &Path, create: bool) -> Result<Self> {
        let db = Connection::open(dir.join("data"))?;
        db.execute_batch("PRAGMA journal_mode=DELETE; PRAGMA synchronous=FULL;")?;
        if create {
            db.execute_batch("CREATE TABLE items(k INTEGER PRIMARY KEY,v INTEGER NOT NULL)")?;
        }
        Ok(db)
    }
    fn write(&mut self, _: bool, rows: impl Iterator<Item = (u64, u64)>) -> Result<()> {
        let tx = self.transaction()?;
        {
            let mut stmt = tx.prepare_cached(
                "INSERT INTO items VALUES(?1,?2) ON CONFLICT(k) DO UPDATE SET v=excluded.v",
            )?;
            for (k, v) in rows {
                stmt.execute((cast::to_i64(k), cast::to_i64(v)))?;
            }
        }
        tx.commit()?;
        Ok(())
    }
    fn probe(&mut self, rows: impl Iterator<Item = (u64, u64)>) -> Result<u128> {
        let tx = self.transaction()?;
        let mut stmt = tx.prepare("SELECT v FROM items WHERE k=?1")?;
        let t = Instant::now();
        for (k, v) in rows {
            assert_eq!(
                stmt.query_row([cast::to_i64(k)], |r| r.get::<_, i64>(0))?,
                cast::to_i64(v)
            );
        }
        Ok(t.elapsed().as_nanos())
    }
}
impl Store for Database {
    fn ranges(&mut self) -> Result<()> {
        use redb::ReadableTable;
        let tx = self.begin_read()?;
        let table = tx.open_table(TABLE)?;
        ranges(|lo, hi, out| {
            for pair in table.range(lo..=hi)? {
                let (k, v) = pair?;
                out.push((k.value(), v.value()));
            }
            Ok(())
        })
    }

    fn open(dir: &Path, create: bool) -> Result<Self> {
        let path = dir.join("data");
        if !create {
            return Ok(Database::open(path)?);
        }
        let mut db = Database::create(path)?;
        db.write(false, std::iter::empty())?;
        Ok(db)
    }
    fn write(&mut self, _: bool, rows: impl Iterator<Item = (u64, u64)>) -> Result<()> {
        let mut tx = self.begin_write()?;
        tx.set_durability(Durability::Immediate)?;
        {
            let mut table = tx.open_table(TABLE)?;
            for (k, v) in rows {
                table.insert(k, v)?;
            }
        }
        tx.commit()?;
        Ok(())
    }
    fn probe(&mut self, rows: impl Iterator<Item = (u64, u64)>) -> Result<u128> {
        let tx = self.begin_read()?;
        let table = tx.open_table(TABLE)?;
        let t = Instant::now();
        for (k, v) in rows {
            assert_eq!(table.get_owned(k)?.unwrap().value(), v);
        }
        Ok(t.elapsed().as_nanos())
    }
}
fn run<S: Store>(dir: &Path, width: usize) -> Result<()> {
    let mode = std::env::args().nth(4);
    let (stride, offset) = match mode.as_deref() {
        None => (1, 0),
        Some("insert") if matches!(width, 1 | 128) => (2, 1),
        Some("overwrite") if width == 1 => (2, 0),
        _ => panic!("invalid point workload"),
    };
    let mut db = S::open(dir, true)?;
    let t = Instant::now();
    db.write(true, (0..100_000).map(|k| (stride * k, k * 31 + 7)))?;
    if width == 0 {
        return db.ranges();
    }
    let load = t.elapsed().as_nanos();
    let t = Instant::now();
    db.probe(checks(false).map(|(k, v)| (stride * k, v)))?;
    let read = t.elapsed().as_nanos();
    if width == 9 {
        let sustained = std::env::var_os("PC_REDO_KEYS").is_some();
        let mut writes = Vec::with_capacity(1024);
        let mut views = 0;
        let mut reads = 0;
        let start = Instant::now();
        for i in 0..1024 {
            let k = key(i);
            let t = Instant::now();
            db.write(false, std::iter::once((k, k * 31 + 8)))?;
            writes.push(t.elapsed().as_nanos());
            let t = Instant::now();
            reads += db.probe((0..9).map(|j| {
                let n = (i + j * 12347) % 100_000;
                (key(n), key(n) * 31 + 7 + u64::from(n <= i))
            }))?;
            views += t.elapsed().as_nanos();
        }
        let finish = Instant::now();
        if sustained {
            db.drain()?;
        }
        let drain = finish.elapsed().as_nanos();
        let total = start.elapsed().as_nanos();
        drop(db);
        let t = Instant::now();
        let mut reopened = S::open(dir, false)?;
        let open = t.elapsed().as_nanos();
        reopened.probe(checks(true))?;
        if std::env::var_os("PC_PHASE").is_some() {
            assert_eq!(std::env::var("PC_REDO_KEYS")?, "64");
            // In this trace all keys are distinct. The first put after a
            // full 64-key segment rotates before appending the new frame.
            let mut rotation: Vec<_> = writes.iter().skip(64).step_by(64).copied().collect();
            assert_eq!(rotation.len(), 15);
            rotation.sort_unstable();
            print!(
                "{},{},{},",
                rotation[7],
                rotation[14],
                rotation.iter().sum::<u128>()
            );
        }
        writes.sort_unstable();
        if sustained {
            print!("{drain},{open},{},", writes[1023]);
        }
        println!(
            "{total},{},{reads},{},{},{}",
            views - reads,
            writes.iter().sum::<u128>(),
            writes[511],
            writes[1013]
        );
        return Ok(());
    }
    let detail = std::env::var_os("PC_INSERT_DETAIL").is_some();
    let count = if detail && mode.as_deref() == Some("insert") {
        std::env::var("PC_INSERT_COUNT").map_or(Ok(1024), |x| x.parse::<usize>())?
    } else {
        1024
    };
    assert!((1..=1024).contains(&count) && count.is_multiple_of(width));
    let ratio = std::env::var("PC_GROUP_READS").map_or(Ok(0), |v| v.parse::<u64>())?;
    assert!(ratio == 0 || (detail && width == 128 && matches!(ratio, 1 | 9)));
    let mut lookups = Vec::with_capacity(count / width);
    let mut times = Vec::with_capacity(count / width);
    eprintln!("BEGIN-UPDATES");
    let wall = Instant::now();
    for start in (0..count as u64).step_by(width) {
        let t = Instant::now();
        db.write(
            false,
            (start..start + width as u64).map(|i| (stride * key(i) + offset, key(i) * 31 + 8)),
        )?;
        times.push(t.elapsed().as_nanos());
        if ratio > 0 {
            let timer = Instant::now();
            db.probe((start..start + width as u64).flat_map(|i| {
                (0..ratio).map(move |j| {
                    if j == 0 {
                        (2 * key(i) + 1, key(i) * 31 + 8)
                    } else {
                        let k = key(i + j * 12347);
                        (2 * k, k * 31 + 7)
                    }
                })
            }))?;
            lookups.push(timer.elapsed().as_nanos());
        }
    }
    let finish = Instant::now();
    if detail {
        db.drain()?;
    }
    let drain_ns = finish.elapsed().as_nanos();
    let elapsed_ns = wall.elapsed().as_nanos();
    eprintln!("END-UPDATES");
    drop(db);
    let original = (0..100_000).map(|i| {
        (
            stride * key(i),
            key(i) * 31 + 7 + u64::from(offset == 0 && i < 1024),
        )
    });
    let inserted = (0..count as u64 * offset).map(|i| (stride * key(i) + 1, key(i) * 31 + 8));
    let t = Instant::now();
    let mut reopened = S::open(dir, false)?;
    let open_ns = t.elapsed().as_nanos();
    reopened.probe(original.chain(inserted))?;
    if detail {
        println!("{elapsed_ns},{drain_ns},{open_ns}");
        for ns in times.into_iter().chain(lookups) {
            println!("{ns}");
        }
        return Ok(());
    }
    times.sort_unstable();
    let n = times.len();
    println!(
        "{load},{read},{},{},{}",
        times.iter().sum::<u128>(),
        times[(n - 1) / 2],
        times[(n * 99 - 1) / 100]
    );
    Ok(())
}
fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().collect();
    let dir = Path::new(&args[2]);
    let width = args[3].parse()?;
    #[cfg(target_os = "linux")]
    if args.get(4).is_some_and(|m| m == "points") {
        return points::run(dir, &args[1], width);
    }
    if args.get(4).is_some_and(|m| m == "pinned") {
        return pinned::run(dir, &args[1], width as u64);
    }
    assert!(matches!(width, 9 | 0 | 1 | 128));
    match args[1].as_str() {
        #[cfg(target_os = "linux")]
        "pipeline" if matches!(width, 9 | 128) => {
            run::<persist_collections::PipelinedRedo<u64, u64, Postcard>>(dir, width)
        }
        #[cfg(target_os = "linux")]
        "redo" if matches!(width, 1 | 9 | 128) => {
            run::<persist_collections::RedoTree<u64, u64, Postcard>>(dir, width)
        }
        "pc" => run::<Tree>(dir, width),
        "sqlite" => run::<Connection>(dir, width),
        "redb" => run::<Database>(dir, width),
        _ => panic!("unknown engine"),
    }
}
