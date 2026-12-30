//! Aligned binary replacements. Each put must return before the next starts.
use persist_collections::{
    BinaryValue, CachePolicy, DurableBPlusTree, PipelinedRedo, Postcard, RedoLayout, RedoLimits,
    RedoSync, RedoTree,
};
use std::{
    io::{self, Read, Write},
    path::Path,
    time::Instant,
};
type Tree = DurableBPlusTree<u64, BinaryValue, Postcard>;
type Log = RedoTree<u64, BinaryValue, Postcard>;
enum Storage {
    Cow(Box<Tree>),
    Logged(Box<Log>),
    Pipeline(Box<PipelinedRedo<u64, BinaryValue, Postcard>>),
}
impl Storage {
    fn open(plan: &str, dir: &Path, size: usize) -> io::Result<Self> {
        Ok(match plan {
            "cow" => Self::Cow(Box::new(Tree::open(dir, 1)?)),
            "leaf" => Self::Cow(Box::new(
                Tree::open(dir, 1)?.with_predicted_leaf_budget(size.try_into().unwrap()),
            )),
            "append" | "fixed" | "dense" | "atomic" | "prefix" => {
                Self::Pipeline(Box::new(PipelinedRedo::open_with_layout(
                    dir,
                    1,
                    RedoLimits {
                        keys: 256,
                        bytes: 1 << 20,
                    },
                    RedoSync::Data,
                    if plan != "append" {
                        RedoLayout::Fixed
                    } else {
                        RedoLayout::Append
                    },
                )?))
            }
            "redo" => Self::Logged(Box::new(Log::open(dir, 1)?)),
            "bounded" => Self::Logged(Box::new(Log::open_bounded(
                dir,
                1,
                RedoLimits {
                    keys: 32,
                    bytes: u64::MAX,
                },
            )?)),
            _ => panic!("unsupported policy"),
        })
    }
    fn seed(&mut self, buf: &[u8], size: usize) -> io::Result<()> {
        let rows = buf
            .chunks_exact(size)
            .enumerate()
            .map(|(i, b)| (i as u64, BinaryValue(b.to_vec())));
        match self {
            Self::Cow(t) => {
                t.load_sorted(0, rows)?;
            }
            Self::Logged(t) => t.load_sorted(rows)?,
            Self::Pipeline(t) => t.load_sorted(rows)?,
        }
        Ok(())
    }
    fn put(&mut self, k: u64, data: &[u8]) -> io::Result<()> {
        let value = BinaryValue(data.to_vec());
        match self {
            Self::Cow(t) => {
                let mut tx = t.begin_write();
                tx.put(k, value);
                tx.commit()?;
            }
            Self::Logged(t) => t.put(k, value)?,
            Self::Pipeline(t) => t.put(k, value)?,
        }
        Ok(())
    }
    fn read_all(&self, last: u64) -> io::Result<Vec<(u64, BinaryValue)>> {
        match self {
            Self::Cow(t) => t.range(&0, &last),
            Self::Logged(t) => t.read_session(CachePolicy::Disabled)?.range(&0, &last),
            Self::Pipeline(t) => t.read_session(CachePolicy::Disabled)?.range(&0, &last),
        }
    }
}
fn counters() -> io::Result<(u64, u64)> {
    let data = std::fs::read_to_string("/proc/self/io")?;
    let get = |name: &str| {
        data.lines()
            .find_map(|l| l.strip_prefix(name))
            .unwrap()
            .trim()
            .parse::<u64>()
            .unwrap()
    };
    Ok((get("wchar:"), get("write_bytes:")))
}
fn main() -> io::Result<()> {
    let args: Vec<_> = std::env::args().collect();
    let size: usize = args[3].parse().unwrap();
    let total: usize = args[4].parse().unwrap();
    let stop: usize = args[5].parse().unwrap();
    assert!(size > 0 && total > 0 && total.is_multiple_of(size));
    let mut buf = Vec::new();
    io::stdin().read_to_end(&mut buf)?;
    let mut db = Storage::open(&args[1], Path::new(&args[2]), size)?;
    if buf.is_empty() {
        let mut out = io::stdout().lock();
        let all = db.read_all((total / size - 1) as u64)?;
        assert_eq!(all.len(), total / size);
        for (i, (k, v)) in all.into_iter().enumerate() {
            assert_eq!(i as u64, k);
            assert_eq!(v.0.len(), size);
            out.write_all(&v.0)?;
        }
        return Ok(());
    }
    let width: usize = args.get(7).map_or(1, |v| v.parse().unwrap());
    let patch = size.checked_mul(width).unwrap();
    assert!(width > 0 && patch <= total && (buf.len() - total).is_multiple_of(8 + patch));
    db.seed(&buf[..total], size)?;
    let mut times = Vec::new();
    let before = counters()?;
    let period: usize = args.get(6).map_or(usize::MAX, |s| s.parse().unwrap());
    let mut prime = 0;
    let mut drain = 0;
    let mut updates = buf[total..].chunks_exact(8 + patch).peekable();
    while let Some(row) = updates.next() {
        if times.len().is_multiple_of(period)
            && matches!(args[1].as_str(), "dense" | "atomic" | "prefix")
        {
            let Storage::Pipeline(tree) = &mut db else {
                unreachable!()
            };
            let t = Instant::now();
            if args[1] == "prefix" {
                // Predict payload bytes alone, deliberately excluding framing.
                let estimate = period.min(updates.len() + 1).checked_mul(size).unwrap();
                tree.prime_fixed_prefix(estimate as u64, &mut vec![0; size])?;
            } else {
                tree.prime_empty_fixed(&mut vec![0; size])?;
            }
            prime += t.elapsed().as_nanos();
        }
        let key = u64::from_le_bytes(row[..8].try_into().unwrap());
        let t = Instant::now();
        if width == 1 && args[1] != "atomic" {
            db.put(key, &row[8..])?;
        } else {
            let Storage::Pipeline(tree) = &mut db else {
                panic!("group benchmark requires pipeline")
            };
            let group = row[8..]
                .chunks_exact(size)
                .enumerate()
                .map(|(i, bytes)| (key + i as u64, BinaryValue(bytes.to_vec())))
                .collect();
            if args[1] == "atomic" {
                tree.put_atomic(group)?;
            } else {
                tree.put_group(group)?;
            }
        }
        times.push(t.elapsed().as_nanos());
        if stop == times.len() {
            std::process::exit(73);
        }
        if times.len().is_multiple_of(period) || updates.peek().is_none() {
            let t = Instant::now();
            match &mut db {
                Storage::Pipeline(tree) => tree.checkpoint()?,
                Storage::Logged(tree) => tree.checkpoint()?,
                Storage::Cow(_) => continue,
            }
            drain += t.elapsed().as_nanos();
        }
    }
    let after = counters()?;
    println!(
        "{drain},{},{},{prime}",
        after.0 - before.0,
        after.1 - before.1
    );
    for ns in times {
        println!("{ns}");
    }
    Ok(())
}
