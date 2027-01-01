//! Synthetic compound postings. No application records or paths.
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
use rusqlite::Connection;
use std::time::Instant;
type Key = (u32, u32, u32, u32, u32);
type Tree = DurableBPlusTree<Key, (), Postcard>;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let dir = tempfile::tempdir()?;
    let mut db = Connection::open(dir.path().join("baseline"))?;
    db.execute_batch("CREATE TABLE p(a INTEGER,b INTEGER,t INTEGER,ts INTEGER,id INTEGER,PRIMARY KEY(a,b,t,ts DESC,id DESC)) WITHOUT ROWID;")?;
    let tx = db.transaction()?;
    let mut rows = Vec::new();
    let mut state = 17u64;
    let mut next = || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        (state >> 32) as u32
    };
    for id in 0..32768u32 {
        let ts = id / 4;
        let pairs = [(next() % 8, next() % 4), (next() % 8, next() % 4)];
        let tags = [next() % 8, next() % 8, next() % 8];
        for (a, b) in pairs {
            for t in tags {
                rows.push(((a, b, t, !ts, !id), ()));
            }
        }
    }
    rows.sort_unstable();
    rows.dedup();
    {
        let mut ins = tx.prepare("INSERT INTO p VALUES(?,?,?,?,?)")?;
        for &((a, b, t, x, y), ()) in &rows {
            ins.execute((a, b, t, !x, !y))?;
        }
    }
    tx.commit()?;
    let mut tree = Tree::open(dir.path().join("tree"), 1)?;
    tree.load_sorted(0, rows)?;
    let mut view = tree.read_session(CachePolicy::All {
        pages: 4096,
        bytes: 16 << 20,
    })?;
    let bounded = std::env::var_os("PC_FACET_LIMIT").is_some();
    println!("round,mode,engine,query,count,ns");
    for round in 0..=8 {
        for q in 0..64 {
            let (a, b, t, u) = (next() % 8, next() % 4, next() % 8, next() % 8);
            let all = q % 2 == 0;
            let op = if all { "INTERSECT" } else { "UNION" };
            let sql = format!(
                "SELECT ts,id FROM p WHERE a=?1 AND b=?2 AND t=?3 {op} SELECT ts,id FROM p WHERE a=?1 AND b=?2 AND t=?4 ORDER BY ts DESC,id DESC"
            );
            let mut stmt = db.prepare_cached(&sql)?;
            let base = if t == u && bounded {
                "SELECT ts,id FROM p WHERE a=?1 AND b=?2 AND t=?3"
            } else {
                sql.trim_end_matches(" ORDER BY ts DESC,id DESC")
            };
            let mut count_stmt = db.prepare_cached(&format!("SELECT count(*) FROM ({base})"))?;
            let mut page_stmt =
                db.prepare_cached(&format!("{base} ORDER BY ts DESC,id DESC LIMIT 32"))?;
            let mut expected = None;
            for j in 0..4 {
                let engines = if bounded {
                    ["sqlite", "limit", "stream", "compact"]
                } else {
                    ["sqlite", "concat", "merge", "stream"]
                };
                let engine = engines[(round + j) % 4];
                let start = Instant::now();
                let mut out = Vec::new();
                let mut streamed = None;
                if engine == "limit" {
                    let args = [a, b, t, u];
                    let params = &args[..if t == u { 3 } else { 4 }];
                    streamed = Some(usize::try_from(
                        count_stmt.query_row(rusqlite::params_from_iter(params), |row| {
                            row.get::<_, i64>(0)
                        })?,
                    )?);
                    let mut cursor = page_stmt.query(rusqlite::params_from_iter(params))?;
                    while let Some(row) = cursor.next()? {
                        out.push((!row.get::<_, u32>(0)?, !row.get::<_, u32>(1)?));
                    }
                } else if engine == "compact" {
                    let mut left = Vec::new();
                    view.try_visit_range(
                        &(a, b, t, 0, 0),
                        &(a, b, t, u32::MAX, u32::MAX),
                        |(_, _, _, x, y), ()| {
                            left.push((x, y));
                            Ok(())
                        },
                    )?;
                    if t == u {
                        out = left;
                    } else {
                        let mut acc = Prefix::new(&left, all);
                        view.try_visit_range(
                            &(a, b, u, 0, 0),
                            &(a, b, u, u32::MAX, u32::MAX),
                            |(_, _, _, x, y), ()| {
                                acc.accept((x, y));
                                Ok(())
                            },
                        )?;
                        let (n, first) = acc.finish();
                        streamed = Some(n);
                        out = first;
                    }
                } else if engine == "sqlite" {
                    let mut cursor = stmt.query((a, b, t, u))?;
                    while let Some(row) = cursor.next()? {
                        out.push((!row.get::<_, u32>(0)?, !row.get::<_, u32>(1)?));
                    }
                } else {
                    let mut fetch = |tag| -> std::io::Result<Vec<_>> {
                        Ok(view
                            .range(&(a, b, tag, 0, 0), &(a, b, tag, u32::MAX, u32::MAX))?
                            .into_iter()
                            .map(|((_, _, _, x, y), ())| (x, y))
                            .collect())
                    };
                    let mut left = fetch(t)?;
                    if engine == "stream" {
                        let mut acc = Prefix::new(&left, all);
                        view.try_visit_range(
                            &(a, b, u, 0, 0),
                            &(a, b, u, u32::MAX, u32::MAX),
                            |(_, _, _, x, y), ()| {
                                acc.accept((x, y));
                                Ok(())
                            },
                        )?;
                        let (n, first) = acc.finish();
                        streamed = Some(n);
                        out = first;
                    } else {
                        let right = fetch(u)?;
                        if engine == "concat" {
                            left.extend(right);
                            left.sort_unstable();
                            if all {
                                out.extend(left.windows(2).filter(|w| w[0] == w[1]).map(|w| w[0]));
                            } else {
                                left.dedup();
                                out = left;
                            }
                        } else {
                            let (mut l, mut r) = (0, 0);
                            while l < left.len() && r < right.len() {
                                match left[l].cmp(&right[r]) {
                                    std::cmp::Ordering::Equal => {
                                        out.push(left[l]);
                                        l += 1;
                                        r += 1;
                                    }
                                    std::cmp::Ordering::Less => {
                                        if !all {
                                            out.push(left[l]);
                                        }
                                        l += 1;
                                    }
                                    std::cmp::Ordering::Greater => {
                                        if !all {
                                            out.push(right[r]);
                                        }
                                        r += 1;
                                    }
                                }
                            }
                            if !all {
                                out.extend_from_slice(&left[l..]);
                                out.extend_from_slice(&right[r..]);
                            }
                        }
                    }
                }
                let count = streamed.unwrap_or(out.len());
                out.truncate(32);
                let elapsed = start.elapsed().as_nanos();
                if let Some(ref prev) = expected {
                    assert_eq!(prev, &(count, out));
                } else {
                    expected = Some((count, out));
                }
                println!(
                    "{round},{},{engine},{q},{count},{elapsed}",
                    if all { "all" } else { "any" }
                );
            }
        }
    }
    Ok(())
}

type Rank = (u32, u32);
struct Prefix<'a> {
    rest: &'a [Rank],
    all: bool,
    count: usize,
    first: Vec<Rank>,
}
impl<'a> Prefix<'a> {
    fn new(rest: &'a [Rank], all: bool) -> Self {
        Self {
            rest,
            all,
            count: 0,
            first: Vec::with_capacity(32),
        }
    }
    fn emit(&mut self, x: Rank) {
        self.count += 1;
        if self.first.len() < 32 {
            self.first.push(x);
        }
    }
    fn accept(&mut self, right: Rank) {
        while let Some((&x, xs)) = self.rest.split_first() {
            if x > right {
                break;
            }
            self.rest = xs;
            if x == right {
                self.emit(x);
                return;
            }
            if !self.all {
                self.emit(x);
            }
        }
        if !self.all {
            self.emit(right);
        }
    }
    fn finish(mut self) -> (usize, Vec<Rank>) {
        if !self.all {
            self.count += self.rest.len();
            self.first
                .extend(self.rest.iter().take(32 - self.first.len()));
        }
        (self.count, self.first)
    }
}

#[test]
fn exhaustive_postings() {
    let set = |mask: u32| {
        (0..6)
            .filter(|i| mask & (1 << i) != 0)
            .map(|i| (i / 2, i))
            .collect::<Vec<Rank>>()
    };
    for l in 0..64 {
        for r in 0..64 {
            for all in [true, false] {
                let left = set(l);
                let mut p = Prefix::new(&left, all);
                for x in set(r) {
                    p.accept(x)
                }
                let expected = set(if all { l & r } else { l | r });
                assert_eq!(p.finish(), (expected.len(), expected));
            }
        }
    }
    let rows: Vec<_> = (0..100).map(|i| (i, i)).collect();
    let mut p = Prefix::new(&rows, false);
    p.accept((10, 10));
    assert_eq!(p.finish(), (100, rows[..32].to_vec()));
}
