//! Where the time of a decoded-page cache miss goes, from an instrumented
//! private build of the `five` example. Run from `tools/bench` on Linux with
//! `TMPDIR` on a native filesystem and `CARGO_TARGET_DIR` naming a separate
//! directory. Every batch's miss count is checked against the archived
//! uninstrumented run, so the timers are known not to change cache routing.
use super::{
    Entry,
    checked::{int, ints, require},
    csv,
    instrumented::{self, ROTATION_KEYS, locate, written},
    usage,
};
use crate::{
    process::{Environment, Trial, scratch, scratch_root},
    schedule::alternated,
    table::Table,
    workload::{mixed_keys, payload},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    io,
    path::Path,
    time::Duration,
};

pub const ENTRY: Entry = Entry {
    name: "miss-profile",
    usage: "<output.csv>",
    run,
};

const HEADER: &str = "round,width,plan,epoch,age,point,misses,load_ns,route_ns,admit_ns,total_ns";
/// Seeds of the mixed trace; the round column is the seed plus one.
const SEEDS: u64 = 12;
/// Reads per write in the archived cache comparison.
const WIDTHS: [usize; 2] = [19, 99];
/// A fresh cache per epoch against one that inherits the previous epoch's
/// pages under a new tag.
const PLANS: [&str; 2] = ["fresh", "retag"];
/// The uninstrumented run whose per-batch miss counts must be reproduced,
/// relative to `tools/bench`. Its `inherit` plan has no counterpart here.
const REFERENCE: &str = "measurements/cache384.csv";
/// Epochs before this one warm the cache and are not recorded.
const FIRST_RECORDED_EPOCH: u64 = 2;
/// Fields in front of the per-point times on a step line of `five points`.
const STEP_PREFIX: usize = 2;
/// A trace runs for well under a second; two minutes ends a hung writer.
const TRACE_LIMIT: Duration = Duration::from_secs(120);
const LIBRARY: &str = "src/lib.rs";
const SESSION: &str = "src/durable_bplus_tree/session.rs";
const POINTS: &str = "tools/bench/examples/five/points.rs";

/// Appended to the library root: per-thread totals of misses and of the
/// three stage times, read and reset by the example after each lookup.
const CELL: &str = "
std::thread_local! {
    pub static MISS_TIMES: std::cell::Cell<[u64;4]> = const {std::cell::Cell::new([0;4])};
}
";

/// The read-session source with timers in the uncached descent: until the
/// page bytes are loaded, until the page is decoded and routed, and until it
/// is admitted to the cache.
pub fn time_descent(source: &str) -> io::Result<String> {
    let start = locate(source, "    fn descend_decoded", 0)?;
    let end = locate(source, "levels = levels.saturating_sub", start)?;
    let fragment = &source[start..end];
    let decodes = fragment.matches("decode(current, bytes)").count();
    require(decodes == 1, || {
        format!("the descent decodes in {decodes} places, expected one")
    })?;
    let fragment = fragment
        .replace(
            "let (decoded, size) =",
            "let zero=std::time::Instant::now();
                let mut loaded=0;
                let (decoded, size) =",
        )
        .replace(
            "decode(current, bytes)",
            "loaded=zero.elapsed().as_nanos() as u64; decode(current, bytes)",
        )
        .replace(
            "if eligible {\n                    self.pool.admit",
            "let routed=zero.elapsed().as_nanos() as u64;
                if eligible {
                    self.pool.admit",
        )
        .replace(
            "                match step {",
            "                let stored=zero.elapsed().as_nanos() as u64;
                let [n,a,b,c]=crate::MISS_TIMES.get();
                crate::MISS_TIMES.set([n+1,a+loaded,b+routed-loaded,c+stored-routed]);
                match step {",
        );
    require(
        fragment.matches("MISS_TIMES.set").count() == 1
            && fragment.matches("let routed=").count() == 1,
        || "the descent no longer has one admission and one step".to_owned(),
    )?;
    Ok(format!("{}{fragment}{}", &source[..start], &source[end..]))
}

/// The point-read example printing one timer line per lookup on stderr.
pub fn report_lookups(source: &str) -> String {
    source
        .replace(
            "let mut probes =",
            "let mut marks=Vec::with_capacity(STEPS*width); let mut probes =",
        )
        .replace(
            "let t=Instant::now();",
            "persist_collections::MISS_TIMES.take();let t=Instant::now();",
        )
        .replace(
            "answers[i*width+j]=result;",
            "marks.push(persist_collections::MISS_TIMES.take());answers[i*width+j]=result;",
        )
        .replace(
            "    if classify {",
            "    for [n,a,b,c] in marks {eprintln!(\"{n},{a},{b},{c}\");}\n    if classify {",
        )
}

/// One trace: seed, width and plan. Width order alternates by seed and plan
/// order by pair of seeds, so neither is tied to a position.
pub fn schedule() -> Vec<(u64, usize, &'static str)> {
    (0..SEEDS)
        .flat_map(|seed| {
            alternated(WIDTHS, seed % 2 == 1)
                .into_iter()
                .flat_map(move |width| {
                    alternated(PLANS, (seed / 2) % 2 == 1).map(|plan| (seed, width, plan))
                })
        })
        .collect()
}

/// Batch identity in the reference run: plan, round, width, epoch, age.
pub type Batch = (String, u64, usize, u64, u64);

/// Miss counts of the reference run by batch.
pub fn reference(table: &Table) -> BTreeMap<Batch, i128> {
    table
        .rows()
        .filter(|row| row.get("plan") != "inherit")
        .map(|row| {
            let batch = (
                row.get("plan").to_owned(),
                row.int("round") as u64,
                row.int("width") as usize,
                row.int("epoch") as u64,
                row.int("age") as u64,
            );
            (batch, i128::from(row.int("misses")))
        })
        .collect()
}

/// Rows of one trace after the round, width and plan columns: one per
/// lookup that missed in a recorded epoch. `steps` are the example's step
/// lines and `marks` its timer lines, one per lookup in order. Each recorded
/// batch is removed from `expected` after its miss total has been matched.
pub fn rows(
    trace: &[u64],
    (seed, width, plan): (u64, usize, &str),
    steps: &[&str],
    marks: &[&str],
    expected: &mut BTreeMap<Batch, i128>,
) -> io::Result<Vec<Vec<String>>> {
    let mut marks = marks.iter();
    let mut pending = BTreeSet::new();
    let (mut epoch, mut age) = (0u64, 0u64);
    let mut out = Vec::new();
    for (step, key) in (1..).zip(written(trace, width)) {
        if pending.len() == ROTATION_KEYS && !pending.contains(&key) {
            epoch += 1;
            pending.clear();
            age = 0;
        }
        age += 1;
        pending.insert(key);
        let line: &str = steps
            .get(step)
            .ok_or_else(|| io::Error::other(format!("no output line for step {step}")))?;
        let mut count = 0;
        for (point, total) in line.split(',').skip(STEP_PREFIX).enumerate() {
            let mark = marks
                .next()
                .ok_or_else(|| io::Error::other(format!("no timer line in step {step}")))?;
            let &[misses, load, route, admit] = ints(mark)?.as_slice() else {
                return Err(io::Error::other(format!("malformed timer line {mark:?}")));
            };
            if epoch < FIRST_RECORDED_EPOCH || misses == 0 {
                continue;
            }
            // Point 0 reads the key just written, which the redo overlay
            // answers without a page.
            require(point != 0 && load + route + admit <= int(total)?, || {
                format!("step {step} point {point}: stages {mark:?} against {total} ns")
            })?;
            out.push(vec![
                epoch.to_string(),
                age.to_string(),
                point.to_string(),
                misses.to_string(),
                load.to_string(),
                route.to_string(),
                admit.to_string(),
                total.to_owned(),
            ]);
            count += misses;
        }
        if epoch >= FIRST_RECORDED_EPOCH {
            let batch = (plan.to_owned(), seed + 1, width, epoch, age);
            let known = expected.remove(&batch);
            require(known == Some(count), || {
                format!("batch {batch:?} missed {count} times, the reference has {known:?}")
            })?;
        }
    }
    require(marks.next().is_none(), || {
        "more timer lines than lookups".to_owned()
    })?;
    Ok(out)
}

fn run(args: &[String]) -> io::Result<()> {
    let [output] = args else {
        return Err(usage(&ENTRY));
    };
    let root = scratch_root()?;
    let work = scratch(&root)?;
    instrumented::copy(work.path())?;
    instrumented::rewrite(&work.path().join(LIBRARY), |source| {
        Ok(format!("{source}{CELL}"))
    })?;
    instrumented::rewrite(&work.path().join(SESSION), time_descent)?;
    instrumented::rewrite(&work.path().join(POINTS), |source| {
        Ok(report_lookups(source))
    })?;
    let binary = instrumented::build(work.path())?;
    let fresh = Environment::without_switches().with("PC_PRIME_SPARE", "1");
    let retag = fresh.clone().with("PC_INHERIT", "1");
    let mut expected = reference(&Table::read(REFERENCE)?);
    let mut out = csv(Path::new(output), HEADER)?;
    for (seed, width, plan) in schedule() {
        let trace = mixed_keys(seed, width);
        let finished = {
            let dir = scratch(&root)?;
            Trial::new(&binary)
                .arg("move")
                .arg(dir.path())
                .args([&width.to_string(), "points"])
                .env(if plan == "fresh" { &fresh } else { &retag })
                .input(payload(&trace))
                .limit(TRACE_LIMIT)
                .check()?
        };
        let marks: Vec<&str> = finished.stderr.lines().collect();
        let found = rows(
            &trace,
            (seed, width, plan),
            &finished.lines(),
            &marks,
            &mut expected,
        )?;
        for row in found {
            let mut fields = vec![(seed + 1).to_string(), width.to_string(), plan.to_owned()];
            fields.extend(row);
            out.row(&fields)?;
        }
    }
    out.flush()?;
    require(expected.is_empty(), || {
        format!("{} reference batches were not reproduced", expected.len())
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn records_misses_of_later_epochs() {
        // Width 2 over 100 distinct keys: epochs 0, 1, 2 start at steps 1, 33, 65.
        let trace: Vec<u64> = (0..100u64).flat_map(|key| [key, key, key + 1]).collect();
        let steps: Vec<String> = std::iter::once("header".to_owned())
            .chain((0..100).map(|_| "9,9,50,60".to_owned()))
            .collect();
        let steps: Vec<&str> = steps.iter().map(String::as_str).collect();
        let marks: Vec<&str> = (0..100).flat_map(|_| ["0,0,0,0", "2,10,20,30"]).collect();
        let mut expected: BTreeMap<Batch, i128> = (65..=96)
            .map(|step| (("retag".to_owned(), 4, 2, 2, step - 64), 2))
            .chain((97..=100).map(|step| (("retag".to_owned(), 4, 2, 3, step - 96), 2)))
            .collect();
        let found = rows(&trace, (3, 2, "retag"), &steps, &marks, &mut expected).unwrap();
        assert_eq!(found.len(), 36);
        assert_eq!(found[0].join(","), "2,1,1,2,10,20,30,60");
        assert!(expected.is_empty());
        // A batch the reference lacks, and a surplus timer line, are errors.
        assert!(
            rows(
                &trace,
                (3, 2, "retag"),
                &steps,
                &marks,
                &mut BTreeMap::new()
            )
            .is_err()
        );
        let mut all: BTreeMap<Batch, i128> = BTreeMap::new();
        assert!(rows(&trace[..96], (3, 2, "retag"), &steps, &marks, &mut all).is_err());
    }

    #[test]
    fn schedule_balances_widths_and_plans() {
        let jobs = schedule();
        assert_eq!(jobs.len(), 48);
        assert_eq!(
            jobs[..4],
            [
                (0, 19, "fresh"),
                (0, 19, "retag"),
                (0, 99, "fresh"),
                (0, 99, "retag")
            ]
        );
        assert_eq!(jobs[4], (1, 99, "fresh"));
        assert_eq!(jobs[8], (2, 19, "retag"));
    }

    /// The shape of the descent the timers were written for.
    const DESCENT: &str = "impl Session {
    fn descend_decoded(&mut self) {
            loop {
                let (decoded, size) = self.load(|bytes| decode(current, bytes))?;
                if eligible {
                    self.pool.admit(decoded, size);
                }
                match step {
                    Step::Down => {}
                }
            levels = levels.saturating_sub(1);
            }
    }
}
";

    #[test]
    fn timers_wrap_the_three_stages() {
        let timed = time_descent(DESCENT).unwrap();
        let order = [
            "let zero=",
            "loaded=zero",
            "let routed=",
            "self.pool.admit",
            "let stored=",
            "MISS_TIMES.set",
            "match step {",
        ];
        let places: Vec<usize> = order
            .iter()
            .map(|marker| timed.find(marker).unwrap())
            .collect();
        assert!(places.windows(2).all(|pair| pair[0] < pair[1]));
        assert!(timed.ends_with(&DESCENT[DESCENT.find("levels = levels").unwrap()..]));
        // A descent that decodes twice, or lost its admission, is refused.
        let twice = DESCENT.replace("self.load(", "self.load2(|b| decode(current, bytes), ");
        assert!(time_descent(&twice).is_err());
        assert!(time_descent(&DESCENT.replace("if eligible {", "if admitted {")).is_err());
        let points = "let mut probes = 1; let t=Instant::now(); answers[i*width+j]=result;\n    if classify {";
        assert_eq!(
            report_lookups(points).matches("MISS_TIMES.take()").count(),
            2
        );
    }
}
