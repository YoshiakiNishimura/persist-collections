//! Point reads between durable writes: six arms on one fixed trace per
//! round, every arm in every position twice. Uses the `five` example and its
//! RocksDB and LMDB companion on a native `TMPDIR`.
//!
//! The mode chooses the arms and the trace. Without a mode the reads are
//! uniform; `skew`, `prime`, `inherit` and `mapping` use the skewed trace and
//! successively stronger configurations of the pipelined store; `cache` and
//! `reuse` compare cache policies and record cache counters per step.
use super::{
    Entry, NATIVE, Programs, csv,
    points::{self, Log, MOVE, widths_in},
    report::{ensure, exactly, spaced},
    switches::{FROZEN_MAP, INHERIT, POINT_STATS, PRIME_SPARE, Switch, apply},
    usage,
};
use crate::{
    process::{Environment, scratch, scratch_root},
    pyrandom::PyRandom,
    schedule::balanced,
    workload::{KEYS, STEPS, mixed_keys},
};
use std::{io, path::Path};

pub const ENTRY: Entry = Entry {
    name: "point-mix",
    usage: "<rust-five> <native-five> <output.csv> [skew | prime | inherit | mapping | cache | reuse]",
    run,
};

/// An arm: an engine by its own name, or the pipelined store with switches.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Plan {
    Engine(&'static str),
    /// Fixed-size spare logs are touched when prepared.
    Prime,
    /// Priming, and decoded pages survive a rotation.
    Inherit,
    /// Both, and the frozen log is read through a mapping.
    Mapping,
}

impl Plan {
    /// The name in the `engine` column.
    pub fn name(self) -> &'static str {
        match self {
            Self::Engine(name) => name,
            Self::Prime => "prime",
            Self::Inherit => "inherit",
            Self::Mapping => "mapping",
        }
    }

    /// The engine argument of the child.
    pub fn engine(self) -> &'static str {
        match self {
            Self::Engine(name) => name,
            _ => MOVE,
        }
    }

    pub fn switches(self) -> &'static [Switch] {
        match self {
            Self::Engine(_) => &[],
            Self::Prime => &[PRIME_SPARE],
            Self::Inherit => &[PRIME_SPARE, INHERIT],
            Self::Mapping => &[PRIME_SPARE, INHERIT, FROZEN_MAP],
        }
    }
}

/// Which comparison a run makes.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Mode {
    Uniform,
    Skew,
    Prime,
    Inherit,
    Mapping,
    Cache,
    Reuse,
}

impl Mode {
    fn parse(words: &[String]) -> Option<Self> {
        match words {
            [] => Some(Self::Uniform),
            [word] => match word.as_str() {
                "skew" => Some(Self::Skew),
                "prime" => Some(Self::Prime),
                "inherit" => Some(Self::Inherit),
                "mapping" => Some(Self::Mapping),
                "cache" => Some(Self::Cache),
                "reuse" => Some(Self::Reuse),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether the trace is the skewed one with immediate readback.
    pub fn skewed(self) -> bool {
        matches!(
            self,
            Self::Skew | Self::Prime | Self::Inherit | Self::Mapping
        )
    }

    /// Whether the children print cache counters, recorded in extra columns.
    pub fn counted(self) -> bool {
        matches!(self, Self::Cache | Self::Reuse)
    }

    /// The six arms. The first and fourth places hold the configurations of
    /// this library under comparison; the others are reference engines.
    pub fn plans(self) -> [Plan; 6] {
        use Plan::Engine as E;
        let references = |first: Plan, fourth: Plan| {
            [
                first,
                E("lmdb"),
                E("redb"),
                fourth,
                E("sqlite"),
                E("rocksdb"),
            ]
        };
        match self {
            Self::Uniform => references(E("plain"), E("branch")),
            Self::Skew => references(E("plain"), E(MOVE)),
            Self::Prime => references(Plan::Prime, E(MOVE)),
            Self::Inherit => references(Plan::Prime, Plan::Inherit),
            Self::Mapping => references(Plan::Mapping, Plan::Inherit),
            Self::Cache => ["plain", "frozen", "lmdb", "branch", "hot", "redb"].map(E),
            Self::Reuse => ["frozen", "keep", "carry", "hot", "reuse", MOVE].map(E),
        }
    }

    /// Reads per write. Width 1 exists only with readback, where it is the
    /// read-your-write case.
    pub fn widths(self) -> &'static [usize] {
        if self.skewed() {
            &[1, 19, 99]
        } else {
            &[19, 99]
        }
    }

    pub fn header(self) -> String {
        let extra = if self.counted() {
            ",hits,misses,evictions,pages,bytes"
        } else {
            ""
        };
        format!("round,width,engine,setup_ns,drain_ns,step,write_ns,batch_ns,points_ns{extra}")
    }

    /// The key trace of one round and width.
    pub fn trace(self, seed: u64, width: usize) -> Vec<u64> {
        if self.skewed() {
            mixed_keys(seed, width)
        } else {
            uniform_keys(seed, width)
        }
    }
}

/// Reads drawn per step before truncation to the width, so that a narrower
/// trace is a prefix of the widest one (99 reads) with the same seed.
const NESTED_READS: usize = 99;
/// Rows between the keys that successive steps write: writes are spread
/// over the whole table.
const WRITE_SPACING: u64 = KEYS / STEPS as u64;
/// Step `j` writes slot `(79 j + 17) mod 128`: 79 is coprime to 128, so the
/// 128 steps visit every slot once in a scattered order.
const WRITE_STRIDE: u64 = 79;
const WRITE_OFFSET: u64 = 17;

/// The uniform trace: per step one written key, then `width` uniform reads.
pub fn uniform_keys(seed: u64, width: usize) -> Vec<u64> {
    let mut rng = PyRandom::new(seed);
    let mut out = Vec::with_capacity(STEPS * (width + 1));
    for step in 0..STEPS as u64 {
        out.push((step * WRITE_STRIDE + WRITE_OFFSET) % STEPS as u64 * WRITE_SPACING);
        for read in 0..NESTED_READS {
            let key = rng.range(0, KEYS);
            if read < width {
                out.push(key);
            }
        }
    }
    out
}

/// One child. The round counts from 1.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Job {
    pub round: usize,
    pub width: usize,
    pub plan: Plan,
}

/// Two cycles of rounds, the second with reversed arm orders; the width
/// order alternates by round. All arms of a round and width share a trace.
pub fn schedule(mode: Mode) -> Vec<Job> {
    let plans = mode.plans();
    let mut jobs = Vec::new();
    for round in 0..2 * plans.len() {
        let order = balanced(&plans, round);
        for width in widths_in(round as u64, mode.widths()) {
            jobs.extend(order.iter().map(|&plan| Job {
                round: round + 1,
                width,
                plan,
            }));
        }
    }
    jobs
}

/// Steps before a counting child prints its first counter line: the lines
/// cover the steps after the first log has filled (see [`points::PENDING_KEYS`]).
const UNCOUNTED_STEPS: usize = points::PENDING_KEYS;
/// The engines without a page cache of this library: they print no counters.
const UNCOUNTED: [&str; 2] = ["redb", "lmdb"];
/// Counters per line: hits, misses, evictions, cached pages, cached bytes.
const COUNTERS: usize = 5;

/// The CSV rows of one child, from its report and its counter lines.
///
/// # Errors
///
/// When the report does not have the lines and numbers the driver expects. The message names the
/// first difference.
pub fn rows(mode: Mode, job: Job, stdout: &str, stderr: &str) -> io::Result<Vec<Vec<String>>> {
    let log = Log::of(stdout)?;
    let counters: Vec<&str> = stderr.lines().collect();
    let expected = if mode.counted() && !UNCOUNTED.contains(&job.plan.name()) {
        STEPS - UNCOUNTED_STEPS
    } else {
        0
    };
    ensure(counters.len() == expected, || {
        format!(
            "{} printed {} lines on standard error, expected {expected}: {:?}",
            job.plan.name(),
            counters.len(),
            counters.first()
        )
    })?;
    let (setup, drain) = log.totals()?;
    let mut out = Vec::with_capacity(STEPS);
    for number in 1..=STEPS {
        let step = log.step(number, job.width)?;
        step.plausible()?;
        let mut row = vec![
            job.round.to_string(),
            job.width.to_string(),
            job.plan.name().to_owned(),
            setup.to_string(),
            drain.to_string(),
            number.to_string(),
            step.write.to_string(),
            step.batch.to_string(),
            spaced(&step.reads),
        ];
        if mode.counted() {
            match counters.get((number - 1).wrapping_sub(UNCOUNTED_STEPS)) {
                Some(line) if number > UNCOUNTED_STEPS => {
                    row.extend(exactly::<COUNTERS>(line)?.map(|n| n.to_string()));
                }
                _ => row.extend(std::iter::repeat_n(String::new(), COUNTERS)),
            }
        }
        out.push(row);
    }
    Ok(out)
}

fn run(args: &[String]) -> io::Result<()> {
    let [rust, native, output, words @ ..] = args else {
        return Err(usage(&ENTRY));
    };
    let mode = Mode::parse(words).ok_or_else(|| usage(&ENTRY))?;
    let programs = Programs { rust, native };
    let stats: &[Switch] = if mode.counted() { &[POINT_STATS] } else { &[] };
    let base = apply(&Environment::without_switches(), stats);
    let root = scratch_root()?;
    let mut out = csv(Path::new(output), &mode.header())?;
    let jobs = schedule(mode);
    for group in jobs.chunk_by(|a, b| (a.round, a.width) == (b.round, b.width)) {
        let trace = mode.trace(group[0].round as u64 - 1, group[0].width);
        for &job in group {
            let dir = scratch(&root)?;
            let child = points::trial(
                programs.of(job.plan.name(), &NATIVE),
                job.plan.engine(),
                dir.path(),
                job.width,
                &apply(&base, job.plan.switches()),
                &trace,
            );
            let output = child.check()?;
            for row in rows(mode, job, &output.stdout, &output.stderr)? {
                out.row(&row)?;
            }
            out.flush()?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write as _;

    #[test]
    fn modes_choose_arms_widths_and_switches() {
        let names = |mode: Mode| mode.plans().map(Plan::name);
        assert_eq!(
            names(Mode::Uniform),
            ["plain", "lmdb", "redb", "branch", "sqlite", "rocksdb"]
        );
        assert_eq!(names(Mode::Skew)[3], "move");
        assert_eq!(
            names(Mode::Prime),
            ["prime", "lmdb", "redb", "move", "sqlite", "rocksdb"]
        );
        assert_eq!(
            (names(Mode::Inherit)[0], names(Mode::Inherit)[3]),
            ("prime", "inherit")
        );
        assert_eq!(
            (names(Mode::Mapping)[0], names(Mode::Mapping)[3]),
            ("mapping", "inherit")
        );
        assert_eq!(
            names(Mode::Cache),
            ["plain", "frozen", "lmdb", "branch", "hot", "redb"]
        );
        assert_eq!(
            names(Mode::Reuse),
            ["frozen", "keep", "carry", "hot", "reuse", "move"]
        );
        assert_eq!(Plan::Mapping.engine(), "move");
        assert_eq!(Plan::Engine("plain").engine(), "plain");
        assert_eq!(Plan::Mapping.switches().len(), 3);
        assert_eq!(Plan::Prime.switches(), [PRIME_SPARE]);
        assert!(Plan::Engine("move").switches().is_empty());
        assert_eq!(Mode::Uniform.widths(), [19, 99]);
        assert_eq!(Mode::parse(&["reuse".to_owned()]), Some(Mode::Reuse));
        assert_eq!(Mode::parse(&["fast".to_owned()]), None);
        assert!(
            Mode::Cache
                .header()
                .ends_with("points_ns,hits,misses,evictions,pages,bytes")
        );
    }

    #[test]
    fn every_arm_holds_every_position_twice_per_width() {
        let jobs = schedule(Mode::Skew);
        assert_eq!(jobs.len(), 12 * 3 * 6);
        assert_eq!((jobs[0].width, jobs[0].plan.name()), (1, "plain"));
        assert_eq!(
            (jobs[18].round, jobs[18].width, jobs[18].plan.name()),
            (2, 99, "lmdb")
        );
        assert_eq!(
            (jobs[6 * 18].round, jobs[6 * 18].plan.name()),
            (7, "rocksdb")
        );
        for plan in Mode::Skew.plans() {
            for position in 0..6 {
                let visits = jobs
                    .chunks(6)
                    .filter(|group| group[0].width == 19 && group[position].plan == plan);
                assert_eq!(visits.count(), 2);
            }
        }
    }

    #[test]
    fn the_uniform_trace_replays_the_archived_generator() {
        // Values from CPython 3.14 running the generator this function replaces.
        let trace = uniform_keys(3, 19);
        assert_eq!(trace[..6], [2176, 7797, 4273, 12122, 15533, 2147]);
        assert_eq!(trace[20..23], [12288, 8461, 9928]);
        assert_eq!((trace.len(), trace.iter().sum::<u64>()), (2560, 21_286_610));
        let wide = uniform_keys(11, 99);
        assert_eq!((wide.len(), wide.iter().sum::<u64>()), (12800, 104_814_478));
        assert_eq!(wide[100..102], [12288, 10779]);
        let mut written: Vec<u64> = points::writes(&wide, 99).collect();
        written.sort_unstable();
        written.dedup();
        assert_eq!(written.len(), STEPS);
        assert_eq!(Mode::Prime.trace(5, 19), mixed_keys(5, 19));
    }

    fn report(width: usize) -> String {
        let mut text = String::from("70,80\n");
        for step in 1..=STEPS {
            let reads = vec![step.to_string(); width].join(",");
            writeln!(text, "{},{},{reads}", 1000 + step, step * width).expect("write to a string");
        }
        text
    }

    #[test]
    fn rows_join_steps_with_counter_lines() {
        let job = |plan| Job {
            round: 4,
            width: 2,
            plan,
        };
        let plain = rows(Mode::Skew, job(Plan::Prime), &report(2), "").unwrap();
        assert_eq!(plain.len(), STEPS);
        assert_eq!(
            plain[2],
            ["4", "2", "prime", "70", "80", "3", "1003", "6", "3 3"]
        );
        assert!(rows(Mode::Skew, job(Plan::Prime), &report(2), "1,2,3,4,5\n").is_err());
        let counters = (0..96).fold(String::new(), |mut text, i| {
            writeln!(text, "{i},1,2,3,4").expect("write to a string");
            text
        });
        let counted = rows(Mode::Cache, job(Plan::Engine("hot")), &report(2), &counters).unwrap();
        assert_eq!(counted[31][9..], ["", "", "", "", ""]);
        assert_eq!(counted[32][9..], ["0", "1", "2", "3", "4"]);
        assert_eq!(counted[127][9..], ["95", "1", "2", "3", "4"]);
        let silent = rows(Mode::Cache, job(Plan::Engine("redb")), &report(2), "").unwrap();
        assert_eq!(silent[127][9..], ["", "", "", "", ""]);
        assert!(
            rows(
                Mode::Cache,
                job(Plan::Engine("redb")),
                &report(2),
                &counters
            )
            .is_err()
        );
        assert!(rows(Mode::Cache, job(Plan::Engine("hot")), &report(2), "").is_err());
        assert!(rows(Mode::Skew, job(Plan::Prime), &report(3), "").is_err());
    }
}
