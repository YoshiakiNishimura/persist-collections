//! Warm reads of one mixed trace under two cache budgets, with every engine
//! in every position. Uses the `mixed_reads` example and its RocksDB and LMDB companion.
//!
//! A child is called as `<engine> <directory> <seed> <budget-MiB>`. It opens
//! (or first builds) the store in the directory and prints one
//! `width,start,ns` line per read: alternating point reads and 32-row range
//! reads. All engines must report the same trace for the same seed.
//! The `pc` engine is measured in several read configurations ("arms"); the
//! option chooses which.
use super::{
    CHILD_LIMIT, Entry, NATIVE, Programs,
    report::{broken, ensure, exactly, ints},
    usage,
};
use crate::{
    process::{Environment, Trial, scratch, scratch_root},
    schedule::{alternated, balanced, rotated},
    table::Sink,
};
use std::{
    fs::{self, File},
    io::{self, BufWriter},
    path::Path,
};

pub const ENTRY: Entry = Entry {
    name: "mixed-reads",
    usage: "<rust-mixed_reads> <native-mixed_reads> <new-output.csv> [--mapped | --borrow | --index | --large]",
    run,
};

const ENGINES: [&str; 5] = ["pc", "sqlite", "lmdb", "redb", "rocksdb"];
/// The engine whose configurations are compared, and whose store they share.
const OWN: &str = "pc";
/// Cache budgets in MiB: far below and far above the working set.
const BUDGETS: [u32; 2] = [1, 32];
/// Budget of the run that builds each store before any measurement.
const BUILD_BUDGET: u32 = 32;
/// Seed of the build run. Its reads are discarded.
const BUILD_SEED: u64 = 0;
/// Seed of the first trial; trial `t` uses `FIRST_SEED + t`. The value is
/// the section of the measurement log that introduced the experiment.
const FIRST_SEED: u64 = 485;
/// Two cycles of rounds: the second repeats the first with reversed orders.
const TRIALS: usize = 2 * ENGINES.len();
/// Rows per read in one trace: a point read, then a 32-row range.
const WIDTHS: [i64; 2] = [1, 32];
/// Reads per child: 4096 point and range pairs.
const PAIRS: usize = 4096;
/// The switch that makes the programs build the large-value table.
const LARGE: &str = "MIXED_LARGE";
/// First field of the extra line the index-building arms print first.
const INDEX_MARK: &str = "index";
/// Arms that print that line: its other fields are build time and bytes.
const INDEX_ARMS: [&str; 2] = ["mapped_leaf", "mapped_index"];

/// Which configurations of the `pc` engine take part.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Variant {
    /// LRU and FIFO page caches.
    Caches,
    /// Positioned reads or a mapping, with or without a branch cache.
    Mapped,
    /// Copying or borrowing decoded branches.
    Borrow,
    /// A separate key index over the mapping.
    Index,
    /// The index comparison on the large-value table.
    Large,
}

impl Variant {
    fn parse(options: &[String]) -> Option<Self> {
        match options {
            [] => Some(Self::Caches),
            [one] => match one.as_str() {
                "--mapped" => Some(Self::Mapped),
                "--borrow" => Some(Self::Borrow),
                "--index" => Some(Self::Index),
                "--large" => Some(Self::Large),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether rows carry the index build columns.
    pub fn indexed(self) -> bool {
        matches!(self, Self::Index | Self::Large)
    }

    /// The `pc` arms in their base order.
    fn arms(self) -> &'static [&'static str] {
        match self {
            Self::Caches => &["pc", "fifo"],
            Self::Mapped => &["pc", "mapped", "branch", "mapped_branch"],
            Self::Borrow => &[
                "mapped_branch",
                "mapped_point_branch",
                "mapped_borrow_branch",
                "branch",
                "borrow_branch",
            ],
            Self::Index => &["mapped_borrow_branch", "mapped_index"],
            Self::Large => &["mapped_borrow_branch", "mapped_leaf"],
        }
    }

    /// Whether the arm order also rotates by trial. The two-arm variants
    /// only alternate.
    fn rotates(self) -> bool {
        matches!(self, Self::Mapped | Self::Borrow)
    }

    pub fn header(self) -> String {
        let extra = if self.indexed() {
            ",index_ns,index_bytes"
        } else {
            ""
        };
        format!("trial,position,engine,budget_mib,width,start,ns{extra}")
    }
}

/// One measured child. `position` is the place of its engine in the trial.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Job {
    pub trial: usize,
    pub position: usize,
    pub arm: &'static str,
    pub budget: u32,
}

/// The arms run for `engine` in one trial under one budget, in order.
pub fn arms(
    variant: Variant,
    engine: &'static str,
    trial: usize,
    budget: u32,
) -> Vec<&'static str> {
    let mut arms = if engine == OWN {
        let shift = if variant.rotates() { trial } else { 0 };
        rotated(variant.arms(), shift)
    } else {
        vec![engine]
    };
    if (trial + budget as usize) % 2 == 1 {
        arms.reverse();
    }
    arms
}

/// Engines in balanced order per trial, budgets alternating by trial, and
/// the `pc` arms rotated and reversed so no arm keeps a fixed neighbour.
pub fn schedule(variant: Variant) -> Vec<Job> {
    let mut jobs = Vec::new();
    for trial in 0..TRIALS {
        for (position, engine) in balanced(&ENGINES, trial).into_iter().enumerate() {
            for budget in alternated(BUDGETS, trial % 2 == 1) {
                for arm in arms(variant, engine, trial, budget) {
                    jobs.push(Job {
                        trial,
                        position,
                        arm,
                        budget,
                    });
                }
            }
        }
    }
    jobs
}

/// The reads of one child, and the index build columns of its rows.
#[derive(Clone, Debug, PartialEq)]
pub struct Reads {
    /// `[width, start, ns]` per read.
    pub rows: Vec<[i64; 3]>,
    pub extra: Vec<String>,
}

impl Reads {
    /// Parse a report. In an indexed comparison every row has two extra
    /// columns: empty for arms without an index, and what the index line
    /// states for the others.
    ///
    /// # Errors
    ///
    /// When the index line or a row does not have the expected form.
    pub fn parse(report: &str, arm: &str, indexed: bool) -> io::Result<Self> {
        let mut lines = report.lines().peekable();
        let mut extra = Vec::new();
        if indexed {
            extra = vec![String::new(); 2];
            if INDEX_ARMS.contains(&arm) {
                let line = lines.next().unwrap_or_default();
                let (mark, numbers) = line.split_once(',').unwrap_or((line, ""));
                ensure(mark == INDEX_MARK, || {
                    format!("{arm} printed no index line: {line:?}")
                })?;
                extra = if line.contains(',') {
                    ints(numbers)?.iter().map(i64::to_string).collect()
                } else {
                    Vec::new()
                };
            }
        }
        let rows = lines.map(exactly::<3>).collect::<io::Result<Vec<_>>>()?;
        Ok(Self { rows, extra })
    }

    /// What was read, without how long it took: `(width, start)` per read.
    pub fn trace(&self) -> Vec<(i64, i64)> {
        self.rows
            .iter()
            .map(|&[width, start, _]| (width, start))
            .collect()
    }

    /// Require the fixed alternation of point and range reads.
    ///
    /// # Errors
    ///
    /// When the rows do not alternate that way.
    pub fn check_shape(&self) -> io::Result<()> {
        let shaped = self.rows.len() == WIDTHS.len() * PAIRS
            && self
                .rows
                .iter()
                .zip(WIDTHS.iter().cycle())
                .all(|(row, width)| row[0] == *width);
        ensure(shaped, || {
            format!("a report is not {PAIRS} pairs of 1-row and 32-row reads")
        })
    }
}

/// The CSV rows of one child.
pub fn rows(job: Job, reads: &Reads) -> impl Iterator<Item = Vec<String>> + '_ {
    reads.rows.iter().map(move |read| {
        let mut row = vec![
            job.trial.to_string(),
            job.position.to_string(),
            job.arm.to_owned(),
            job.budget.to_string(),
        ];
        row.extend(read.iter().map(i64::to_string));
        row.extend(reads.extra.iter().cloned());
        row
    })
}

/// The directory of an arm's store: every `pc` arm reads the same one.
fn store(root: &Path, arm: &str) -> io::Result<std::path::PathBuf> {
    let name = if ENGINES.contains(&arm) { arm } else { OWN };
    let path = root.join(name);
    match fs::create_dir(&path) {
        Err(error) if error.kind() != io::ErrorKind::AlreadyExists => Err(error),
        _ => Ok(path),
    }
}

fn run(args: &[String]) -> io::Result<()> {
    let [rust, native, output, options @ ..] = args else {
        return Err(usage(&ENTRY));
    };
    let variant = Variant::parse(options).ok_or_else(|| usage(&ENTRY))?;
    let programs = Programs { rust, native };
    let env = match variant {
        Variant::Large => Environment::inherited().with(LARGE, "1"),
        _ => Environment::inherited().without(LARGE),
    };
    let root = scratch(&scratch_root()?)?;
    // An archived result is never overwritten: the output must be a new file.
    let file = File::create_new(output)?;
    let mut out = Sink::new(BufWriter::new(file), &variant.header())?;
    let child = |arm: &str, seed: u64, budget: u32| -> io::Result<String> {
        let trial = Trial::new(programs.of(arm, &NATIVE))
            .arg(arm)
            .arg(store(root.path(), arm)?)
            .args([seed.to_string(), budget.to_string()])
            .env(&env)
            .limit(CHILD_LIMIT);
        Ok(trial.check()?.stdout)
    };
    for engine in ENGINES {
        child(engine, BUILD_SEED, BUILD_BUDGET)?;
    }
    let jobs = schedule(variant);
    for trial in jobs.chunk_by(|a, b| a.trial == b.trial) {
        let mut reference: Option<Vec<(i64, i64)>> = None;
        for &job in trial {
            println!("{} {} {}", job.trial, job.arm, job.budget);
            let report = child(job.arm, FIRST_SEED + job.trial as u64, job.budget)?;
            let reads = Reads::parse(&report, job.arm, variant.indexed())?;
            let trace = reads.trace();
            let reference = reference.get_or_insert_with(|| trace.clone());
            if *reference != trace {
                return Err(broken(format!(
                    "{} read a different trace than the first engine of trial {}",
                    job.arm, job.trial
                )));
            }
            reads.check_shape()?;
            for row in rows(job, &reads) {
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
    fn engines_are_balanced_and_pc_arms_move() {
        let jobs = schedule(Variant::Caches);
        // Four single-arm engines and two pc arms, under two budgets, ten times.
        assert_eq!(jobs.len(), 10 * 2 * (4 + 2));
        let head: Vec<_> = jobs[..4].iter().map(|j| (j.arm, j.budget)).collect();
        assert_eq!(head, [("fifo", 1), ("pc", 1), ("pc", 32), ("fifo", 32)]);
        assert_eq!(
            (jobs[4].arm, jobs[4].position, jobs[4].budget),
            ("sqlite", 1, 1)
        );
        // Trial 1 starts with sqlite and the large budget.
        assert_eq!(
            (jobs[12].trial, jobs[12].arm, jobs[12].budget),
            (1, "sqlite", 32)
        );
        // Trial 5 is trial 0 reversed.
        assert_eq!(
            (jobs[60].trial, jobs[60].arm, jobs[60].position),
            (5, "rocksdb", 0)
        );
        for position in 0..5 {
            for engine in ENGINES {
                let visits = jobs
                    .iter()
                    .filter(|j| j.arm == engine && j.position == position && j.budget == 1);
                assert_eq!(visits.count(), 2);
            }
        }
    }

    #[test]
    fn variants_choose_and_order_the_pc_arms() {
        assert_eq!(
            arms(Variant::Mapped, "pc", 1, 32),
            ["pc", "mapped_branch", "branch", "mapped"]
        );
        assert_eq!(
            arms(Variant::Mapped, "pc", 1, 1),
            ["mapped", "branch", "mapped_branch", "pc"]
        );
        assert_eq!(arms(Variant::Borrow, "pc", 7, 1)[0], "mapped_borrow_branch");
        assert_eq!(
            arms(Variant::Index, "pc", 3, 1),
            ["mapped_borrow_branch", "mapped_index"]
        );
        assert_eq!(
            arms(Variant::Large, "pc", 3, 32),
            ["mapped_leaf", "mapped_borrow_branch"]
        );
        assert_eq!(arms(Variant::Borrow, "lmdb", 3, 32), ["lmdb"]);
        let options = |text: &str| vec![text.to_owned()];
        assert_eq!(Variant::parse(&options("--large")), Some(Variant::Large));
        assert_eq!(Variant::parse(&[]), Some(Variant::Caches));
        assert_eq!(Variant::parse(&options("--fast")), None);
        assert!(
            Variant::Large
                .header()
                .ends_with(",ns,index_ns,index_bytes")
        );
    }

    #[test]
    fn reports_carry_reads_and_index_columns() {
        let plain = Reads::parse("1,7,100\n32,7,900\n", "pc", false).unwrap();
        assert_eq!(plain.trace(), [(1, 7), (32, 7)]);
        assert!(plain.extra.is_empty() && plain.check_shape().is_err());
        let other = Reads::parse("1,7,100\n", "mapped_borrow_branch", true).unwrap();
        assert_eq!(other.extra, ["", ""]);
        let indexed = Reads::parse("index,55,4096\n1,7,100\n", "mapped_index", true).unwrap();
        assert_eq!(indexed.extra, ["55", "4096"]);
        let job = Job {
            trial: 2,
            position: 4,
            arm: "mapped_index",
            budget: 32,
        };
        assert_eq!(
            rows(job, &indexed).next().unwrap(),
            [
                "2",
                "4",
                "mapped_index",
                "32",
                "1",
                "7",
                "100",
                "55",
                "4096"
            ]
        );
        assert!(Reads::parse("1,7,100\n", "mapped_index", true).is_err());
        assert!(Reads::parse("1,7\n", "pc", false).is_err());
        let full = (0..PAIRS).fold(String::new(), |mut text, i| {
            writeln!(text, "1,{i},5\n32,{i},9").expect("write to a string");
            text
        });
        Reads::parse(&full, "pc", false)
            .unwrap()
            .check_shape()
            .unwrap();
        let swapped = full.replacen("32,", "31,", 1);
        assert!(
            Reads::parse(&swapped, "pc", false)
                .unwrap()
                .check_shape()
                .is_err()
        );
    }
}
