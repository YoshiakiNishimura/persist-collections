//! Group reads between durable inserts, with every engine in every position.
//! Uses the `five` example and its RocksDB and LMDB companion on an ext4 `TMPDIR`.
//!
//! A child inserts 1024 fixed keys in 128-key transactions and, after each
//! group, reads `ratio` times as many keys. It prints `wall,drain,reopen`
//! and then eight insert and eight lookup times. Plans are engines or
//! configurations of the redo-log store, selected by switches.
use super::{
    CHILD_LIMIT, Entry, NATIVE, Programs, csv,
    report::{ensure, exactly, int},
    switches::{Switch, apply},
    usage,
};
use crate::{
    process::{Environment, Trial, scratch, scratch_root},
    schedule::{alternated, balanced},
};
use std::{io, path::Path};

pub const ENTRY: Entry = Entry {
    name: "mixed-groups",
    usage: "<rust-five> <native-five> <output.csv> [--retain | --map-base]",
    run,
};

/// Report each insert group and lookup group separately.
const DETAIL: Switch = ("PC_INSERT_DETAIL", "1");
/// Keys inserted per child.
const COUNT: Switch = ("PC_INSERT_COUNT", "1024");
/// The variable that sets lookups per inserted key.
const GROUP_READS: &str = "PC_GROUP_READS";
/// Use the redo-log store and rotate its log after this many keys: all of
/// one child's inserts fit in one log.
const REDO_KEYS: Switch = ("PC_REDO_KEYS", "1024");
/// Buffer checkpoint output in 64 KiB instead of writing page by page.
const CHECKPOINT_BUFFER: Switch = ("PC_CHECKPOINT_BUFFER", "65536");
/// Keep the checkpointed base open across groups.
const RETAIN: Switch = ("PC_RETAIN", "1");
/// Read the retained base through a memory mapping.
const MAP_BASE: Switch = ("PC_MAP_BASE", "1");

/// Keys per transaction, the width argument of the children.
const WIDTH: &str = "128";
/// The workload argument: insert absent keys.
const MODE: &str = "insert";
/// Lookups per inserted key in the two halves of a round.
const RATIOS: [u32; 2] = [1, 9];
/// Insert groups, and lookup groups, a child reports: 1024 keys in
/// transactions of 128.
const GROUPS: usize = 8;

/// An arm of the comparison.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Plan {
    Pc,
    Redo,
    Lmdb,
    Buffered,
    Sqlite,
    Redb,
    Rocksdb,
    Retained,
    Mapped,
}

impl Plan {
    /// The name in the `engine` column.
    pub fn name(self) -> &'static str {
        match self {
            Self::Pc => "pc",
            Self::Redo => "redo",
            Self::Lmdb => "lmdb",
            Self::Buffered => "buffered",
            Self::Sqlite => "sqlite",
            Self::Redb => "redb",
            Self::Rocksdb => "rocksdb",
            Self::Retained => "retained",
            Self::Mapped => "mapped",
        }
    }

    /// The engine argument: the configured arms all run the redo-log store.
    pub fn engine(self) -> &'static str {
        match self {
            Self::Buffered | Self::Retained | Self::Mapped => Self::Redo.name(),
            plain => plain.name(),
        }
    }

    /// The switches this arm adds. Each configured arm extends the previous.
    pub fn switches(self) -> &'static [Switch] {
        match self {
            Self::Redo => &[REDO_KEYS],
            Self::Buffered => &[REDO_KEYS, CHECKPOINT_BUFFER],
            Self::Retained => &[REDO_KEYS, CHECKPOINT_BUFFER, RETAIN],
            Self::Mapped => &[REDO_KEYS, CHECKPOINT_BUFFER, RETAIN, MAP_BASE],
            _ => &[],
        }
    }
}

/// Which optional arms join the seven standard ones.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Comparison {
    Standard,
    Retain,
    MapBase,
}

impl Comparison {
    pub fn plans(self) -> Vec<Plan> {
        let mut plans = vec![
            Plan::Pc,
            Plan::Redo,
            Plan::Lmdb,
            Plan::Buffered,
            Plan::Sqlite,
            Plan::Redb,
            Plan::Rocksdb,
        ];
        if self != Self::Standard {
            plans.push(Plan::Retained);
        }
        if self == Self::MapBase {
            plans.push(Plan::Mapped);
        }
        plans
    }
}

/// One child. Round and position count from 1.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Job {
    pub round: usize,
    pub ratio: u32,
    pub position: usize,
    pub plan: Plan,
}

/// Two cycles of rounds, the second with reversed orders, so every plan
/// holds every position twice; the ratio order alternates by round.
pub fn schedule(plans: &[Plan]) -> Vec<Job> {
    let mut jobs = Vec::new();
    for round in 0..2 * plans.len() {
        let order = balanced(plans, round);
        for ratio in alternated(RATIOS, round % 2 == 1) {
            for (position, &plan) in order.iter().enumerate() {
                jobs.push(Job {
                    round: round + 1,
                    ratio,
                    position: position + 1,
                    plan,
                });
            }
        }
    }
    jobs
}

pub fn header() -> String {
    let groups =
        |name: &str| -> Vec<String> { (0..GROUPS).map(|i| format!("{name}{i}_ns")).collect() };
    let (puts, lookups) = (groups("put"), groups("lookup"));
    format!(
        "ratio,engine,run,position,elapsed_ns,drain_ns,open_ns,{},{}",
        puts.join(","),
        lookups.join(",")
    )
}

/// The environment of one child: the base, the read ratio, the plan's switches.
pub fn environment(base: &Environment, job: Job) -> Environment {
    apply(
        &base.clone().with(GROUP_READS, job.ratio.to_string()),
        job.plan.switches(),
    )
}

/// The row for one child's report, after checking that all sixteen group
/// times are positive and fit, with the drain, in the wall time.
///
/// # Errors
///
/// When the report lacks a line, holds text for a number, or fails one of these checks.
pub fn row(job: Job, report: &str) -> io::Result<Vec<String>> {
    let mut lines = report.lines();
    let [wall, drain, reopen] = exactly(lines.next().unwrap_or_default())?;
    let times = lines.map(int).collect::<io::Result<Vec<i64>>>()?;
    ensure(
        times.len() == 2 * GROUPS
            && times.iter().all(|&t| t > 0)
            && wall >= times.iter().sum::<i64>() + drain,
        || format!("inconsistent report from {}: {report:?}", job.plan.name()),
    )?;
    let mut row = vec![
        job.ratio.to_string(),
        job.plan.name().to_owned(),
        job.round.to_string(),
        job.position.to_string(),
    ];
    row.extend(
        [wall, drain, reopen]
            .iter()
            .chain(&times)
            .map(i64::to_string),
    );
    Ok(row)
}

fn run(args: &[String]) -> io::Result<()> {
    let (rust, native, output, comparison) = match args {
        [rust, native, output] => (rust, native, output, Comparison::Standard),
        [rust, native, output, flag] if flag == "--retain" => {
            (rust, native, output, Comparison::Retain)
        }
        [rust, native, output, flag] if flag == "--map-base" => {
            (rust, native, output, Comparison::MapBase)
        }
        [_, _, _, _] => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "unknown comparison",
            ));
        }
        _ => return Err(usage(&ENTRY)),
    };
    let programs = Programs { rust, native };
    let base = apply(&Environment::without_switches(), &[DETAIL, COUNT]);
    let root = scratch_root()?;
    let mut out = csv(Path::new(output), &header())?;
    let jobs = schedule(&comparison.plans());
    for round in jobs.chunk_by(|a, b| a.round == b.round) {
        for &job in round {
            let dir = scratch(&root)?;
            let child = Trial::new(programs.of(job.plan.name(), &NATIVE))
                .arg(job.plan.engine())
                .arg(dir.path())
                .args([WIDTH, MODE])
                .env(&environment(&base, job))
                .limit(CHILD_LIMIT);
            out.row(&row(job, &child.check()?.stdout)?)?;
            out.flush()?;
        }
        println!("round {}", round[0].round);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_plan_holds_every_position_twice_per_ratio() {
        for comparison in [
            Comparison::Standard,
            Comparison::Retain,
            Comparison::MapBase,
        ] {
            let plans = comparison.plans();
            let jobs = schedule(&plans);
            assert_eq!(jobs.len(), 2 * plans.len() * 2 * plans.len());
            for &plan in &plans {
                for position in 1..=plans.len() {
                    for ratio in RATIOS {
                        let visits = jobs.iter().filter(|job| {
                            job.plan == plan && job.position == position && job.ratio == ratio
                        });
                        assert_eq!(visits.count(), 2);
                    }
                }
            }
        }
        let jobs = schedule(&Comparison::Standard.plans());
        assert_eq!(
            (jobs[0].ratio, jobs[0].plan, jobs[7].ratio),
            (1, Plan::Pc, 9)
        );
        assert_eq!((jobs[14].ratio, jobs[14].plan), (9, Plan::Redo));
        assert_eq!(
            Comparison::MapBase.plans()[7..],
            [Plan::Retained, Plan::Mapped]
        );
    }

    #[test]
    fn configured_arms_run_the_redo_store_with_nested_switches() {
        let base = Environment::default().with("PC_RETAIN", "stale");
        let job = |plan| Job {
            round: 1,
            ratio: 9,
            position: 1,
            plan,
        };
        let env = environment(&Environment::default(), job(Plan::Buffered));
        assert_eq!(Plan::Buffered.engine(), "redo");
        assert_eq!(env.get("PC_GROUP_READS").unwrap(), "9");
        assert_eq!(env.get("PC_REDO_KEYS").unwrap(), "1024");
        assert_eq!(env.get("PC_CHECKPOINT_BUFFER").unwrap(), "65536");
        assert!(env.get("PC_RETAIN").is_none());
        let env = environment(&Environment::default(), job(Plan::Mapped));
        assert_eq!(env.get("PC_MAP_BASE").unwrap(), "1");
        assert_eq!(env.get("PC_RETAIN").unwrap(), "1");
        let env = environment(&Environment::default(), job(Plan::Lmdb));
        assert!(env.get("PC_REDO_KEYS").is_none());
        assert_eq!(Plan::Lmdb.engine(), "lmdb");
        // A plan never removes what the base holds; the driver's base has no switch.
        assert_eq!(
            environment(&base, job(Plan::Pc)).get("PC_RETAIN").unwrap(),
            "stale"
        );
    }

    #[test]
    fn a_report_must_account_for_its_wall_time() {
        let job = Job {
            round: 3,
            ratio: 1,
            position: 2,
            plan: Plan::Retained,
        };
        let times = "\n1\n2\n3\n4\n5\n6\n7\n8\n1\n2\n3\n4\n5\n6\n7\n8\n";
        let found = row(job, &format!("100,28,9{times}")).unwrap();
        assert_eq!(found[..7], ["1", "retained", "3", "2", "100", "28", "9"]);
        assert_eq!(found.len(), 7 + 16);
        assert_eq!(header().split(',').count(), found.len());
        assert!(header().ends_with("put7_ns,lookup0_ns,lookup1_ns,lookup2_ns,lookup3_ns,lookup4_ns,lookup5_ns,lookup6_ns,lookup7_ns"));
        assert!(row(job, &format!("99,28,9{times}")).is_err());
        assert!(row(job, "100,28,9\n1\n2\n").is_err());
        assert!(row(job, &format!("100,28{times}")).is_err());
        assert!(row(job, &format!("200,28,9{}", times.replace("\n4\n", "\n0\n"))).is_err());
    }
}
