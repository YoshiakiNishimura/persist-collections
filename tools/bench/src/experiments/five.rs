//! Five engines under one of three workloads, or with their system calls
//! counted. Uses the `five` example and its RocksDB and LMDB companion on an ext4 `TMPDIR`.
//!
//! The timed workloads are sorted load, point lookups and durable updates
//! (default), range scans (`--ranges`) and a mixed read/write session
//! (`--mixed`). `--trace` runs the default workload once under `strace` and
//! records call counts of the update phase instead of times.
use super::{Entry, NATIVE, Programs, csv, fields, report::broken, usage};
use crate::{
    process::{Trial, scratch, scratch_root, stored_bytes},
    schedule::{alternated, rotated},
    strace::{COUNT_CALLS, Counts, updates},
};
use std::{io, path::Path};

pub const ENTRY: Entry = Entry {
    name: "five",
    usage: "<rust-five> <native-five> <output.csv> [--trace | --ranges | --mixed] [--pc]",
    run,
};

const ENGINES: [&str; 5] = ["pc", "redb", "rocksdb", "sqlite", "lmdb"];
/// The engine `--pc` restricts a run to.
const OWN: &str = "pc";

/// What the children do and what a row records.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Workload {
    Updates,
    Ranges,
    Mixed,
    Calls,
}

impl Workload {
    fn header(self) -> &'static str {
        match self {
            Self::Updates => {
                "engine,width,run,load_ns,get_ns,update_ns,commit50_ns,commit99_ns,bytes"
            }
            Self::Ranges => "engine,width,run,scan_ns,p50_ns,p99_ns,bytes",
            Self::Mixed => "engine,width,run,wall_ns,view_ns,probe_ns,write_ns,p50_ns,p99_ns,bytes",
            Self::Calls => "engine,width,syncs,writes,renames,opens,write_bytes",
        }
    }

    /// Rounds of the design: one per engine so each leads once, two such
    /// cycles for the short scans, and a single traced pass for call counts,
    /// which do not vary between runs.
    fn rounds(self) -> usize {
        match self {
            Self::Updates | Self::Mixed => ENGINES.len(),
            Self::Ranges => 2 * ENGINES.len(),
            Self::Calls => 1,
        }
    }

    /// The width argument of the children: keys per update transaction, or
    /// the code by which the measured programs select another workload.
    fn widths(self, round: usize) -> Vec<u32> {
        /// One key per commit and the 128-key batch of the comparison.
        const BATCHES: [u32; 2] = [1, 128];
        /// Selects the range-scan workload in the measured programs.
        const SCAN: u32 = 0;
        /// Selects the mixed workload: nine reads per write.
        const MIX: u32 = 9;
        match self {
            Self::Mixed => vec![MIX],
            Self::Ranges => vec![SCAN],
            Self::Updates | Self::Calls => alternated(BATCHES, round % 2 == 1).to_vec(),
        }
    }
}

/// One child: an engine at a width, in a round counted from 1.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Job {
    pub round: usize,
    pub engine: &'static str,
    pub width: u32,
}

/// Engines rotate so that each leads one round; widths alternate by round.
pub fn schedule(workload: Workload, own_only: bool) -> Vec<Job> {
    let mut jobs = Vec::new();
    for round in 0..workload.rounds() {
        let engines = if own_only {
            vec![OWN]
        } else {
            rotated(&ENGINES, round)
        };
        for engine in engines {
            for width in workload.widths(round) {
                jobs.push(Job {
                    round: round + 1,
                    engine,
                    width,
                });
            }
        }
    }
    jobs
}

/// The positional arguments and the choices made by flags.
struct Request<'a> {
    programs: Programs<'a>,
    output: &'a str,
    workload: Workload,
    own_only: bool,
}

fn request(args: &[String]) -> io::Result<Request<'_>> {
    let [rust, native, output, flags @ ..] = args else {
        return Err(usage(&ENTRY));
    };
    let mut chosen = Vec::new();
    let mut own_only = false;
    for flag in flags {
        match flag.as_str() {
            "--trace" => chosen.push(Workload::Calls),
            "--ranges" => chosen.push(Workload::Ranges),
            "--mixed" => chosen.push(Workload::Mixed),
            "--pc" => own_only = true,
            _ => return Err(usage(&ENTRY)),
        }
    }
    chosen.dedup();
    let workload = match chosen.as_slice() {
        [] => Workload::Updates,
        [one] => *one,
        _ => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "choose only one workload",
            ));
        }
    };
    Ok(Request {
        programs: Programs { rust, native },
        output,
        workload,
        own_only,
    })
}

/// The row of a traced run: call counts between the update markers.
///
/// # Errors
///
/// When the trace has no update marker.
pub fn counted(job: Job, trace: &str) -> io::Result<Vec<String>> {
    let section =
        updates(trace).ok_or_else(|| broken("the traced program printed no update marker"))?;
    let counts = Counts::of(section);
    Ok(vec![
        job.engine.to_owned(),
        job.width.to_string(),
        counts.syncs.to_string(),
        counts.writes.to_string(),
        counts.renames.to_string(),
        counts.opens.to_string(),
        counts.write_bytes.to_string(),
    ])
}

/// The row of a timed run: the child's own numbers and the stored bytes.
pub fn timed(job: Job, metrics: &str, bytes: u64) -> Vec<String> {
    let mut row = vec![
        job.engine.to_owned(),
        job.width.to_string(),
        job.round.to_string(),
    ];
    row.extend(fields(metrics));
    row.push(bytes.to_string());
    row
}

fn run(args: &[String]) -> io::Result<()> {
    let request = request(args)?;
    let root = scratch_root()?;
    let mut out = csv(Path::new(request.output), request.workload.header())?;
    for job in schedule(request.workload, request.own_only) {
        let dir = scratch(&root)?;
        let program = request.programs.of(job.engine, &NATIVE);
        let child = match request.workload {
            Workload::Calls => COUNT_CALLS.wrap(program),
            _ => Trial::new(program),
        }
        .arg(job.engine)
        .arg(dir.path())
        .arg(job.width.to_string());
        let output = child.check()?;
        let row = match request.workload {
            Workload::Calls => counted(job, &output.stderr)?,
            _ => timed(job, &output.stdout, stored_bytes(dir.path())?),
        };
        out.row(&row)?;
        out.flush()?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_workload_has_its_rounds_and_widths() {
        let updates = schedule(Workload::Updates, false);
        assert_eq!(updates.len(), 5 * 5 * 2);
        assert_eq!(
            (updates[0].engine, updates[0].width, updates[1].width),
            ("pc", 1, 128)
        );
        assert_eq!(
            (updates[10].engine, updates[10].width, updates[10].round),
            ("redb", 128, 2)
        );
        let ranges = schedule(Workload::Ranges, false);
        assert_eq!(ranges.len(), 10 * 5);
        assert!(ranges.iter().all(|job| job.width == 0));
        // The rotation repeats in the second cycle.
        assert_eq!(ranges[25].engine, "pc");
        let mixed = schedule(Workload::Mixed, true);
        assert_eq!(mixed.len(), 5);
        assert!(mixed.iter().all(|job| job.engine == "pc" && job.width == 9));
        let calls = schedule(Workload::Calls, false);
        let seen: Vec<_> = calls.iter().map(|job| (job.engine, job.width)).collect();
        assert_eq!(seen[..3], [("pc", 1), ("pc", 128), ("redb", 1)]);
        assert_eq!(calls.len(), 10);
    }

    #[test]
    fn flags_choose_one_workload() {
        let args = |flags: &[&str]| -> Vec<String> {
            ["r", "n", "o"]
                .iter()
                .chain(flags)
                .map(ToString::to_string)
                .collect()
        };
        assert_eq!(request(&args(&[])).unwrap().workload, Workload::Updates);
        let picked = args(&["--pc", "--mixed"]);
        let picked = request(&picked).unwrap();
        assert!(picked.own_only && picked.workload == Workload::Mixed);
        assert!(request(&args(&["--trace", "--ranges"])).is_err());
        assert!(request(&args(&["--fast"])).is_err());
        assert!(request(&args(&[])[..2]).is_err());
    }

    #[test]
    fn rows_follow_the_headers() {
        let job = Job {
            round: 3,
            engine: "redb",
            width: 128,
        };
        assert_eq!(
            timed(job, "5,6,7,8,9\n", 4096),
            ["redb", "128", "3", "5", "6", "7", "8", "9", "4096"]
        );
        let trace = "x BEGIN-UPDATES\nfsync(3) = 0\npwrite64(3, \"ab\", 2, 0) = 2\nEND-UPDATES\n";
        assert_eq!(
            counted(job, trace).unwrap(),
            ["redb", "128", "1", "1", "0", "0", "2"]
        );
        assert!(counted(job, "fsync(3) = 0\n").is_err());
    }
}
