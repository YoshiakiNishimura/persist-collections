//! The pipelined store with and without priming of its spare log files, on
//! identical traces, with the two arms interleaved. Uses the `five` example
//! on a native `TMPDIR`.
//!
//! A row marks whether its step's write rotated the log, so a chart can
//! separate rotating writes, which priming targets, from the others.
use super::{
    Entry, csv,
    points::{self, Job, Log, phases, writes},
    switches::{PRIME_SPARE, Switch, apply},
    usage,
};
use crate::{
    process::{Environment, scratch_root},
    schedule::alternated,
    workload::mixed_keys,
};
use std::{io, path::Path};

pub const ENTRY: Entry = Entry {
    name: "prime-spare",
    usage: "<rust-five> <output.csv>",
    run,
};

const HEADER: &str = "round,width,prime,step,rotation,setup_ns,write_ns,batch_ns,drain_ns";
/// Twelve traces: each of the four order combinations three times.
const ROUNDS: u64 = 12;
const WIDTHS: [usize; 3] = [1, 19, 99];

/// The arm: whether spares are primed. Recorded as 0 or 1.
pub type Primed = bool;

fn switches(primed: Primed) -> &'static [Switch] {
    if primed { &[PRIME_SPARE] } else { &[] }
}

/// The width order alternates every round and the arm order every second
/// round, so the four combinations of the two orders occur equally often.
pub fn schedule() -> Vec<Job<Primed>> {
    points::jobs(ROUNDS, &WIDTHS, |seed| {
        alternated([false, true], (seed / 2) % 2 == 1).to_vec()
    })
}

/// The CSV rows of one child.
///
/// # Errors
///
/// When the report does not have the lines and numbers the driver expects. The message names the
/// first difference.
pub fn rows(job: Job<Primed>, trace: &[u64], stdout: &str) -> io::Result<Vec<Vec<String>>> {
    let log = Log::of(stdout)?;
    let (setup, drain) = log.totals()?;
    let mut out = Vec::new();
    for (index, phase) in phases(writes(trace, job.width)).into_iter().enumerate() {
        let step = log.step(index + 1, job.width)?;
        out.push(vec![
            job.round().to_string(),
            job.width.to_string(),
            u8::from(job.arm).to_string(),
            (index + 1).to_string(),
            u8::from(phase.rotated).to_string(),
            setup.to_string(),
            step.write.to_string(),
            step.batch.to_string(),
            drain.to_string(),
        ]);
    }
    Ok(out)
}

fn run(args: &[String]) -> io::Result<()> {
    let [program, output] = args else {
        return Err(usage(&ENTRY));
    };
    let base = Environment::without_switches();
    let root = scratch_root()?;
    let mut out = csv(Path::new(output), HEADER)?;
    for job in schedule() {
        let trace = mixed_keys(job.seed, job.width);
        let env = apply(&base, switches(job.arm));
        let output = points::observe(program, &root, job.width, &env, &trace)?;
        points::silent(&output)?;
        for row in rows(job, &trace, &output.stdout)? {
            out.row(&row)?;
        }
        out.flush()?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write as _;

    #[test]
    fn width_and_arm_orders_combine_evenly() {
        let jobs = schedule();
        assert_eq!(jobs.len(), 12 * 3 * 2);
        let seen: Vec<_> = jobs.iter().map(|j| (j.seed, j.width, j.arm)).collect();
        assert_eq!(seen[..3], [(0, 1, false), (0, 1, true), (0, 19, false)]);
        assert_eq!(seen[6..8], [(1, 99, false), (1, 99, true)]);
        assert_eq!(seen[12..14], [(2, 1, true), (2, 1, false)]);
        assert_eq!(seen[18..20], [(3, 99, true), (3, 99, false)]);
        assert_eq!(switches(true), [PRIME_SPARE]);
        assert!(switches(false).is_empty());
    }

    #[test]
    fn rows_mark_the_rotating_writes() {
        let job = Job {
            seed: 4,
            width: 1,
            arm: true,
        };
        let trace = mixed_keys(4, 1);
        let mut report = String::from("5,6\n");
        for step in 1..=128 {
            writeln!(report, "{step},9,7").expect("write to a string");
        }
        let found = rows(job, &trace, &report).unwrap();
        assert_eq!(found.len(), 128);
        assert_eq!(found[0], ["5", "1", "1", "1", "0", "5", "1", "9", "6"]);
        let rotations = found.iter().filter(|row| row[4] == "1").count();
        assert_eq!(rotations, points::ROTATIONS);
        assert!(rows(job, &trace, &report.replace(",9,7", ",6,7")).is_err());
    }
}
