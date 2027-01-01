//! Cache counters after a log rotation, for three treatments of the decoded
//! pages of the previous root, on the same trace. Uses two builds of the
//! `five` example on a native `TMPDIR`: the older one implements `inherit`.
//!
//! The children print cumulative counters after each step from the first
//! rotation on. The driver turns them into per-step deltas that restart at
//! each rotation, and records the steps of the second and third epoch: the
//! first epoch has no earlier cache to reuse or lose.
use super::{
    Entry, csv,
    points::{self, Job, Log, Reuse, phases, rotated_fully, writes},
    report::{broken, ensure, exactly, spaced},
    switches::{POINT_STATS, PRIME_SPARE, apply},
    usage,
};
use crate::cast;
use crate::{
    process::{Environment, scratch_root},
    schedule::permutations,
    workload::mixed_keys,
};
use std::{io, path::Path};

pub const ENTRY: Entry = Entry {
    name: "rotation-cache",
    usage: "<older-five> <current-five> <output.csv>",
    run,
};

const HEADER: &str =
    "round,width,plan,epoch,age,hits,misses,evictions,pages,bytes,write_ns,batch_ns,points_ns";
/// Two passes over the six orders of the three plans.
const ROUNDS: u64 = 12;
const WIDTHS: [usize; 2] = [19, 99];
/// The page limit of the decoded-page cache in the measured configuration.
const CACHE_PAGES: i64 = 4096;
/// The byte limit of that cache: 4 MiB.
const CACHE_BYTES: i64 = 4 << 20;
/// The first epoch whose steps are recorded.
const FIRST_RECORDED_EPOCH: usize = 2;

/// Every order of the plans is used twice; the width order alternates.
pub fn schedule() -> Vec<Job<Reuse>> {
    let orders = permutations(&[Reuse::Fresh, Reuse::Inherit, Reuse::Retag]);
    points::jobs(ROUNDS, &WIDTHS, |seed| {
        orders[cast::to_usize(seed) % orders.len()].clone()
    })
}

/// The CSV rows of one child from its report and its counter lines.
///
/// # Errors
///
/// When the report does not have the lines and numbers the driver expects. The message names the
/// first difference.
pub fn rows(
    job: Job<Reuse>,
    trace: &[u64],
    stdout: &str,
    stderr: &str,
) -> io::Result<Vec<Vec<String>>> {
    let log = Log::of(stdout)?;
    let mut counters = stderr.lines();
    let seen = phases(writes(trace, job.width));
    let mut previous = [0; 3];
    let mut out = Vec::new();
    for (index, phase) in seen.iter().enumerate() {
        if phase.rotated {
            previous = [0; 3];
        }
        if phase.epoch == 0 {
            continue;
        }
        let line = counters
            .next()
            .ok_or_else(|| broken("fewer counter lines than steps after the first rotation"))?;
        let [hits, misses, evictions, pages, bytes] = exactly(line)?;
        let totals = [hits, misses, evictions];
        let delta = [0, 1, 2].map(|i| totals[i] - previous[i]);
        previous = totals;
        if phase.epoch < FIRST_RECORDED_EPOCH {
            continue;
        }
        ensure(
            delta.iter().all(|&d| d >= 0) && pages <= CACHE_PAGES && bytes <= CACHE_BYTES,
            || format!("counters ran backwards or the cache exceeded its limits: {line:?}"),
        )?;
        let step = log.step(index + 1, job.width)?;
        let mut row = vec![
            job.round().to_string(),
            job.width.to_string(),
            job.arm.name().to_owned(),
            phase.epoch.to_string(),
            phase.age.to_string(),
        ];
        row.extend(delta.iter().chain(&[pages, bytes]).map(i64::to_string));
        row.extend([
            step.write.to_string(),
            step.batch.to_string(),
            // The first read returns the key just written and is not a cache probe.
            spaced(&step.reads[1..]),
        ]);
        out.push(row);
    }
    ensure(counters.next().is_none(), || {
        "more counter lines than steps after the first rotation".to_owned()
    })?;
    rotated_fully(&seen)?;
    Ok(out)
}

fn run(args: &[String]) -> io::Result<()> {
    let [older, current, output] = args else {
        return Err(usage(&ENTRY));
    };
    let base = apply(
        &Environment::without_switches(),
        &[PRIME_SPARE, POINT_STATS],
    );
    let root = scratch_root()?;
    let mut out = csv(Path::new(output), HEADER)?;
    for job in schedule() {
        let trace = mixed_keys(job.seed, job.width);
        let program = match job.arm {
            Reuse::Inherit => older,
            Reuse::Fresh | Reuse::Retag => current,
        };
        let env = apply(&base, job.arm.switches());
        let output = points::observe(program, &root, job.width, &env, &trace)?;
        for row in rows(job, &trace, &output.stdout, &output.stderr)? {
            out.row(&row)?;
        }
        out.flush()?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::workload::STEPS;
    use std::fmt::Write as _;

    #[test]
    fn all_plan_orders_occur_twice() {
        let jobs = schedule();
        assert_eq!(jobs.len(), 12 * 2 * 3);
        let names: Vec<_> = jobs[..3].iter().map(|j| j.arm.name()).collect();
        assert_eq!(names, ["fresh", "inherit", "retag"]);
        assert_eq!((jobs[6].arm, jobs[6].width), (Reuse::Fresh, 99));
        assert_eq!(jobs[7].arm, Reuse::Retag);
        assert_eq!(jobs[36].arm, jobs[0].arm);
    }

    /// A report and counter lines for a trace, with counters that grow by
    /// `(2, 1, 0)` per step and restart at every rotation.
    fn child(trace: &[u64], width: usize) -> (String, String) {
        let mut stdout = String::from("5,6\n");
        let mut stderr = String::new();
        let mut steps = 0;
        for (index, phase) in phases(writes(trace, width)).iter().enumerate() {
            writeln!(stdout, "{},90{}", index + 1, ",4".repeat(width)).expect("write to a string");
            if phase.rotated {
                steps = 0;
            }
            if phase.epoch > 0 {
                steps += 1;
                writeln!(stderr, "{},{},0,17,1024", 2 * steps, steps).expect("write to a string");
            }
        }
        (stdout, stderr)
    }

    #[test]
    fn rows_hold_per_step_deltas_of_later_epochs() {
        let job = Job {
            seed: 2,
            width: 19,
            arm: Reuse::Retag,
        };
        let trace = mixed_keys(2, 19);
        let (stdout, stderr) = child(&trace, 19);
        let found = rows(job, &trace, &stdout, &stderr).unwrap();
        let seen = phases(writes(&trace, 19));
        let recorded = seen.iter().filter(|phase| phase.epoch >= 2).count();
        assert!(recorded > 0 && recorded < STEPS);
        assert_eq!(found.len(), recorded);
        assert_eq!(
            found[0][..10],
            ["3", "19", "retag", "2", "1", "2", "1", "0", "17", "1024"]
        );
        assert_eq!(found[1][3..8], ["2", "2", "2", "1", "0"]);
        assert_eq!(found[0][12].split(' ').count(), 18);
        let last = found.last().unwrap();
        assert_eq!(last[3], "3");
        // One line too many, one too few, and a cache above its page limit.
        assert!(rows(job, &trace, &stdout, &format!("{stderr}1,1,0,1,1\n")).is_err());
        let short = stderr
            .rsplit_once('\n')
            .unwrap()
            .0
            .rsplit_once('\n')
            .unwrap()
            .0;
        assert!(rows(job, &trace, &stdout, short).is_err());
        assert!(rows(job, &trace, &stdout, &stderr.replace(",17,", ",4097,")).is_err());
    }
}
