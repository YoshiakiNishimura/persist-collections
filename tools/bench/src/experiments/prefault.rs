//! Three ways to fault in the mapping of a frozen log: on first use, in the
//! writer before it continues, or in a worker thread. Uses the `five`
//! example on a native `TMPDIR`.
//!
//! Besides the child's own times, each row carries the minor and major page
//! faults of the whole child. They are one observation per child, repeated
//! on each of its rows.
use super::{
    Entry, csv,
    points::{self, Job, Log, phases, rotated_fully, writes},
    report::spaced,
    switches::{FROZEN_MAP, INHERIT, PRIME_SPARE, apply},
    usage,
};
use crate::cast;
use crate::{
    process::{Environment, Faults, scratch_root},
    schedule::permutations,
    workload::mixed_keys,
};
use std::{io, path::Path};

pub const ENTRY: Entry = Entry {
    name: "prefault",
    usage: "<rust-five> <output.csv> <prefault-bytes>",
    run,
};

const HEADER: &str = "round,width,policy,budget,minor,major,step,epoch,age,setup_ns,write_ns,batch_ns,drain_ns,points_ns";
/// Four passes over the six orders of the three policies.
const ROUNDS: u64 = 24;
const WIDTHS: [usize; 2] = [19, 99];
/// The variable that selects a prefault policy; unset means lazy faults.
const POLICY: &str = "PC_PREFAULT";
/// The variable that limits the bytes one prefault request may touch.
const BUDGET: &str = "PC_PREFAULT_BYTES";

/// When the pages of a newly frozen mapping are faulted in.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Policy {
    Lazy,
    Inline,
    Worker,
}

impl Policy {
    pub fn name(self) -> &'static str {
        match self {
            Self::Lazy => "lazy",
            Self::Inline => "inline",
            Self::Worker => "worker",
        }
    }

    /// `base` with this policy selected.
    fn select(self, base: &Environment) -> Environment {
        match self {
            Self::Lazy => base.clone(),
            eager => base.clone().with(POLICY, eager.name()),
        }
    }
}

/// Every order of the policies is used equally often, and the width order
/// alternates by round.
pub fn schedule() -> Vec<Job<Policy>> {
    let orders = permutations(&[Policy::Lazy, Policy::Inline, Policy::Worker]);
    points::jobs(ROUNDS, &WIDTHS, |seed| {
        orders[cast::to_usize(seed) % orders.len()].clone()
    })
}

/// The CSV rows of one child.
///
/// # Errors
///
/// When the report does not have the lines and numbers the driver expects. The message names the
/// first difference.
pub fn rows(
    job: Job<Policy>,
    budget: &str,
    faults: Faults,
    trace: &[u64],
    stdout: &str,
) -> io::Result<Vec<Vec<String>>> {
    let log = Log::of(stdout)?;
    let (setup, drain) = log.totals()?;
    let seen = phases(writes(trace, job.width));
    let mut out = Vec::new();
    for (index, phase) in seen.iter().enumerate() {
        let step = log.step(index + 1, job.width)?;
        out.push(vec![
            job.round().to_string(),
            job.width.to_string(),
            job.arm.name().to_owned(),
            budget.to_owned(),
            faults.minor.to_string(),
            faults.major.to_string(),
            (index + 1).to_string(),
            phase.epoch.to_string(),
            phase.age.to_string(),
            setup.to_string(),
            step.write.to_string(),
            step.batch.to_string(),
            drain.to_string(),
            spaced(&step.reads),
        ]);
    }
    rotated_fully(&seen)?;
    Ok(out)
}

fn run(args: &[String]) -> io::Result<()> {
    let [program, output, budget] = args else {
        return Err(usage(&ENTRY));
    };
    let base = apply(
        &Environment::without_switches(),
        &[PRIME_SPARE, INHERIT, FROZEN_MAP],
    )
    .with(BUDGET, budget);
    let root = scratch_root()?;
    let mut out = csv(Path::new(output), HEADER)?;
    for job in schedule() {
        let trace = mixed_keys(job.seed, job.width);
        let env = job.arm.select(&base);
        let before = Faults::of_children()?;
        let output = points::observe(program, &root, job.width, &env, &trace)?;
        let faults = Faults::of_children()?.since(before);
        points::silent(&output)?;
        for row in rows(job, budget, faults, &trace, &output.stdout)? {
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
    fn all_policy_orders_occur_four_times() {
        let jobs = schedule();
        assert_eq!(jobs.len(), 24 * 2 * 3);
        let names =
            |from: usize| -> Vec<_> { jobs[from..from + 3].iter().map(|j| j.arm.name()).collect() };
        assert_eq!(names(0), ["lazy", "inline", "worker"]);
        assert_eq!(names(6), ["lazy", "worker", "inline"]);
        assert_eq!(names(6 * 5), ["worker", "inline", "lazy"]);
        assert_eq!(names(6 * 6), names(0));
        assert_eq!((jobs[6].width, jobs[9].width), (99, 19));
        for position in 0..3 {
            let leads = jobs
                .chunks(3)
                .filter(|order| order[position].arm == Policy::Worker);
            assert_eq!(leads.count(), 16);
        }
    }

    #[test]
    fn only_eager_policies_set_the_switch() {
        let base = Environment::default().with(BUDGET, "4096");
        assert!(Policy::Lazy.select(&base).get(POLICY).is_none());
        assert_eq!(Policy::Worker.select(&base).get(POLICY).unwrap(), "worker");
        assert_eq!(Policy::Inline.select(&base).get(BUDGET).unwrap(), "4096");
    }

    #[test]
    fn rows_repeat_the_fault_counts_and_number_the_epochs() {
        let job = Job {
            seed: 0,
            width: 19,
            arm: Policy::Inline,
        };
        let trace = mixed_keys(0, 19);
        let mut report = String::from("5,6\n");
        for step in 1..=128 {
            writeln!(report, "{step},40{}", ",2".repeat(19)).expect("write to a string");
        }
        let faults = Faults {
            minor: 700,
            major: 1,
        };
        let found = rows(job, "4194304", faults, &trace, &report).unwrap();
        assert_eq!(found.len(), 128);
        assert_eq!(
            found[0][..10],
            [
                "1", "19", "inline", "4194304", "700", "1", "1", "0", "1", "5"
            ]
        );
        assert_eq!(found[0][10..13], ["1", "40", "6"]);
        assert_eq!(found[0][13].split(' ').count(), 19);
        assert_eq!(found[127][7], "3");
        assert!(rows(job, "1", faults, &trace[..20 * 40], &report).is_err());
    }
}
