//! The point-read protocol of the `five` programs, and the log rotations a
//! trace causes.
//!
//! A program called as `<engine> <directory> <width> points` reads a key
//! trace from standard input: 128 steps, each one written key followed by
//! `width` keys to read. It prints `setup,drain` and then one line per step,
//! `write,batch,read...` in nanoseconds, where `batch` spans all reads of the
//! step. Several drivers run this protocol under different switches; they
//! share the child, the parsing and the rotation bookkeeping defined here.
use super::{
    report::{broken, ensure, exactly, ints},
    switches::{INHERIT, Switch},
};
use crate::{
    process::{Environment, Output, Trial, scratch},
    workload::{STEPS, payload},
};
use std::{collections::BTreeSet, io, path::Path, time::Duration};

/// The engine name of the pipelined store whose options the switches select.
pub const MOVE: &str = "move";
/// The fourth argument that selects the point-read workload.
const WORKLOAD: &str = "points";
/// A point-read child finishes in a few seconds in every archived run. Two
/// minutes ends a hung engine without cutting a slow disk short.
pub const LIMIT: Duration = Duration::from_secs(120);
/// Distinct keys the measured store keeps in its active redo log. A write of
/// a further key rotates the log: the full one is frozen and a spare takes
/// over. The point-read programs fix the limit at 32 keys (performance.ja.md,
/// sections 378 and 379, which also check this model against the store).
pub const PENDING_KEYS: usize = 32;
/// Rotations in every trace of 128 skewed writes used by the archive. A
/// driver checks it so that "second and third rotation" means the same steps
/// in every trial.
pub const ROTATIONS: usize = 3;

/// The child that runs `keys` against `engine` in a private directory.
pub fn trial(
    program: &str,
    engine: &str,
    directory: &Path,
    width: usize,
    env: &Environment,
    keys: &[u64],
) -> Trial {
    Trial::new(program)
        .arg(engine)
        .arg(directory)
        .args([width.to_string().as_str(), WORKLOAD])
        .env(env)
        .input(payload(keys))
        .limit(LIMIT)
}

/// Run `keys` against the pipelined store in a fresh directory under `root`
/// and require success. The directory is removed before this returns.
///
/// # Errors
///
/// When the directory cannot be created, and as [`Trial::check`].
pub fn observe(
    program: &str,
    root: &Path,
    width: usize,
    env: &Environment,
    keys: &[u64],
) -> io::Result<Output> {
    let directory = scratch(root)?;
    trial(program, MOVE, directory.path(), width, env, keys).check()
}

/// Require an empty standard error: without a counter switch the programs
/// print nothing there, so any text is a warning that must not be ignored.
///
/// # Errors
///
/// When standard error is not empty. The message carries the text.
pub fn silent(output: &Output) -> io::Result<()> {
    ensure(output.stderr.is_empty(), || {
        format!("unexpected standard error: {:?}", output.stderr)
    })
}

/// One child of a point-read experiment: a trace seed, a read width and the
/// arm of the comparison it runs.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Job<A> {
    pub seed: u64,
    pub width: usize,
    pub arm: A,
}

impl<A> Job<A> {
    /// The round number in the CSV: seeds count from 0, rounds from 1.
    pub fn round(&self) -> u64 {
        self.seed + 1
    }
}

/// Widths in ascending order in even rounds and descending in odd ones, so
/// neither width always runs on a fresher machine state.
pub fn widths_in(round: u64, ascending: &[usize]) -> Vec<usize> {
    let mut widths = ascending.to_vec();
    if round % 2 == 1 {
        widths.reverse();
    }
    widths
}

/// Jobs for `rounds` seeds: alternating width order, and within a width the
/// arm order `orders(seed)` gives.
pub fn jobs<A: Copy>(rounds: u64, widths: &[usize], orders: impl Fn(u64) -> Vec<A>) -> Vec<Job<A>> {
    let mut jobs = Vec::new();
    for seed in 0..rounds {
        for width in widths_in(seed, widths) {
            jobs.extend(orders(seed).into_iter().map(|arm| Job { seed, width, arm }));
        }
    }
    jobs
}

/// What a new root does with the decoded pages cached for the previous one.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Reuse {
    /// Start with an empty cache.
    Fresh,
    /// Keep the previous root's cache slot as it is (the older program).
    Inherit,
    /// Move the slot to the new root and drop the stale entry.
    Retag,
}

impl Reuse {
    pub fn name(self) -> &'static str {
        match self {
            Self::Fresh => "fresh",
            Self::Inherit => "inherit",
            Self::Retag => "retag",
        }
    }

    /// Both reusing arms set the same switch; they differ in the program.
    pub fn switches(self) -> &'static [Switch] {
        match self {
            Self::Fresh => &[],
            Self::Inherit | Self::Retag => &[INHERIT],
        }
    }
}

/// The written key of each step: every `width + 1`-th key of a trace.
pub fn writes(trace: &[u64], width: usize) -> impl Iterator<Item = u64> + '_ {
    trace.iter().copied().step_by(width + 1)
}

/// One step of a report: the write, the whole read batch and each read.
#[derive(Clone, Debug, PartialEq)]
pub struct Step {
    pub write: i64,
    pub batch: i64,
    pub reads: Vec<i64>,
}

impl Step {
    /// `write,batch,read...` with exactly `width` reads that fit in the batch.
    ///
    /// # Errors
    ///
    /// When the line does not have that form.
    pub fn parse(line: &str, width: usize) -> io::Result<Self> {
        let numbers = ints(line)?;
        let [write, batch, reads @ ..] = numbers.as_slice() else {
            return Err(broken(format!("step without write and batch: {line:?}")));
        };
        ensure(reads.len() == width, || {
            format!("expected {width} reads, found {}: {line:?}", reads.len())
        })?;
        ensure(*batch >= reads.iter().sum(), || {
            format!("reads exceed their batch: {line:?}")
        })?;
        Ok(Self {
            write: *write,
            batch: *batch,
            reads: reads.to_vec(),
        })
    }

    /// The stricter check of the engine comparison: a write takes time and
    /// no read reports a negative duration.
    ///
    /// # Errors
    ///
    /// When the step fails the check.
    pub fn plausible(&self) -> io::Result<()> {
        ensure(self.write > 0 && self.reads.iter().all(|&t| t >= 0), || {
            format!("implausible step: {self:?}")
        })
    }
}

/// The lines of one report. Steps are parsed on demand because some drivers
/// use only part of a report and must not reject what they do not read.
pub struct Log<'a> {
    lines: Vec<&'a str>,
}

impl<'a> Log<'a> {
    /// Split standard output and require the header line and every step.
    ///
    /// # Errors
    ///
    /// When the number of lines differs.
    pub fn of(stdout: &'a str) -> io::Result<Self> {
        let lines: Vec<&str> = stdout.lines().collect();
        ensure(lines.len() == STEPS + 1, || {
            format!("expected {} report lines, found {}", STEPS + 1, lines.len())
        })?;
        Ok(Self { lines })
    }

    /// `(setup, drain)`: time before the first step and after the last.
    ///
    /// # Errors
    ///
    /// When the first line is not two integers.
    pub fn totals(&self) -> io::Result<(i64, i64)> {
        let [setup, drain] = exactly(self.lines[0])?;
        Ok((setup, drain))
    }

    /// The step with the given number, counted from 1.
    ///
    /// # Errors
    ///
    /// As [`Step::parse`].
    pub fn step(&self, number: usize, width: usize) -> io::Result<Step> {
        Step::parse(self.lines[number], width)
    }
}

/// Where a step falls relative to the log rotations.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Phase {
    /// Rotations so far, including one caused by this step's write.
    pub epoch: usize,
    /// Steps in this epoch, counted from 1 at the rotating write.
    pub age: usize,
    /// Whether this step's write rotated the log.
    pub rotated: bool,
}

/// A replay of the store's rotation rule over the written keys.
#[derive(Clone, Debug, Default)]
pub struct Rotation {
    pending: BTreeSet<u64>,
    sealed: BTreeSet<u64>,
    epoch: usize,
    age: usize,
}

impl Rotation {
    /// Account for one written key and say where its step falls.
    pub fn advance(&mut self, key: u64) -> Phase {
        let rotated = self.pending.len() == PENDING_KEYS && !self.pending.contains(&key);
        if rotated {
            self.sealed = std::mem::take(&mut self.pending);
            self.epoch += 1;
            self.age = 0;
        }
        self.pending.insert(key);
        self.age += 1;
        Phase {
            epoch: self.epoch,
            age: self.age,
            rotated,
        }
    }

    /// Whether a redo log answers a read of `key`: the active log or the one
    /// frozen by the latest rotation holds it.
    pub fn logged(&self, key: u64) -> bool {
        self.pending.contains(&key) || self.sealed.contains(&key)
    }
}

/// The phase of every step of a trace of written keys.
pub fn phases(writes: impl IntoIterator<Item = u64>) -> Vec<Phase> {
    let mut rotation = Rotation::default();
    writes
        .into_iter()
        .map(|key| rotation.advance(key))
        .collect()
}

/// Require the number of rotations every archived trace has.
///
/// # Errors
///
/// When the number of rotations differs.
pub fn rotated_fully(phases: &[Phase]) -> io::Result<()> {
    let epochs = phases.last().map_or(0, |phase| phase.epoch);
    ensure(epochs == ROTATIONS, || {
        format!("trace rotated {epochs} times, expected {ROTATIONS}")
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::workload::mixed_keys;
    use std::fmt::Write as _;

    #[test]
    fn rotation_follows_distinct_pending_keys() {
        // 32 distinct keys fill the log; repeats do not; the 33rd key rotates.
        let mut keys: Vec<u64> = (0..32).collect();
        keys.extend([5, 31, 100, 100, 0]);
        let seen = phases(keys);
        assert_eq!(
            seen[31],
            Phase {
                epoch: 0,
                age: 32,
                rotated: false
            }
        );
        assert_eq!(
            seen[33],
            Phase {
                epoch: 0,
                age: 34,
                rotated: false
            }
        );
        assert_eq!(
            seen[34],
            Phase {
                epoch: 1,
                age: 1,
                rotated: true
            }
        );
        assert_eq!(
            seen[36],
            Phase {
                epoch: 1,
                age: 3,
                rotated: false
            }
        );
        assert!(rotated_fully(&seen).is_err());
    }

    #[test]
    fn sealed_keys_stay_answerable_for_one_epoch() {
        let mut rotation = Rotation::default();
        for key in 0..33 {
            rotation.advance(key);
        }
        assert!(rotation.logged(3) && rotation.logged(32) && !rotation.logged(40));
        for key in 100..132 {
            rotation.advance(key);
        }
        // The second rotation dropped the first log.
        assert!(!rotation.logged(3) && rotation.logged(32) && rotation.logged(131));
    }

    #[test]
    fn archived_traces_rotate_three_times() {
        for seed in 0..24 {
            for width in [1, 19, 99] {
                let trace = mixed_keys(seed, width);
                let seen = phases(writes(&trace, width));
                assert_eq!(seen.len(), STEPS);
                rotated_fully(&seen).unwrap();
            }
        }
    }

    #[test]
    fn reports_are_checked_line_by_line() {
        let step = Step::parse("900,60,10,20,30", 3).unwrap();
        assert_eq!(
            (step.write, step.batch, step.reads.as_slice()),
            (900, 60, &[10, 20, 30][..])
        );
        step.plausible().unwrap();
        assert!(Step::parse("900,59,10,20,30", 3).is_err());
        assert!(Step::parse("900,60,10,20", 3).is_err());
        assert!(Step::parse("900", 0).is_err());
        assert!(
            Step::parse("0,60,10,20,30", 3)
                .unwrap()
                .plausible()
                .is_err()
        );
        assert!(
            Step::parse("9,60,-1,20,30", 3)
                .unwrap()
                .plausible()
                .is_err()
        );
        let mut text = String::from("11,22\n");
        for i in 0..STEPS {
            writeln!(text, "{},5,1,2", i + 1).expect("write to a string");
        }
        let log = Log::of(&text).unwrap();
        assert_eq!(log.totals().unwrap(), (11, 22));
        assert_eq!(log.step(128, 2).unwrap().write, 128);
        assert!(log.step(1, 3).is_err());
        assert!(Log::of("11,22\n1,5,1,2\n").is_err());
    }

    #[test]
    fn jobs_alternate_width_order_and_follow_the_arm_order() {
        let found = jobs(3, &[19, 99], |seed| vec![seed, seed + 10]);
        let seen: Vec<_> = found.iter().map(|j| (j.seed, j.width, j.arm)).collect();
        assert_eq!(
            seen[..4],
            [(0, 19, 0), (0, 19, 10), (0, 99, 0), (0, 99, 10)]
        );
        assert_eq!(seen[4..6], [(1, 99, 1), (1, 99, 11)]);
        assert_eq!(found[11].round(), 3);
        assert_eq!(widths_in(1, &[1, 19, 99]), [99, 19, 1]);
        assert!(Reuse::Fresh.switches().is_empty());
        assert_eq!(Reuse::Retag.switches(), Reuse::Inherit.switches());
        assert_eq!(Reuse::Retag.name(), "retag");
    }

    #[test]
    fn the_child_gets_the_protocol_arguments() {
        let env = Environment::default();
        let child = trial("five", MOVE, Path::new("/data/t"), 19, &env, &[1, 2]);
        assert_eq!(child.describe(), "five move /data/t 19 points");
    }
}
