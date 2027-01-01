//! Classify every recorded point read of the rotation-cache experiment by
//! where its answer came from. Uses the `five` example on a native `TMPDIR`
//! and reads `measurements/cache384.csv` relative to the working directory.
//!
//! The archived run timed the reads without instrumentation. This driver
//! replays the same traces with a switch that prints, per read, how many
//! cached and uncached pages it touched. No time of the replay is used; the
//! classes join to the archived rows by plan, round, width, epoch and age.
//! Cache routing is deterministic, so the replay must reproduce the archived
//! hit and miss totals of every step, and that is checked.
//!
//! A class string has one letter per recorded read: `O` answered by a redo
//! log (no page touched), `H` all pages cached, `M` at least one page missed.
use super::{
    Entry, csv,
    points::{self, Job, Log, ROTATIONS, Reuse, Rotation, writes},
    report::{broken, ensure, exactly, ints},
    switches::{POINT_CLASSES, PRIME_SPARE, apply},
    usage,
};
use crate::cast;
use crate::{
    process::{Environment, scratch_root},
    table::Table,
    workload::mixed_keys,
};
use std::{collections::BTreeMap, io, path::Path};

pub const ENTRY: Entry = Entry {
    name: "point-classes",
    usage: "<rust-five> <output.csv>",
    run,
};

/// The archived run whose reads are classified.
const SOURCE: &str = "measurements/cache384.csv";
const HEADER: &str = "plan,round,width,epoch,age,classes";
/// The rounds and widths of the archived run.
const ROUNDS: u64 = 12;
const WIDTHS: [usize; 2] = [19, 99];
/// The plans that the current program can replay. `inherit` needed an older
/// build and is left out.
const PLANS: [Reuse; 2] = [Reuse::Fresh, Reuse::Retag];
/// The first epoch the archived run recorded.
const FIRST_RECORDED_EPOCH: usize = 2;

/// Plan, round, width, epoch and age: what identifies an archived step.
pub type Key = (String, u64, usize, usize, usize);
/// The archived `(hits, misses)` of each step still to be classified.
pub type Source = BTreeMap<Key, (i64, i64)>;

/// The archived totals of the plans this driver replays.
pub fn source(table: &Table) -> Source {
    table
        .rows()
        .filter(|row| row.get("plan") != Reuse::Inherit.name())
        .map(|row| {
            let key = (
                row.get("plan").to_owned(),
                cast::to_u64(row.int("round")),
                cast::to_usize(row.int("width")),
                cast::to_usize(row.int("epoch")),
                cast::to_usize(row.int("age")),
            );
            (key, (row.int("hits"), row.int("misses")))
        })
        .collect()
}

/// The traces in the order of the archive's rounds; no order effect matters
/// because no time is taken.
pub fn schedule() -> Vec<Job<Reuse>> {
    let mut jobs = Vec::new();
    for seed in 0..ROUNDS {
        for width in WIDTHS {
            jobs.extend(PLANS.map(|arm| Job { seed, width, arm }));
        }
    }
    jobs
}

fn class(hits: i64, misses: i64) -> char {
    match (hits, misses) {
        (_, m) if m != 0 => 'M',
        (h, _) if h != 0 => 'H',
        _ => 'O',
    }
}

/// The CSV rows of one replay. Each classified step is removed from `source`.
///
/// # Errors
///
/// When the report does not have the lines and numbers the driver expects. The message names the
/// first difference.
pub fn rows(
    job: Job<Reuse>,
    trace: &[u64],
    stderr: &str,
    source: &mut Source,
) -> io::Result<Vec<Vec<String>>> {
    let mut events = stderr.lines();
    let mut rotation = Rotation::default();
    let mut epochs = 0;
    let mut out = Vec::new();
    for (index, written) in writes(trace, job.width).enumerate() {
        let phase = rotation.advance(written);
        epochs = phase.epoch;
        if phase.epoch == 0 {
            continue;
        }
        let lines = events.by_ref().take(job.width).collect::<Vec<_>>();
        ensure(lines.len() == job.width, || {
            "fewer event lines than reads after the first rotation".to_owned()
        })?;
        if phase.epoch < FIRST_RECORDED_EPOCH {
            // Still parsed: a malformed line is an error wherever it is.
            lines.iter().try_for_each(|line| ints(line).map(drop))?;
            continue;
        }
        let reads = lines
            .iter()
            .map(|line| exactly::<2>(line))
            .collect::<io::Result<Vec<_>>>()?;
        let key: Key = (
            job.arm.name().to_owned(),
            job.round(),
            job.width,
            phase.epoch,
            phase.age,
        );
        let archived = source
            .remove(&key)
            .ok_or_else(|| broken(format!("no archived row for {key:?}")))?;
        let replayed = reads
            .iter()
            .fold((0, 0), |(hits, misses), [h, m]| (hits + h, misses + m));
        ensure(replayed == archived, || {
            format!("{key:?}: replay counted {replayed:?}, the archive {archived:?}")
        })?;
        let asked = &trace[index * (job.width + 1) + 1..][..job.width];
        let mut classes = String::with_capacity(job.width);
        for (&[hits, misses], &asked) in reads.iter().zip(asked) {
            ensure((hits + misses == 0) == rotation.logged(asked), || {
                format!("{key:?}: key {asked} touched {hits}+{misses} pages against the log model")
            })?;
            classes.push(class(hits, misses));
        }
        ensure(classes.starts_with('O'), || {
            format!("{key:?}: the readback of the written key touched a page")
        })?;
        out.push(vec![
            key.0,
            key.1.to_string(),
            key.2.to_string(),
            key.3.to_string(),
            key.4.to_string(),
            classes[1..].to_owned(),
        ]);
    }
    ensure(events.next().is_none(), || {
        "more event lines than reads after the first rotation".to_owned()
    })?;
    ensure(epochs == ROTATIONS, || {
        format!("trace rotated {epochs} times, expected {ROTATIONS}")
    })?;
    Ok(out)
}

fn run(args: &[String]) -> io::Result<()> {
    let [program, output] = args else {
        return Err(usage(&ENTRY));
    };
    let base = apply(
        &Environment::without_switches(),
        &[PRIME_SPARE, POINT_CLASSES],
    );
    let mut source = source(&Table::read(SOURCE)?);
    ensure(!source.is_empty(), || {
        format!("{SOURCE} has no rows to classify")
    })?;
    let root = scratch_root()?;
    let mut out = csv(Path::new(output), HEADER)?;
    for job in schedule() {
        let trace = mixed_keys(job.seed, job.width);
        let env = apply(&base, job.arm.switches());
        let output = points::observe(program, &root, job.width, &env, &trace)?;
        Log::of(&output.stdout)?;
        for row in rows(job, &trace, &output.stderr, &mut source)? {
            out.row(&row)?;
        }
    }
    out.flush()?;
    ensure(source.is_empty(), || {
        format!("{} archived steps were not replayed", source.len())
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write as _;

    /// Event lines and archived totals for a trace, from the log model: a
    /// logged key touches no page, any other key hits two pages, and keys
    /// divisible by seven also miss one.
    fn replay(job: Job<Reuse>, trace: &[u64]) -> (String, Source) {
        let mut rotation = Rotation::default();
        let (mut stderr, mut source) = (String::new(), Source::new());
        for (index, written) in writes(trace, job.width).enumerate() {
            let phase = rotation.advance(written);
            if phase.epoch == 0 {
                continue;
            }
            let mut totals = (0, 0);
            for &asked in &trace[index * (job.width + 1) + 1..][..job.width] {
                let (hits, misses) = match (rotation.logged(asked), asked % 7 == 0) {
                    (true, _) => (0, 0),
                    (false, true) => (2, 1),
                    (false, false) => (2, 0),
                };
                totals = (totals.0 + hits, totals.1 + misses);
                writeln!(stderr, "{hits},{misses}").expect("write to a string");
            }
            if phase.epoch >= 2 {
                let key = (
                    job.arm.name().to_owned(),
                    job.round(),
                    job.width,
                    phase.epoch,
                    phase.age,
                );
                source.insert(key, totals);
            }
        }
        (stderr, source)
    }

    #[test]
    fn classes_follow_the_events_and_consume_the_archive() {
        let job = Job {
            seed: 3,
            width: 19,
            arm: Reuse::Fresh,
        };
        let trace = mixed_keys(3, 19);
        let (stderr, mut source) = replay(job, &trace);
        let steps = source.len();
        let found = rows(job, &trace, &stderr, &mut source).unwrap();
        assert!(source.is_empty());
        assert_eq!(found.len(), steps);
        assert_eq!(found[0][..5], ["fresh", "4", "19", "2", "1"]);
        let all: String = found.iter().map(|row| row[5].as_str()).collect();
        assert_eq!(all.len(), steps * 18);
        assert!(all.contains('O') && all.contains('H') && all.contains('M'));

        // A total that differs from the archive, and a read the model calls logged.
        let (stderr, mut source) = replay(job, &trace);
        source.values_mut().next().unwrap().0 += 1;
        assert!(rows(job, &trace, &stderr, &mut source).is_err());
        let (stderr, mut source) = replay(job, &trace);
        let missing = stderr
            .rsplit_once('\n')
            .unwrap()
            .0
            .rsplit_once('\n')
            .unwrap()
            .0;
        assert!(rows(job, &trace, missing, &mut source).is_err());
        let (stderr, mut source) = replay(job, &trace);
        assert!(rows(job, &trace, &format!("{stderr}0,0\n"), &mut source).is_err());
        let (stderr, _) = replay(job, &trace);
        assert!(rows(job, &trace, &stderr, &mut Source::new()).is_err());
    }

    #[test]
    fn the_archive_is_read_without_the_plan_that_cannot_be_replayed() {
        let table = Table::parse(
            "round,width,plan,epoch,age,hits,misses,evictions,pages,bytes,write_ns,batch_ns,points_ns\n\
             1,19,fresh,2,1,35,33,0,34,2375,7,2,1 1\n\
             1,19,inherit,2,1,36,32,0,34,2375,7,2,1 1\n\
             1,19,retag,3,4,5,6,0,34,2375,7,2,1 1\n",
        );
        let found = source(&table);
        assert_eq!(found.len(), 2);
        assert_eq!(found[&("retag".to_owned(), 1, 19, 3, 4)], (5, 6));
        assert_eq!(schedule().len(), 12 * 2 * 2);
        assert_eq!(
            (class(0, 0), class(3, 0), class(3, 1), class(0, 2)),
            ('O', 'H', 'M', 'M')
        );
    }
}
