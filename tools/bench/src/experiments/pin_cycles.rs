//! Eager against deferred or throttled history drain under real reader pins.
//! Uses the release build of the `history_latency` test binary; run it under
//! `taskset` on Linux with `TMPDIR` on a native filesystem.
use super::{
    Entry,
    checked::{int, ints, require},
    csv, history, measured, usage,
};
use crate::{process::Environment, schedule::alternated, stats::nearest_rank};
use persist_collections::fold;
use std::{io, path::Path};

pub const ENTRY: Entry = Entry {
    name: "pin-cycles",
    usage: "<history_latency-binary> <output.csv> [--throttle]",
    run,
};

const SUMMARY: &str = "engine,run,updates,elapsed_ns,write_ns,inline_ns,validation_ns,drain_ns,max_drain_ns,p50_ns,p99_ns,p999_ns,files,bytes,skipped";
const TRACE: &str = "engine,run,cycle,write_ns,step_ns,validation_ns,drain_ns,files,bytes";
/// Runs per comparison; the mode order alternates between them.
const RUNS: usize = 3;
/// Updates and removed files the test performs in one run, and its cycles.
const UPDATES: usize = 1024;
const CYCLES: usize = 8;
/// Text the harness prints in front of the test's first line.
const HARNESS_PREFIX: &str = "test pin_cycles ... ";

/// One tagged line of the test, in the order printed.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Event {
    /// Updates the throttle skipped in one cycle.
    Skipped(i128),
    Cycle {
        cycle: i128,
        validation: i128,
        drain: i128,
        files: i128,
        bytes: i128,
    },
    Step {
        cycle: i128,
        write: i128,
        total: i128,
    },
}

/// The events of a child's log, in order. Lines of other kinds are skipped.
///
/// # Errors
///
/// On a `skipped`, `cycle` or `step` line that does not hold its integers.
pub fn events(log: &str) -> io::Result<Vec<Event>> {
    let mut out = Vec::new();
    for line in log.lines() {
        let line = line.strip_prefix(HARNESS_PREFIX).unwrap_or(line);
        if let Some(rest) = line.strip_prefix("skipped,") {
            out.push(Event::Skipped(int(rest.split(',').next().unwrap_or(""))?));
        } else if let Some(rest) = line.strip_prefix("cycle,") {
            let &[cycle, validation, drain, files, bytes] = ints(rest)?.as_slice() else {
                return Err(io::Error::other(format!("malformed line {line:?}")));
            };
            out.push(Event::Cycle {
                cycle,
                validation,
                drain,
                files,
                bytes,
            });
        } else if let Some(rest) = line.strip_prefix("step,") {
            let &[cycle, write, total] = ints(rest)?.as_slice() else {
                return Err(io::Error::other(format!("malformed line {line:?}")));
            };
            out.push(Event::Step {
                cycle,
                write,
                total,
            });
        }
    }
    Ok(out)
}

/// The per-event trace row after the engine and run columns.
fn trace_row(event: &Event) -> Option<[String; 7]> {
    let blank = String::new;
    match *event {
        Event::Skipped(_) => None,
        Event::Cycle {
            cycle,
            validation,
            drain,
            files,
            bytes,
        } => Some([
            cycle.to_string(),
            blank(),
            blank(),
            validation.to_string(),
            drain.to_string(),
            files.to_string(),
            bytes.to_string(),
        ]),
        Event::Step {
            cycle,
            write,
            total,
        } => Some([
            cycle.to_string(),
            write.to_string(),
            total.to_string(),
            blank(),
            blank(),
            blank(),
            blank(),
        ]),
    }
}

/// Totals of one run.
#[derive(Clone, Debug, Default, PartialEq)]
struct Totals {
    steps: Vec<i128>,
    writes: i128,
    drains: Vec<i128>,
    validation: i128,
    files: i128,
    bytes: i128,
    skipped: i128,
}

/// The summary columns after engine and run, and the elapsed time.
fn summarize(events: &[Event], mode: &str) -> io::Result<(Vec<String>, i128)> {
    let mut totals = fold(events, Totals::default(), |mut t, event| {
        match *event {
            Event::Skipped(n) => t.skipped += n,
            Event::Cycle {
                validation,
                drain,
                files,
                bytes,
                ..
            } => {
                t.validation += validation;
                t.drains.push(drain);
                t.files += files;
                t.bytes += bytes;
            }
            Event::Step { write, total, .. } => {
                t.steps.push(total);
                t.writes += write;
            }
        }
        t
    });
    require(
        totals.steps.len() == UPDATES
            && totals.files == UPDATES as i128
            && totals.drains.len() == CYCLES,
        || {
            format!(
                "expected {UPDATES} steps and files in {CYCLES} cycles, got {} steps, {} files, {} cycles",
                totals.steps.len(),
                totals.files,
                totals.drains.len()
            )
        },
    )?;
    totals.steps.sort_unstable();
    let stepped: i128 = totals.steps.iter().sum();
    let drained: i128 = totals.drains.iter().sum();
    let elapsed = stepped + totals.validation + drained;
    // A deferred run skips the drain on every update by construction.
    let skipped = if mode == "defer" {
        totals.steps.len() as i128
    } else {
        totals.skipped
    };
    let row = [
        totals.steps.len() as i128,
        elapsed,
        totals.writes,
        stepped - totals.writes,
        totals.validation,
        drained,
        totals.drains.iter().copied().max().unwrap_or(0),
        nearest_rank(&totals.steps, 1, 2),
        nearest_rank(&totals.steps, 99, 100),
        nearest_rank(&totals.steps, 999, 1000),
        totals.files,
        totals.bytes,
        skipped,
    ];
    Ok((row.iter().map(i128::to_string).collect(), elapsed))
}

/// Runs in order: eager first in odd runs, the variant first in even runs.
pub fn schedule(variant: &'static str) -> Vec<(usize, &'static str)> {
    (1..=RUNS)
        .flat_map(|run| alternated(["eager", variant], run % 2 == 0).map(|mode| (run, mode)))
        .collect()
}

fn run(args: &[String]) -> io::Result<()> {
    let (binary, output, variant) = match args {
        [binary, output] => (binary, output, "defer"),
        [binary, output, flag] if flag == "--throttle" => (binary, output, "throttle"),
        _ => return Err(usage(&ENTRY)),
    };
    let path = Path::new(output);
    let mut summary = csv(path, SUMMARY)?;
    let mut trace = csv(&path.with_extension("steps.csv"), TRACE)?;
    for (run, mode) in schedule(variant) {
        let mut env = Environment::inherited()
            .without("GC_DEFER")
            .without("GC_THROTTLE");
        match mode {
            "throttle" => env = env.with("GC_THROTTLE", "1"),
            "defer" => env = env.with("GC_DEFER", "1"),
            _ => {}
        }
        let log = measured(&history::test(binary, "pin_cycles").env(&env))?;
        let events = events(&log)?;
        for step in events.iter().filter_map(trace_row) {
            let mut fields = vec![mode.to_owned(), run.to_string()];
            fields.extend(step);
            trace.row(&fields)?;
        }
        let (columns, elapsed) = summarize(&events, mode)?;
        let mut fields = vec![mode.to_owned(), run.to_string()];
        fields.extend(columns);
        summary.row(&fields)?;
        summary.flush()?;
        println!("{run} {mode} {elapsed}");
    }
    trace.flush()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write as _;

    fn log() -> String {
        let mut text = String::from("running 1 test\n");
        for cycle in 0..CYCLES {
            for step in 0..UPDATES / CYCLES {
                let n = cycle * (UPDATES / CYCLES) + step + 1;
                let prefix = if n == 1 { HARNESS_PREFIX } else { "" };
                writeln!(text, "{prefix}step,{cycle},{},{}", n, 2 * n).expect("write to a string");
            }
            write!(
                text,
                "skipped,3\ncycle,{cycle},10,{},128,1000\n",
                100 + cycle
            )
            .expect("write to a string");
        }
        text
    }

    #[test]
    fn summarizes_one_run() {
        let events = events(&log()).unwrap();
        assert_eq!(events.len(), UPDATES + 2 * CYCLES);
        assert_eq!(
            events[0],
            Event::Step {
                cycle: 0,
                write: 1,
                total: 2
            }
        );
        let (row, elapsed) = summarize(&events, "throttle").unwrap();
        let steps = (UPDATES * (UPDATES + 1)) as i128;
        assert_eq!(elapsed, steps + 80 + 828);
        // p50, p99, p99.9 of 2, 4, ..., 2048 by nearest rank.
        assert_eq!(row[7..10], ["1024", "2028", "2046"]);
        assert_eq!(row[10..], ["1024", "8000", "24"]);
        assert_eq!(summarize(&events, "defer").unwrap().0[12], "1024");
        assert!(summarize(&events[1..], "eager").is_err());
        assert_eq!(
            trace_row(&events[UPDATES / CYCLES + 1]).unwrap(),
            ["0", "", "", "10", "100", "128", "1000"]
        );
    }

    #[test]
    fn alternates_the_leading_mode() {
        let runs = schedule("defer");
        assert_eq!(
            runs[..4],
            [(1, "eager"), (1, "defer"), (2, "defer"), (2, "eager")]
        );
        assert_eq!(runs.len(), 2 * RUNS);
    }
}
