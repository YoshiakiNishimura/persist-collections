//! Notified against timer-based history drain after readers release.
//! Uses the release build of the `history_latency` test binary on Linux.
use super::{
    Entry,
    checked::{ints, require},
    csv, history, measured, usage,
};
use crate::{process::Environment, schedule::alternated};
use std::{io, path::Path};

pub const ENTRY: Entry = Entry {
    name: "periodic-release",
    usage: "<history_latency-binary> <output.csv> --interval-ms <n> [--pairs <n>]",
    run,
};

const HEADER: &str = "engine,run,interval_ms,cycle,writes,reads_per_write,work_ns,max_step_ns,skips,first_ns,drain_ns,bytes";
/// How the release of a reader reaches the collector.
const MODES: [&str; 2] = ["notify", "timer"];
/// Pairs of runs when the caller names no count; the archived runs used it.
const DEFAULT_PAIRS: usize = 5;
/// Cycles the test reports: it runs 18 and prints all but the first.
const CYCLES: usize = 17;
/// Position of the skipped-timer-tick count in a reported cycle.
const SKIPS: usize = 5;

#[derive(Debug, PartialEq)]
struct Options {
    binary: String,
    output: String,
    interval_ms: u64,
    pairs: usize,
}

fn parse(args: &[String]) -> Option<Options> {
    let (mut positional, mut interval, mut pairs) = (Vec::new(), None, DEFAULT_PAIRS);
    let mut words = args.iter();
    while let Some(word) = words.next() {
        let (name, inline) = match word.split_once('=') {
            Some((name, value)) if name.starts_with("--") => (name, Some(value.to_owned())),
            _ => (word.as_str(), None),
        };
        match name {
            "--interval-ms" => {
                interval = Some(inline.or_else(|| words.next().cloned())?.parse().ok()?);
            }
            "--pairs" => pairs = inline.or_else(|| words.next().cloned())?.parse().ok()?,
            _ => positional.push(word.clone()),
        }
    }
    let [binary, output] = positional.try_into().ok()?;
    let interval_ms = interval?;
    (interval_ms > 0 && pairs > 0).then_some(Options {
        binary,
        output,
        interval_ms,
        pairs,
    })
}

/// One run: its 1-based number and the mode. Odd runs start with `notify`.
pub fn schedule(pairs: usize) -> Vec<(usize, &'static str)> {
    (1..=pairs)
        .flat_map(|run| alternated(MODES, run % 2 == 0).map(|mode| (run, mode)))
        .collect()
}

/// The work a cycle performed, which must not depend on the mode: cycle,
/// writes, reads per write and stored bytes.
type Work = Vec<[i128; 4]>;

/// The reported cycles of one run, checked for count and for the skip
/// pattern the mode implies: a timer skips 0..16 ticks, one cycle each;
/// notification never skips.
fn cycles(log: &str, mode: &str) -> io::Result<Vec<Vec<i128>>> {
    let rows = history::tagged(log, "period,")
        .map(ints)
        .collect::<io::Result<Vec<_>>>()?;
    require(rows.len() == CYCLES, || {
        format!("expected {CYCLES} cycles, got {}", rows.len())
    })?;
    require(rows.iter().all(|row| row.len() > SKIPS), || {
        "a cycle line is too short".to_owned()
    })?;
    let mut skips: Vec<i128> = rows.iter().map(|row| row[SKIPS]).collect();
    skips.sort_unstable();
    let expected: Vec<i128> = if mode == "timer" {
        (0..CYCLES as i128).collect()
    } else {
        vec![0; CYCLES]
    };
    require(skips == expected, || {
        format!("{mode} skipped {skips:?} timer ticks")
    })?;
    Ok(rows)
}

fn work(rows: &[Vec<i128>]) -> Work {
    rows.iter()
        .map(|row| [row[0], row[1], row[2], row[row.len() - 1]])
        .collect()
}

fn run(args: &[String]) -> io::Result<()> {
    let options = parse(args).ok_or_else(|| usage(&ENTRY))?;
    let interval = options.interval_ms.to_string();
    let mut reference: Option<Work> = None;
    let mut out = csv(Path::new(&options.output), HEADER)?;
    for (run, mode) in schedule(options.pairs) {
        let mut env = Environment::inherited()
            .with("GC_INTERVAL_MS", &interval)
            .without("GC_NOTIFY");
        if mode == "notify" {
            env = env.with("GC_NOTIFY", "1");
        }
        let log = measured(&history::test(&options.binary, "periodic_release").env(&env))?;
        let rows = cycles(&log, mode)?;
        let done = work(&rows);
        let reference = reference.get_or_insert_with(|| done.clone());
        require(*reference == done, || {
            format!("{mode} run {run} did different work than the first run")
        })?;
        for row in rows {
            let mut fields = vec![mode.to_owned(), run.to_string(), interval.clone()];
            fields.extend(row.iter().map(i128::to_string));
            out.row(&fields)?;
        }
        out.flush()?;
        println!("{mode} {run}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write as _;

    fn log(skips: impl Fn(usize) -> usize) -> String {
        (0..CYCLES).fold(String::new(), |mut text, i| {
            writeln!(
                text,
                "test x ... period,{},4,8,100,9,{},5,6,77",
                i + 1,
                skips(i)
            )
            .expect("write to a string");
            text
        })
    }

    #[test]
    fn parses_arguments_and_orders_runs() {
        let args: Vec<String> = ["bin", "--interval-ms", "3", "out.csv", "--pairs=2"]
            .map(str::to_owned)
            .to_vec();
        let options = parse(&args).unwrap();
        assert_eq!((options.interval_ms, options.pairs), (3, 2));
        assert_eq!(
            (options.binary.as_str(), options.output.as_str()),
            ("bin", "out.csv")
        );
        assert!(parse(&args[..2]).is_none());
        assert_eq!(
            schedule(2),
            [(1, "notify"), (1, "timer"), (2, "timer"), (2, "notify")]
        );
    }

    #[test]
    fn checks_the_skip_pattern_of_each_mode() {
        let timer = log(|i| (i * 5) % CYCLES);
        let rows = cycles(&timer, "timer").unwrap();
        assert_eq!(rows.len(), CYCLES);
        assert_eq!(work(&rows)[0], [1, 4, 8, 77]);
        assert!(cycles(&timer, "notify").is_err());
        assert!(cycles(&log(|_| 0), "notify").is_ok());
        assert!(cycles("period,1,2\n", "timer").is_err());
    }
}
