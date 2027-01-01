//! History drain strategies under overlapping reader pins without
//! inter-cycle drains. Uses the release build of the `history_latency` test
//! binary on a native Linux temporary filesystem.
use super::{
    Entry,
    checked::{int, ints, require, split},
    csv, history, usage,
};
use crate::cast;
use crate::{process::Environment, schedule::rotated};
use std::{
    fs::File,
    io::{self, BufWriter, Write},
    path::Path,
    time::Duration,
};

pub const ENTRY: Entry = Entry {
    name: "rolling-pins",
    usage: "<history_latency-binary> <output.csv> [--release-gate]",
    run,
};

const HEADER: &str = "round,mode,cycles,hold,cap,foreground_ns,joined_ns,elapsed_ns,calls,merged,removed,peak_pending,commit_p99,step_p50,step_p99,step_p999,step_max,validation_p99";
/// Columns only the release-gate comparison reports.
const RELEASE_HEADER: &str = ",empty,reclaimed_bytes,max_lag";
const RAW_HEADER: &str = "round,mode,kind,ns,total_ns,pending\n";
/// The four drain strategies, and the four ways to learn of a release.
const STRATEGIES: [&str; 4] = ["eager", "throttle", "worker", "defer"];
const RELEASES: [&str; 4] = ["throttle", "full", "gate", "wake"];
/// One run holds tens of thousands of synchronous commits. Half an hour is
/// several times the longest archived run.
const RUN_LIMIT: Duration = Duration::from_mins(30);
/// Enough of a failed run's error text to show the cause.
const ERROR_TAIL: usize = 1000;

/// Each mode leads one round.
pub fn schedule(modes: &[&'static str]) -> Vec<(usize, &'static str)> {
    (0..modes.len())
        .flat_map(|round| {
            rotated(modes, round)
                .into_iter()
                .map(move |mode| (round + 1, mode))
        })
        .collect()
}

/// What one run printed, reduced to the summary row after the round column
/// and the raw trace lines after the round and mode columns.
#[derive(Debug, PartialEq)]
pub struct Digest {
    pub summary: Vec<String>,
    pub raw: Vec<String>,
}

/// The value at `per_mille` thousandths of the ascending order, by the
/// archive's rule: index `(n * per_mille - 1) / 1000`.
fn quantile(values: &[i128], per_mille: usize) -> io::Result<i128> {
    require(!values.is_empty(), || {
        "no samples for a quantile".to_owned()
    })?;
    let mut ascending = values.to_vec();
    ascending.sort_unstable();
    Ok(ascending[(ascending.len() * per_mille - 1) / 1000])
}

fn only<'a>(lines: &[&'a str], tag: &str) -> io::Result<&'a str> {
    let mut found = lines.iter().filter_map(|line| line.strip_prefix(tag));
    match (found.next(), found.next()) {
        (Some(rest), None) => Ok(rest),
        _ => Err(io::Error::other(format!("expected one {tag:?} line"))),
    }
}

/// Commits after each handoff until the pending count equals the commits
/// made since, that is until all earlier deltas are gone. A run that cannot
/// catch up before the next handoff is an error, not a large number.
fn lags(pending: &[i128], cycles: usize, hold: usize) -> io::Result<Vec<i128>> {
    (hold..cycles * hold)
        .step_by(hold.max(1))
        .map(|handoff| {
            (1..=hold)
                .find(|&k| pending[handoff + k - 1] == k as i128)
                .map(|k| k as i128)
                .ok_or_else(|| {
                    io::Error::other(format!("no catch-up after the handoff at commit {handoff}"))
                })
        })
        .collect()
}

/// The numbers of one child's log that become a row.
///
/// # Errors
///
/// When the log is of another mode, lacks a line the mode prints, holds a line without its
/// integers, or its counts disagree with each other.
pub fn digest(log: &str, mode: &str, release: bool) -> io::Result<Digest> {
    let lines: Vec<&str> = log.lines().collect();
    let row = split(only(&lines, "rolling,")?);
    require(row[0] == mode, || {
        format!("asked for {mode}, the test ran {}", row[0])
    })?;
    require(row.len() >= 3, || "short rolling line".to_owned())?;
    let (cycles, hold) = (cast::to_usize(int(&row[1])?), cast::to_usize(int(&row[2])?));
    let (mut commits, mut totals, mut pending, mut checks) = (vec![], vec![], vec![], vec![]);
    let mut raw = Vec::new();
    for line in &lines {
        if let Some(rest) = line.strip_prefix("request,") {
            let &[commit, total, waiting] = ints(rest)?.as_slice() else {
                return Err(io::Error::other(format!("malformed line {line:?}")));
            };
            commits.push(commit);
            totals.push(total);
            pending.push(waiting);
            raw.push((*line).to_owned());
        }
        if let Some(rest) = line.strip_prefix("validation,") {
            checks.push(int(rest.split(',').next().unwrap_or(""))?);
            // A validation has one number; the two other columns stay empty.
            raw.push(format!("{line},,"));
        }
    }
    require(
        commits.len() == cycles * hold && checks.len() == cycles,
        || {
            format!(
                "{cycles} cycles of {hold} commits reported {} commits and {} validations",
                commits.len(),
                checks.len()
            )
        },
    )?;
    let largest = |values: &[i128]| {
        values
            .iter()
            .copied()
            .max()
            .ok_or_else(|| io::Error::other("no samples"))
    };
    let mut summary = row;
    summary.extend(
        [
            largest(&pending)?,
            quantile(&commits, 990)?,
            quantile(&totals, 500)?,
            quantile(&totals, 990)?,
            quantile(&totals, 999)?,
            largest(&totals)?,
            quantile(&checks, 990)?,
        ]
        .map(|n| n.to_string()),
    );
    if release {
        summary.extend(split(only(&lines, "sweeps,")?));
        let lag = lags(&pending, cycles, hold)?;
        summary.push(lag.into_iter().max().unwrap_or(0).to_string());
    }
    Ok(Digest { summary, raw })
}

fn measure(
    binary: &str,
    release: bool,
    out: &mut super::Sink<BufWriter<File>>,
    raw: &mut impl Write,
) -> io::Result<()> {
    raw.write_all(RAW_HEADER.as_bytes())?;
    let modes = if release { RELEASES } else { STRATEGIES };
    for (round, mode) in schedule(&modes) {
        let env = Environment::inherited().with("GC_MODE", mode);
        let finished = history::test(binary, "rolling_pins")
            .env(&env)
            .limit(RUN_LIMIT)
            .run()?;
        if !finished.status.success() {
            let tail: String = {
                let chars: Vec<char> = finished.stderr.chars().collect();
                chars[chars.len().saturating_sub(ERROR_TAIL)..]
                    .iter()
                    .collect()
            };
            return Err(io::Error::other(format!("{mode} failed: {tail}")));
        }
        let digest = digest(&finished.stdout, mode, release)?;
        for line in &digest.raw {
            writeln!(raw, "{round},{mode},{line}")?;
        }
        let mut fields = vec![round.to_string()];
        fields.extend(digest.summary);
        out.row(&fields)?;
        out.flush()?;
        raw.flush()?;
    }
    Ok(())
}

fn run(args: &[String]) -> io::Result<()> {
    let (binary, output, release) = match args {
        [binary, output] => (binary, output, false),
        [binary, output, flag] if flag == "--release-gate" => (binary, output, true),
        _ => return Err(usage(&ENTRY)),
    };
    let path = Path::new(output);
    let header = format!("{HEADER}{}", if release { RELEASE_HEADER } else { "" });
    let mut out = csv(path, &header)?;
    // The trace is written as plain text while runs are measured and
    // compressed once after the last one, also when a run failed.
    let plain = path.with_extension("raw.csv");
    let mut raw = BufWriter::new(File::create(&plain)?);
    let measured = measure(binary, release, &mut out, &mut raw);
    let closed = raw.flush();
    drop(raw);
    let compressed = crate::platform::compress(&plain);
    measured.and(closed).and(compressed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write as _;

    fn log() -> String {
        let mut text = String::from("running 1 test\nrolling,gate,2,3,8,10,11,12,13,14,15\n");
        // After the handoff at commit 3 the backlog clears at the second commit.
        for (i, waiting) in [1, 2, 3, 4, 2, 3].into_iter().enumerate() {
            writeln!(text, "request,{},{},{waiting}", 10 * (i + 1), 100 * (i + 1))
                .expect("write to a string");
        }
        text + "validation,7\nvalidation,9\nsweeps,5,4096\ntest result: ok\n"
    }

    #[test]
    fn digests_one_run() {
        let digest = digest(&log(), "gate", true).unwrap();
        assert_eq!(
            digest.summary.join(","),
            "gate,2,3,8,10,11,12,13,14,15,4,60,300,600,600,600,9,5,4096,2"
        );
        assert_eq!(digest.raw[0], "request,10,100,1");
        assert_eq!(digest.raw[7], "validation,9,,");
        let plain = super::digest(&log(), "gate", false).unwrap();
        assert_eq!(plain.summary.len(), 17);
        assert!(super::digest(&log(), "wake", true).is_err());
        let stuck = log()
            .replace("request,50,500,2", "request,50,500,5")
            .replace("request,60,600,3", "request,60,600,6");
        assert!(super::digest(&stuck, "gate", true).is_err());
        assert!(super::digest(&log().replace("validation,9\n", ""), "gate", true).is_err());
    }

    #[test]
    fn every_mode_leads_a_round() {
        let runs = schedule(&STRATEGIES);
        assert_eq!(runs.len(), 16);
        assert_eq!(runs[4], (2, "throttle"));
        assert_eq!(runs[7], (2, "eager"));
    }
}
