//! Time spent in each file sync of the `pc` engine, by file, from a traced
//! run of the `five` example. Tracing slows the run: use these durations to
//! split the sync cost between files, not as throughput.
//!
//! The engine makes an update durable with two syncs in a fixed order: the
//! page file, then the anchor that publishes it. The driver checks that
//! order and reports the two sums. `--adjacent` traces single-key commits
//! that overwrite present keys or insert absent neighbours instead of the
//! two batch widths.
use super::{Entry, report::broken, report::ensure, usage};
use crate::{
    process::{scratch, scratch_root},
    pyfmt::repr,
    stats::sum,
    strace::{Sync, TIME_SYNCS, syncs, updates},
};
use std::io;

pub const ENTRY: Entry = Entry {
    name: "five-sync",
    usage: "<rust-five> [--adjacent]  (CSV on standard output)",
    run,
};

/// The engine whose two-file commit is being split.
const ENGINE: &str = "pc";
/// Keys updated in the traced phase of the `five` programs.
const UPDATED_KEYS: usize = 1024;
/// Syncs per commit: the page file and the anchor.
const SYNCS_PER_COMMIT: usize = 2;
/// The name of the page file of a fresh store. Every other synced path is
/// the anchor.
const PAGE_FILE: &str = "pages.0";
/// The position of the update phase's wall time in a `five` report line.
const UPDATE_FIELD: usize = 2;

/// One traced child: keys per commit and, for single-key commits, whether
/// the keys are present (`overwrite`) or absent (`insert`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Case {
    pub width: usize,
    pub mode: Option<&'static str>,
}

pub fn cases(adjacent: bool) -> [Case; 2] {
    if adjacent {
        ["overwrite", "insert"].map(|mode| Case {
            width: 1,
            mode: Some(mode),
        })
    } else {
        [1, 128].map(|width| Case { width, mode: None })
    }
}

pub fn header(adjacent: bool) -> String {
    let prefix = if adjacent { "mode," } else { "" };
    format!("{prefix}width,wall_ns,sync_calls,sync_ms,page_ms,anchor_ms")
}

/// A sum of milliseconds rounded to microseconds, printed as Python prints
/// `round(x, 3)`.
fn rounded(milliseconds: impl IntoIterator<Item = f64>) -> String {
    let text = format!("{:.3}", sum(milliseconds));
    repr(text.parse().expect("a formatted number"))
}

/// The CSV line of one case from the child's report and its timed syncs.
///
/// # Errors
///
/// When the report or the timed syncs are not what the case must produce. The message names the
/// first difference.
pub fn line(case: Case, report: &str, calls: &[Sync]) -> io::Result<String> {
    let expected = SYNCS_PER_COMMIT * UPDATED_KEYS / case.width;
    ensure(calls.len() == expected, || {
        format!("expected {expected} syncs, traced {}", calls.len())
    })?;
    let pages = |call: &&Sync| call.path.contains(PAGE_FILE);
    ensure(calls.iter().step_by(2).all(|call| pages(&call)), || {
        "a commit did not sync the page file first".to_owned()
    })?;
    ensure(
        !calls.iter().skip(1).step_by(2).any(|call| pages(&call)),
        || "a commit did not sync the anchor second".to_owned(),
    )?;
    let ms = calls
        .iter()
        .map(|call| call.seconds.parse::<f64>().map(|seconds| seconds * 1000.0))
        .collect::<Result<Vec<f64>, _>>()
        .map_err(|_| broken("a sync duration is not a number"))?;
    let wall = report
        .split(',')
        .nth(UPDATE_FIELD)
        .ok_or_else(|| broken(format!("report without update time: {report:?}")))?;
    let mut fields: Vec<String> = case.mode.map(str::to_owned).into_iter().collect();
    fields.extend([
        case.width.to_string(),
        wall.to_owned(),
        ms.len().to_string(),
        rounded(ms.iter().copied()),
        rounded(ms.iter().copied().step_by(2)),
        rounded(ms.iter().copied().skip(1).step_by(2)),
    ]);
    Ok(fields.join(","))
}

fn run(args: &[String]) -> io::Result<()> {
    let (program, adjacent) = match args {
        [program] => (program, false),
        [program, flag] if flag == "--adjacent" => (program, true),
        _ => return Err(usage(&ENTRY)),
    };
    let root = scratch_root()?;
    println!("{}", header(adjacent));
    for case in cases(adjacent) {
        let dir = scratch(&root)?;
        let child = TIME_SYNCS
            .wrap(program)
            .arg(ENGINE)
            .arg(dir.path())
            .arg(case.width.to_string())
            .args(case.mode);
        let output = child.check()?;
        let section = updates(&output.stderr)
            .ok_or_else(|| broken("the traced program printed no update marker"))?;
        println!("{}", line(case, &output.stdout, &syncs(section))?);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn commits(count: usize, page: &str, anchor: &str) -> Vec<Sync> {
        (0..count)
            .flat_map(|_| {
                [("/t/pages.0", page), ("/t/anchor", anchor)].map(|(path, seconds)| Sync {
                    path: path.to_owned(),
                    seconds: seconds.to_owned(),
                })
            })
            .collect()
    }

    #[test]
    fn splits_sync_time_between_page_file_and_anchor() {
        let [single, batch] = cases(false);
        assert_eq!((single.width, batch.width), (1, 128));
        let calls = commits(8, "0.001250", "0.000500");
        assert_eq!(
            line(batch, "11,22,33,44,55\n", &calls).unwrap(),
            "128,33,16,14.0,10.0,4.0"
        );
        assert_eq!(
            header(false),
            "width,wall_ns,sync_calls,sync_ms,page_ms,anchor_ms"
        );
        let [overwrite, _] = cases(true);
        let calls = commits(1024, "0.000123", "0.000001");
        assert_eq!(
            line(overwrite, "1,2,3,4,5", &calls).unwrap(),
            "overwrite,1,3,2048,126.976,125.952,1.024"
        );
        assert!(header(true).starts_with("mode,width,"));
    }

    #[test]
    fn rejects_a_trace_that_breaks_the_commit_order() {
        let [_, batch] = cases(false);
        let mut calls = commits(8, "0.1", "0.1");
        assert!(line(batch, "1,2", &calls).is_err());
        calls.swap(0, 1);
        assert!(line(batch, "1,2,3", &calls).is_err());
        assert!(line(batch, "1,2,3", &commits(7, "0.1", "0.1")).is_err());
        assert!(line(batch, "1,2,3", &commits(8, "0.1.2", "0.1")).is_err());
    }
}
