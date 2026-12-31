//! The basic comparison: load, read, update and reopen at three table sizes,
//! with the peak resident set of each process.
//!
//! Build the measured program first (`cargo build --locked --release`); it
//! is looked for beside this executable. The CSV goes to standard output.
use super::{Entry, fields};
use crate::process::{Trial, run_with_peak};
use std::{
    env,
    io::{self, Write},
    path::PathBuf,
};

pub const ENTRY: Entry = Entry {
    name: "sizes",
    usage: "[engine ...]",
    run,
};

const HEADER: &str = "engine,rows,load_ms,get_10k_ms,update_10k_ms,reopen_ms,file_bytes,peak_kib";
/// Engines measured when none is named.
const ENGINES: [&str; 6] = ["pc-row", "pc", "pc-pin", "pc-fast", "sqlite", "redb"];
/// Table sizes the measured program accepts, smallest first.
const ROWS: [u64; 3] = [10_000, 1_000_000, 10_000_000];
/// Row-at-a-time publication is quadratic in practice above this size, so it
/// is measured only at the smallest table.
const ROW_PUBLISH_ONLY: &str = "pc-row";
/// The measured program, built from `src/main.rs`.
const PROGRAM: &str = "persist-bench";

/// One trial: an engine at a table size.
pub fn schedule<'a>(engines: &[&'a str]) -> Vec<(&'a str, u64)> {
    let mut jobs = Vec::new();
    for &engine in engines {
        let sizes = if engine == ROW_PUBLISH_ONLY {
            &ROWS[..1]
        } else {
            &ROWS[..]
        };
        jobs.extend(sizes.iter().map(|&rows| (engine, rows)));
    }
    jobs
}

fn program() -> io::Result<PathBuf> {
    let beside = env::current_exe()?.with_file_name(PROGRAM);
    if beside.is_file() {
        return Ok(beside);
    }
    Err(io::Error::new(
        io::ErrorKind::NotFound,
        format!(
            "{} is missing: run `cargo build --locked --release` first",
            beside.display()
        ),
    ))
}

fn run(args: &[String]) -> io::Result<()> {
    let named: Vec<&str> = args.iter().map(String::as_str).collect();
    let engines = if named.is_empty() {
        &ENGINES[..]
    } else {
        &named[..]
    };
    let program = program()?;
    let mut out = io::stdout().lock();
    writeln!(out, "{HEADER}")?;
    for (engine, rows) in schedule(engines) {
        let trial = Trial::new(&program).arg(engine).arg(rows.to_string());
        let (output, peak_kib) = run_with_peak(&trial)?;
        if !output.status.success() {
            return Err(io::Error::other(format!(
                "{} failed with {}",
                trial.describe(),
                output.status
            )));
        }
        let mut row = fields(&output.stdout);
        row.push(peak_kib.to_string());
        writeln!(out, "{}", row.join(","))?;
        out.flush()?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn row_publication_runs_only_at_the_smallest_size() {
        let jobs = schedule(&ENGINES);
        assert_eq!(jobs.len(), 1 + 5 * ROWS.len());
        assert_eq!(
            jobs[..3],
            [("pc-row", 10_000), ("pc", 10_000), ("pc", 1_000_000)]
        );
        assert_eq!(schedule(&["redb"]).len(), ROWS.len());
    }
}
