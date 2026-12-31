//! Four clients incrementing durable counters, on one hot key or on keys of
//! their own. Uses the `contend` example and its RocksDB and LMDB companion on a native
//! `TMPDIR`.
use super::{Entry, Programs, csv, fields, usage};
use crate::{
    process::{Trial, scratch, scratch_root},
    schedule::{alternated, rotated},
};
use std::{io, path::Path, time::Duration};

pub const ENTRY: Entry = Entry {
    name: "contention",
    usage: "<rust-contend> <native-contend> <output.csv>",
    run,
};

const ENGINES: [&str; 7] = [
    "pc", "redb", "lmdb", "history", "sqlite", "rocksdb", "mutex",
];
/// Engines of the companion: the two libraries and a plain mutex
/// around a file as the lower bound.
const NATIVE: [&str; 3] = ["lmdb", "rocksdb", "mutex"];
/// Key layouts: every client on its own key, or all on one.
const MODES: [&str; 2] = ["split", "hot"];
const HEADER: &str = "engine,keys,run,wall_ns,retries,p50_ns,p99_ns,max_ns";
/// A contended child finishes within seconds in the archive. Two minutes
/// ends a deadlocked one.
const LIMIT: Duration = Duration::from_secs(120);

/// One child: an engine under a key layout, in a round counted from 1.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Job {
    pub round: usize,
    pub engine: &'static str,
    pub mode: &'static str,
}

/// Each engine leads one round, and the layout order alternates by round.
pub fn schedule() -> Vec<Job> {
    let mut jobs = Vec::new();
    for round in 0..ENGINES.len() {
        for engine in rotated(&ENGINES, round) {
            for mode in alternated(MODES, round % 2 == 1) {
                jobs.push(Job {
                    round: round + 1,
                    engine,
                    mode,
                });
            }
        }
    }
    jobs
}

fn run(args: &[String]) -> io::Result<()> {
    let [rust, native, output] = args else {
        return Err(usage(&ENTRY));
    };
    let programs = Programs { rust, native };
    let root = scratch_root()?;
    let mut out = csv(Path::new(output), HEADER)?;
    for job in schedule() {
        let dir = scratch(&root)?;
        let child = Trial::new(programs.of(job.engine, &NATIVE))
            .arg(job.engine)
            .arg(dir.path())
            .arg(job.mode)
            .limit(LIMIT);
        let mut row = vec![
            job.engine.to_owned(),
            job.mode.to_owned(),
            job.round.to_string(),
        ];
        row.extend(fields(&child.check()?.stdout));
        out.row(&row)?;
        out.flush()?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_engine_leads_once_and_layouts_alternate() {
        let jobs = schedule();
        assert_eq!(jobs.len(), 7 * 7 * 2);
        assert_eq!((jobs[0].engine, jobs[0].mode), ("pc", "split"));
        assert_eq!((jobs[14].engine, jobs[14].mode), ("redb", "hot"));
        let leaders: Vec<_> = jobs.iter().step_by(14).map(|job| job.engine).collect();
        assert_eq!(leaders, ENGINES);
        for engine in ENGINES {
            let firsts = jobs.iter().step_by(2).filter(|job| job.engine == engine);
            assert_eq!(firsts.filter(|job| job.mode == "hot").count(), 3);
        }
    }
}
