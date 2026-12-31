//! Single durable upserts on adjacent absent and present keys.
//! Uses the `five` example and its RocksDB and LMDB companion on an ext4 `TMPDIR`.
use super::{CHILD_LIMIT, Entry, NATIVE, Programs, csv, fields, measured, usage};
use crate::{
    process::{Environment, Trial, scratch, scratch_root, stored_bytes},
    schedule::{alternated, rotated},
};
use std::{io, path::Path};

pub const ENTRY: Entry = Entry {
    name: "insert",
    usage: "<rust-five> <native-five> <output.csv>",
    run,
};

const ENGINES: [&str; 5] = ["pc", "redb", "rocksdb", "sqlite", "lmdb"];
const MODES: [&str; 2] = ["overwrite", "insert"];
const HEADER: &str = "engine,mode,run,load_ns,get_ns,update_ns,commit50_ns,commit99_ns,bytes";
/// One row per commit, the width at which the two modes differ most.
const WIDTH: &str = "1";

/// One trial: which engine in which mode, in which round.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Job {
    pub round: usize,
    pub engine: &'static str,
    pub mode: &'static str,
}

/// Each engine leads one round, and the mode order alternates by round.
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
    let env = Environment::without_switches();
    let root = scratch_root()?;
    let mut out = csv(Path::new(output), HEADER)?;
    for job in schedule() {
        let dir = scratch(&root)?;
        let trial = Trial::new(programs.of(job.engine, &NATIVE))
            .arg(job.engine)
            .arg(dir.path())
            .args([WIDTH, job.mode])
            .env(&env)
            .limit(CHILD_LIMIT);
        let metrics = measured(&trial)?;
        let mut row = vec![
            job.engine.to_owned(),
            job.mode.to_owned(),
            job.round.to_string(),
        ];
        row.extend(fields(&metrics));
        row.push(stored_bytes(dir.path())?.to_string());
        out.row(&row)?;
        out.flush()?;
        println!("{} {} {}", job.engine, job.round, job.mode);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_engine_leads_once_and_modes_alternate() {
        let jobs = schedule();
        assert_eq!(jobs.len(), 50);
        assert_eq!((jobs[0].engine, jobs[0].mode), ("pc", "overwrite"));
        assert_eq!((jobs[10].engine, jobs[10].mode), ("redb", "insert"));
        let leaders: Vec<_> = jobs.iter().step_by(10).map(|j| j.engine).collect();
        assert_eq!(leaders, ENGINES);
    }
}
