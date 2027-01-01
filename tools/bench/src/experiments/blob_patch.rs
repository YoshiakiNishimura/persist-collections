//! Aligned patches to a 1 MiB object stored as one value or as 256 chunks,
//! across five engines. Uses the `blob_patch` example and its RocksDB and LMDB companion
//! on a native `TMPDIR`.
//!
//! A child is called as `<engine> <directory> <chunk> <total> <patch>`. With
//! input it stores the object, applies the patches, and prints one time per
//! patch. Called again on the same directory with empty input, a separate
//! process reopens the store and prints the object, which must equal the
//! patched object computed here.
use super::{
    Entry, NATIVE, Programs, csv,
    report::{broken, int},
    usage,
};
use crate::cast;
use crate::{
    process::{Trial, output_blocks_of_children, scratch, scratch_root, stored_bytes},
    pyrandom::PyRandom,
    schedule::rotated,
};
use sha2::{Digest, Sha256};
use std::{io, path::Path, time::Duration};

pub const ENTRY: Entry = Entry {
    name: "blob-patch",
    usage: "<rust-blob_patch> <native-blob_patch> <output.csv>",
    run,
};

const ENGINES: [&str; 5] = ["pc", "sqlite", "redb", "rocksdb", "lmdb"];
const HEADER: &str = "round,engine,bytes,patch,chunk,sha256,final_bytes,output_blocks,op,offset,ns";
/// The object: 1 MiB.
const TOTAL: usize = 1 << 20;
/// A patch, and a chunk in the chunked layout: one 4 KiB page.
const PATCH: usize = 4096;
/// Patches per child, at distinct aligned offsets.
const PATCHES: usize = 24;
/// Two cycles of the engine rotation.
const ROUNDS: u64 = 2 * ENGINES.len() as u64;
/// Round `r` draws its object from seed `SEED_BASE + r`. The value is the
/// section of the measurement log that introduced the experiment.
const SEED_BASE: u64 = 404;
/// Both children of a trial finish within seconds in the archive.
const LIMIT: Duration = Duration::from_secs(120);

/// What one round stores and what must come back.
#[derive(Clone, Debug, PartialEq)]
pub struct Workload {
    /// The child's input: the object, then per patch its offset as eight
    /// little-endian bytes and its new content.
    pub input: Vec<u8>,
    /// The object after all patches.
    pub expected: Vec<u8>,
    /// The patch offsets in order of application.
    pub offsets: Vec<usize>,
    /// SHA-256 of the input in hexadecimal, recorded so that a later run can
    /// be shown to have used the same bytes.
    pub digest: String,
}

/// The workload of a round, drawn with the archive's generator.
pub fn workload(round: u64) -> Workload {
    let mut rng = PyRandom::new(SEED_BASE + round);
    let mut expected = rng.bytes(TOTAL);
    let mut input = expected.clone();
    let aligned: Vec<usize> = (0..TOTAL).step_by(PATCH).collect();
    let offsets = rng.sample(&aligned, PATCHES);
    for &offset in &offsets {
        let value = rng.bytes(PATCH);
        input.extend_from_slice(&(offset as u64).to_le_bytes());
        input.extend_from_slice(&value);
        expected[offset..offset + PATCH].copy_from_slice(&value);
    }
    let digest = Sha256::digest(&input)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    Workload {
        input,
        expected,
        offsets,
        digest,
    }
}

/// One trial: an engine with a chunk size, in a round counted from 0.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Job {
    pub round: u64,
    pub engine: &'static str,
    pub chunk: usize,
}

/// Each engine leads two rounds, and the layout order alternates by round.
pub fn schedule() -> Vec<Job> {
    let mut jobs = Vec::new();
    for round in 0..ROUNDS {
        for engine in rotated(&ENGINES, cast::to_usize(round)) {
            let chunks = if round % 2 == 1 {
                [TOTAL, PATCH]
            } else {
                [PATCH, TOTAL]
            };
            jobs.extend(chunks.map(|chunk| Job {
                round,
                engine,
                chunk,
            }));
        }
    }
    jobs
}

/// The patch times a child printed, one integer per line.
pub fn times(report: &[u8]) -> io::Result<Vec<i64>> {
    let text = std::str::from_utf8(report).map_err(|_| broken("patch times are not text"))?;
    text.lines().map(int).collect()
}

/// What the driver observed around one child.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Observed {
    /// Total length of the store's files after the patches.
    pub stored: u64,
    /// Blocks the kernel wrote for the child.
    pub blocks: i64,
}

/// The CSV rows of one trial: one per patch.
pub fn rows(job: Job, work: &Workload, seen: Observed, times: &[i64]) -> Vec<Vec<String>> {
    work.offsets
        .iter()
        .zip(times)
        .enumerate()
        .map(|(op, (offset, ns))| {
            vec![
                job.round.to_string(),
                job.engine.to_owned(),
                TOTAL.to_string(),
                PATCH.to_string(),
                job.chunk.to_string(),
                work.digest.clone(),
                seen.stored.to_string(),
                seen.blocks.to_string(),
                op.to_string(),
                offset.to_string(),
                ns.to_string(),
            ]
        })
        .collect()
}

fn run(args: &[String]) -> io::Result<()> {
    let [rust, native, output] = args else {
        return Err(usage(&ENTRY));
    };
    let programs = Programs { rust, native };
    let root = scratch_root()?;
    let mut out = csv(Path::new(output), HEADER)?;
    let jobs = schedule();
    for round in jobs.chunk_by(|a, b| a.round == b.round) {
        let work = workload(round[0].round);
        for &job in round {
            let dir = scratch(&root)?;
            let child = Trial::new(programs.of(job.engine, &NATIVE))
                .arg(job.engine)
                .arg(dir.path())
                .args([job.chunk, TOTAL, PATCH].map(|n| n.to_string()))
                .limit(LIMIT);
            let before = output_blocks_of_children()?;
            let report = child.exchange(&work.input)?;
            let times = times(&report)?;
            let seen = Observed {
                blocks: output_blocks_of_children()? - before,
                stored: stored_bytes(dir.path())?,
            };
            if times.len() != PATCHES || child.exchange(b"")? != work.expected {
                return Err(broken(format!(
                    "round {} {} chunk {}: wrong patch count or reopened content",
                    job.round, job.engine, job.chunk
                )));
            }
            for row in rows(job, &work, seen, &times) {
                out.row(&row)?;
            }
            out.flush()?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_workload_replays_the_archived_bytes() {
        // Digests and offsets from CPython 3.14 running the generator this
        // function replaces; the first digest is also in the archived CSV.
        let work = workload(0);
        assert_eq!(
            work.digest,
            "3d7d97f52a822102cc84f8b7becd7a0e99c8e6639291814b3ad44cef4025a0fd"
        );
        assert_eq!(work.offsets[..3], [909_312, 356_352, 618_496]);
        assert_eq!(work.input.len(), TOTAL + PATCHES * (8 + PATCH));
        let expected: String = Sha256::digest(&work.expected)
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        assert_eq!(
            expected,
            "9dc9f48d5a2cd597f10e555cdced8c66d1a60be105608c7b1383540d059682b9"
        );
        let later = workload(7);
        assert_eq!(
            later.digest,
            "c277a156cfcad42a7e34f8b8b8356229c4e35b6425197624f79ae3f674154928"
        );
        assert_eq!(later.offsets[..3], [811_008, 704_512, 503_808]);
        let mut distinct = later.offsets.clone();
        distinct.sort_unstable();
        distinct.dedup();
        assert_eq!(distinct.len(), PATCHES);
    }

    #[test]
    fn engines_rotate_and_layouts_alternate() {
        let jobs = schedule();
        assert_eq!(jobs.len(), 10 * 5 * 2);
        assert_eq!(
            (jobs[0].engine, jobs[0].chunk, jobs[1].chunk),
            ("pc", PATCH, TOTAL)
        );
        assert_eq!((jobs[10].engine, jobs[10].chunk), ("sqlite", TOTAL));
        assert_eq!((jobs[50].round, jobs[50].engine), (5, "pc"));
    }

    #[test]
    fn rows_pair_offsets_with_times() {
        let job = Job {
            round: 1,
            engine: "redb",
            chunk: TOTAL,
        };
        let work = Workload {
            input: Vec::new(),
            expected: Vec::new(),
            offsets: vec![8192, 0],
            digest: "ab".to_owned(),
        };
        let seen = Observed {
            stored: 77,
            blocks: 16,
        };
        let found = rows(job, &work, seen, &times(b"500\n600\n").unwrap());
        assert_eq!(
            found[1],
            [
                "1", "redb", "1048576", "4096", "1048576", "ab", "77", "16", "1", "0", "600"
            ]
        );
        assert!(times(b"5\nx\n").is_err());
        assert!(times(b"").unwrap().is_empty());
    }
}
