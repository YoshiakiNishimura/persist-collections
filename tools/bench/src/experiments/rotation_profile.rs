//! Where the time of a redo-log rotation goes, from an instrumented private
//! build of the `five` example. Run from `tools/bench` on Linux with `TMPDIR`
//! on a native filesystem and `CARGO_TARGET_DIR` naming a separate directory.
//! The timers add work to the writer; use the normal build for end-to-end
//! numbers.
use super::{
    Entry,
    checked::{int, ints, require},
    csv,
    instrumented::{self, ROTATION_KEYS, locate, replace_once, written},
    usage,
};
use crate::{
    process::{Environment, Trial, scratch, scratch_root},
    workload::{STEPS, mixed_keys, payload},
};
use std::{collections::BTreeSet, io, path::Path, time::Duration};

pub const ENTRY: Entry = Entry {
    name: "rotation-profile",
    usage: "<output.csv> [split]",
    run,
};

const STAGES: &str =
    "round,width,step,join_ns,refresh_ns,pin_ns,open_ns,clone_ns,spawn_ns,append_ns";
const SPLIT: &str = "round,width,step,rotated,write_ns,sync_ns,append_ns";
/// Seeds of the mixed trace; the round column is the seed plus one.
const SEEDS: u64 = 12;
/// Reads per write: read-your-write only, and the two widths of the archive.
const WIDTHS: [usize; 3] = [1, 19, 99];
/// The redo-log source the timers go into, relative to the repository root.
const REDO: &str = "src/durable_bplus_tree/redo.rs";
/// A trace runs for well under a second; two minutes ends a hung writer.
const TRACE_LIMIT: Duration = Duration::from_secs(120);
/// Stage intervals a rotation reports, and intervals a split put reports.
const STAGE_COUNT: usize = 7;

// The first statement after each rotation stage, in source order, and the
// name of the variable that records the stage's end. "pin" covers taking the
// frozen view and choosing the spare's storage, "open" the construction of
// the successor segment, "clone" the hand-over of the sealed segment and
// "spawn" the start of the publishing thread.
const STAGE_MARKS: [(&str, &str); 4] = [
    ("let newer =", "pin"),
    ("let dir = self.dir.clone();", "open"),
    ("self.worker = Some", "clone"),
    ("self.epoch = next;", "spawn"),
];

const CELLS: &str = "
std::thread_local! {
    static IO_PARTS: std::cell::Cell<(u128,u128)> = const {std::cell::Cell::new((0,0))};
}
std::thread_local! {
    static MARKS: std::cell::Cell<Option<[u128;6]>> = const { std::cell::Cell::new(None) };
    static REFRESH: std::cell::Cell<u128> = const { std::cell::Cell::new(0) };
}
";

/// The redo-log source with timers around the rotation stages. With `split`
/// it instead reports, for every put, the log write and the sync after it.
///
/// # Errors
///
/// When the source no longer has a line this edit is anchored on.
pub fn inject(source: &str, split: bool) -> io::Result<String> {
    let start = locate(source, "    fn finish(&mut self)", 0)?;
    let stop = locate(source, "    /// Sync independent puts", start)?;
    let mut region = source[start..stop].to_owned();
    region = replace_once(
        &region,
        "self.active.tree.refresh()?;",
        "let mark=std::time::Instant::now();
                self.active.tree.refresh()?;
                REFRESH.set(mark.elapsed().as_nanos());",
    )?;
    region = replace_once(
        &region,
        "let previous = self.finish()?;",
        "REFRESH.set(0);
        let clock=std::time::Instant::now();
        let previous = self.finish()?;
        let finish=clock.elapsed().as_nanos();",
    )?;
    for (token, name) in STAGE_MARKS {
        let timed = format!("let {name}_end=clock.elapsed().as_nanos();\n        {token}");
        region = replace_once(&region, token, &timed)?;
    }
    region = replace_once(
        &region,
        "self.epoch = next;",
        "MARKS.set(Some([finish-REFRESH.get(), REFRESH.get(), pin_end-finish,
            open_end-pin_end, clone_end-open_end, spawn_end-clone_end]));
        self.epoch = next;",
    )?;
    region = replace_once(
        &region,
        "self.active.append(key, value, frame)",
        "let mark=std::time::Instant::now();
        let result=self.active.append(key,value,frame);
        if let Some(parts)=MARKS.take() {
            let append=mark.elapsed().as_nanos();
            eprintln!(\"{},{},{},{},{},{},{}\",parts[0],parts[1],parts[2],parts[3],parts[4],parts[5],append);
        }
        result",
    )?;
    let mut before = source[..start].to_owned();
    if split {
        before = replace_once(
            &before,
            "self.log\n            .write_all(physical)",
            "let begin=std::time::Instant::now();
        let result=self.log.write_all(physical);
        let write=begin.elapsed().as_nanos();
        let barrier=std::time::Instant::now();
        result",
        )?;
        let token = "self.end += bytes.len() as u64;";
        let recorded = format!(
            "IO_PARTS.set((write,barrier.elapsed().as_nanos()));
        {token}"
        );
        before = replace_once(&before, token, &recorded)?;
        let from = locate(&region, "if let Some(parts)=MARKS.take()", 0)?;
        let to = locate(&region, "        result", from)?;
        region = format!(
            "{}
        let append=mark.elapsed().as_nanos();
        let (write,sync)=IO_PARTS.take();
        eprintln!(\"{{}},{{}},{{}},{{}}\", MARKS.take().is_some() as u8,write,sync,append);
        {}",
            &region[..from],
            &region[to..]
        );
    }
    Ok(format!("{before}{region}{}{CELLS}", &source[stop..]))
}

/// One trace per seed and width; the width order alternates by seed.
pub fn schedule() -> Vec<(u64, usize)> {
    (0..SEEDS)
        .flat_map(|seed| {
            let mut widths = WIDTHS;
            if seed % 2 == 1 {
                widths.reverse();
            }
            widths.map(|width| (seed, width))
        })
        .collect()
}

/// Rows for one trace, after the round and width columns. `puts` are the
/// writer's per-step lines, whose first field is the whole put in
/// nanoseconds; `marks` are the timer lines. A rotation is predicted from the
/// trace alone and every prediction must meet a timer line.
///
/// # Errors
///
/// When the put lines are not one per step, a timer line is missing, surplus or malformed, or its
/// stages take longer than the put they belong to.
pub fn rows(
    trace: &[u64],
    width: usize,
    puts: &[&str],
    marks: &[&str],
    split: bool,
) -> io::Result<Vec<Vec<String>>> {
    require(puts.len() == STEPS + 1, || {
        format!(
            "expected a header and {STEPS} put lines, got {}",
            puts.len()
        )
    })?;
    let mut marks = marks.iter();
    let mut pending = BTreeSet::new();
    let mut out = Vec::new();
    for (step, key) in (1..).zip(written(trace, width)) {
        let rotate = pending.len() == ROTATION_KEYS && !pending.contains(&key);
        if split || rotate {
            let put = int(puts[step].split(',').next().unwrap_or(""))?;
            let line = marks
                .next()
                .ok_or_else(|| io::Error::other(format!("no timer line for step {step}")))?;
            let parts = ints(line)?;
            if split {
                let &[flag, write, sync, append] = parts.as_slice() else {
                    return Err(io::Error::other(format!("malformed timer line {line:?}")));
                };
                require(
                    flag == i128::from(rotate)
                        && 0 < write + sync
                        && write + sync <= append
                        && append <= put,
                    || format!("step {step}: timer line {line:?} against a put of {put} ns"),
                )?;
            } else {
                require(
                    parts.len() == STAGE_COUNT && parts.iter().sum::<i128>() <= put,
                    || format!("step {step}: timer line {line:?} against a put of {put} ns"),
                )?;
            }
            let mut row = vec![step.to_string()];
            row.extend(parts.iter().map(i128::to_string));
            out.push(row);
        }
        if rotate {
            pending.clear();
        }
        pending.insert(key);
    }
    require(marks.next().is_none(), || {
        "more timer lines than predicted".to_owned()
    })?;
    Ok(out)
}

fn run(args: &[String]) -> io::Result<()> {
    let (output, split) = match args {
        [output] => (output, false),
        [output, mode] if mode == "split" => (output, true),
        _ => return Err(usage(&ENTRY)),
    };
    let root = scratch_root()?;
    let work = scratch(&root)?;
    instrumented::copy(work.path())?;
    instrumented::rewrite(&work.path().join(REDO), |source| inject(source, split))?;
    let binary = instrumented::build(work.path())?;
    let env = Environment::inherited();
    let mut out = csv(Path::new(output), if split { SPLIT } else { STAGES })?;
    for (seed, width) in schedule() {
        let trace = mixed_keys(seed, width);
        let finished = {
            let dir = scratch(&root)?;
            Trial::new(&binary)
                .arg("move")
                .arg(dir.path())
                .args([&width.to_string(), "points"])
                .env(&env)
                .input(payload(&trace))
                .limit(TRACE_LIMIT)
                .check()?
        };
        let marks: Vec<&str> = finished.stderr.lines().collect();
        for row in rows(&trace, width, &finished.lines(), &marks, split)? {
            let mut fields = vec![(seed + 1).to_string(), width.to_string()];
            fields.extend(row);
            out.row(&fields)?;
        }
    }
    out.flush()
}

#[cfg(test)]
mod tests {
    use super::*;
    fn trace() -> Vec<u64> {
        // Width 1: steps write keys 0, 1, 2, ...; step 33 meets a full log.
        (0..STEPS as u64).flat_map(|key| [key, key]).collect()
    }

    fn puts() -> Vec<String> {
        std::iter::once("header".to_owned())
            .chain((0..STEPS).map(|_| "1000,5".to_owned()))
            .collect()
    }

    #[test]
    fn pairs_predicted_rotations_with_timer_lines() {
        let puts = puts();
        let puts: Vec<&str> = puts.iter().map(String::as_str).collect();
        let marks = ["1,2,3,4,5,6,7"; 3];
        let stages = rows(&trace(), 1, &puts, &marks, false).unwrap();
        assert_eq!(stages.len(), 3);
        assert_eq!(stages[0].join(","), "33,1,2,3,4,5,6,7");
        assert_eq!(stages[2][0], "97");
        assert!(rows(&trace(), 1, &puts, &marks[..2], false).is_err());
        assert!(rows(&trace(), 1, &puts, &["1,2,3,4,5,6,999"; 3], false).is_err());
        let split: Vec<String> = (1..=STEPS)
            .map(|step| format!("{},3,4,9", u8::from(step % 32 == 1 && step > 1)))
            .collect();
        let split: Vec<&str> = split.iter().map(String::as_str).collect();
        let io = rows(&trace(), 1, &puts, &split, true).unwrap();
        assert_eq!(
            (io.len(), io[32].join(",")),
            (STEPS, "33,1,3,4,9".to_owned())
        );
        assert!(rows(&trace(), 1, &puts, &split[1..], true).is_err());
    }

    #[test]
    fn schedule_alternates_width_order() {
        let jobs = schedule();
        assert_eq!(jobs.len(), 36);
        assert_eq!(jobs[..4], [(0, 1), (0, 19), (0, 99), (1, 99)]);
    }

    /// The shape of the redo-log source the timers were written for.
    const SOURCE: &str = "impl Log {
    fn write(&mut self) {
        self.log
            .write_all(physical)?;
        self.end += bytes.len() as u64;
    }
    fn finish(&mut self) {
                self.active.tree.refresh()?;
    }
    fn rotate(&mut self) {
        let previous = self.finish()?;
        let newer = 1;
        let dir = self.dir.clone();
        self.worker = Some(3);
        self.epoch = next;
    }
    fn put(&mut self) {
        self.active.append(key, value, frame)
    }
    /// Sync independent puts
}
";

    #[test]
    fn timers_need_every_marker_once() {
        let stages = inject(SOURCE, false).unwrap();
        assert!(stages.ends_with(CELLS) && !stages.contains("IO_PARTS.set"));
        for name in ["pin_end", "open_end", "clone_end", "spawn_end"] {
            assert_eq!(stages.matches(&format!("let {name}=")).count(), 1);
        }
        assert!(stages.contains("spawn_end-clone_end]));\n        self.epoch = next;"));
        let split = inject(SOURCE, true).unwrap();
        assert!(split.contains("IO_PARTS.set((write,barrier.elapsed().as_nanos()));"));
        assert!(
            split.contains(
                "MARKS.take().is_some() as u8,write,sync,append);\n                result"
            )
        );
        assert!(!split.contains("if let Some(parts)=MARKS.take()"));
        // A source that moved a marker is refused.
        assert!(inject(&SOURCE.replace("let dir =", "let path ="), false).is_err());
        assert!(
            inject(
                &SOURCE.replace(
                    "        let newer = 1;",
                    "        let newer = 1;\n        let newer = 1;"
                ),
                false
            )
            .is_err()
        );
    }

    /// The timers must fit the library as it is now. A change to the redo
    /// log that moves a marker fails here, not at the next profiling run.
    #[test]
    fn timers_fit_the_current_redo_log() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(REDO);
        let source = std::fs::read_to_string(path).unwrap();
        for split in [false, true] {
            let timed = inject(&source, split).unwrap();
            assert!(timed.len() > source.len());
        }
    }
}
