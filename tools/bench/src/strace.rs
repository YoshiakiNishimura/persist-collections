//! Observing a child's system calls with `strace` (Linux).
//!
//! Tracing slows the child, so a traced run yields counts and per-call
//! durations only; throughput comes from separate untraced runs. A tracer is
//! a plain value: the options placed before the measured command. Reading
//! the trace is a pure function of the text `strace` wrote to standard error,
//! so it is tested here without running `strace`.
//!
//! The measured programs print `BEGIN-UPDATES` and `END-UPDATES` on standard
//! error around the phase of interest; only calls between the markers count.
use crate::process::Trial;
use std::ffi::OsStr;

/// The program that must be on `PATH`.
const STRACE: &str = "strace";
/// Marker a measured program prints before its update phase.
const BEGIN: &str = "BEGIN-UPDATES";
/// Marker a measured program prints after its update phase.
const END: &str = "END-UPDATES";

/// How to trace: the options before the measured command.
#[derive(Clone, Copy, Debug)]
pub struct Tracer {
    options: &'static [&'static str],
}

/// Count the calls that make data durable or visible: syncs, writes, renames
/// and opens. Follows threads and children, prints no attach notices and
/// keeps 32 bytes of each string, enough to tell the marker lines apart.
pub const COUNT_CALLS: Tracer = Tracer {
    options: &[
        "-f",
        "-qq",
        "-s",
        "32",
        "-e",
        "trace=fsync,fdatasync,write,writev,pwrite64,pwritev,rename,renameat,renameat2,openat",
    ],
};

/// Time each sync: `-T` appends the seconds spent in a call and `-y` prints
/// the path behind a descriptor. The seccomp filter stops the child only at
/// traced calls, which keeps the other calls at native speed.
pub const TIME_SYNCS: Tracer = Tracer {
    options: &[
        "-f",
        "--seccomp-bpf",
        "-qq",
        "-T",
        "-y",
        "-e",
        "trace=write,fsync,fdatasync",
    ],
};

impl Tracer {
    /// The child that runs `program` under this tracer. Arguments of the
    /// measured program are added to the returned trial.
    pub fn wrap(&self, program: impl AsRef<OsStr>) -> Trial {
        Trial::new(STRACE).args(self.options).arg(program)
    }
}

/// The part of a trace between the last begin marker and the end marker that
/// follows it. `None` when the child never printed the begin marker.
pub fn updates(trace: &str) -> Option<&str> {
    let (_, after) = trace.rsplit_once(BEGIN)?;
    Some(after.split(END).next().unwrap_or(after))
}

fn word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Names of the calls a text starts: each maximal run of word characters
/// that is directly followed by `(`, with the byte offset after the `(`.
fn calls(text: &str) -> impl Iterator<Item = (&str, usize)> {
    let mut rest = 0;
    std::iter::from_fn(move || {
        loop {
            let start = rest + text[rest..].find(word)?;
            let end = text[start..]
                .find(|c| !word(c))
                .map_or(text.len(), |n| start + n);
            rest = end;
            if text[end..].starts_with('(') {
                return Some((&text[start..end], end + 1));
            }
        }
    })
}

const SYNCS: [&str; 2] = ["fsync", "fdatasync"];
const WRITES: [&str; 4] = ["write", "writev", "pwrite64", "pwritev"];
const RENAMES: [&str; 3] = ["rename", "renameat", "renameat2"];
const OPENS: [&str; 1] = ["openat"];
/// Calls whose return value is a number of bytes written. `pwrite` is the C
/// library name; `strace` prints the system call `pwrite64`, and both count.
const SIZED_WRITES: [&str; 5] = ["write", "writev", "pwrite", "pwritev", "pwrite64"];
/// How `strace -f` starts the second half of a call another thread interrupted.
const RESUMED: &str = "<... ";
const RESUMED_END: &str = " resumed>";

/// Call counts of one traced phase.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Counts {
    pub syncs: usize,
    pub writes: usize,
    pub renames: usize,
    pub opens: usize,
    /// Sum of the byte counts successful writes returned.
    pub write_bytes: u64,
}

impl Counts {
    /// Count the calls in a section of trace text. A call split by `-f` into
    /// an unfinished and a resumed line is counted once, where it starts.
    pub fn of(section: &str) -> Self {
        let count = |names: &[&str]| {
            calls(section)
                .filter(|(name, _)| names.contains(name))
                .count()
        };
        Self {
            syncs: count(&SYNCS),
            writes: count(&WRITES),
            renames: count(&RENAMES),
            opens: count(&OPENS),
            write_bytes: section.split('\n').filter_map(written).sum(),
        }
    }
}

/// The byte count a trace line reports for a write: the line starts or
/// resumes a write call and ends in `= <digits>`. Failed and unfinished
/// calls end differently and give `None`.
fn written(line: &str) -> Option<u64> {
    let started = calls(line)
        .filter(|(name, _)| SIZED_WRITES.contains(name))
        .map(|(_, after)| after)
        .next();
    let resumed = line.match_indices(RESUMED).find_map(|(at, _)| {
        let name = &line[at + RESUMED.len()..];
        SIZED_WRITES
            .iter()
            .find(|call| {
                name.strip_prefix(**call)
                    .is_some_and(|x| x.starts_with(RESUMED_END))
            })
            .map(|call| at + RESUMED.len() + call.len() + RESUMED_END.len())
    });
    let from = match (started, resumed) {
        (Some(a), Some(b)) => a.min(b),
        (a, b) => a.or(b)?,
    };
    let tail = line[from..].trim_end();
    let digits = tail.len() - tail.trim_end_matches(|c: char| c.is_ascii_digit()).len();
    let (result, number) = tail.split_at(tail.len() - digits);
    if digits == 0 || !result.ends_with("= ") {
        return None;
    }
    number.parse().ok()
}

/// One successful `fsync` in a trace made with [`TIME_SYNCS`].
#[derive(Clone, Debug, PartialEq)]
pub struct Sync {
    /// The path `-y` printed for the descriptor.
    pub path: String,
    /// The seconds `-T` printed for the call, as text.
    pub seconds: String,
}

/// Every `fsync(<fd><<path>>) = 0 <<seconds>>` of a section, in order.
pub fn syncs(section: &str) -> Vec<Sync> {
    const CALL: &str = "fsync(";
    let mut out = Vec::new();
    let mut rest = section;
    while let Some(at) = rest.find(CALL) {
        let after = &rest[at + CALL.len()..];
        match sync(after) {
            Some((found, left)) => {
                out.push(found);
                rest = left;
            }
            None => rest = after,
        }
    }
    out
}

/// Parse `<fd><<path>>) = 0 <<seconds>>` and return what follows it.
fn sync(text: &str) -> Option<(Sync, &str)> {
    let digit = |c: char| c.is_ascii_digit();
    let text = text
        .strip_prefix(digit)?
        .trim_start_matches(digit)
        .strip_prefix('<')?;
    let (path, text) = text.split_once('>')?;
    let text = text.strip_prefix(')')?;
    let text = text
        .strip_prefix(char::is_whitespace)?
        .trim_start()
        .strip_prefix("= 0 <")?;
    let clock = |c: char| c.is_ascii_digit() || c == '.';
    let length = text.find(|c| !clock(c))?;
    let (seconds, text) = text.split_at(length);
    if path.is_empty() || seconds.is_empty() {
        return None;
    }
    Some((
        Sync {
            path: path.to_owned(),
            seconds: seconds.to_owned(),
        },
        text.strip_prefix('>')?,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    const TRACE: &str = "\
[pid 7] write(2, \"BEGIN-UPDATES\\n\", 14) = 14
[pid 7] openat(AT_FDCWD, \"/data/pages.0\", O_RDWR) = 5
[pid 7] pwrite64(5, \"abc\", 3, 0) = 3
[pid 8] writev(6, [{iov_base=\"x = 9\", iov_len=5}], 1 <unfinished ...>
[pid 7] fsync(5)                         = 0
[pid 8] <... writev resumed>)            = 5
[pid 7] write(9, \"zz\", 2)               = -1 EAGAIN (Resource temporarily unavailable)
[pid 7] pwritev(5, [], 0, 0) = 0  \r
[pid 7] fdatasync(6) = 0
[pid 7] renameat2(AT_FDCWD, \"a\", AT_FDCWD, \"b\", 0) = 0
[pid 7] rename(\"b\", \"c\") = 0
[pid 7] my_write(1, \"no\", 2) = 2
[pid 7] write(2, \"END-UPDATES\\n\", 12) = 12
[pid 7] write(1, \"after\", 5) = 5
";

    #[test]
    fn counts_only_calls_between_the_markers() {
        let section = updates(TRACE).unwrap();
        assert!(section.starts_with("\\n\", 14) = 14"));
        assert!(section.ends_with("write(2, \""));
        assert_eq!(
            Counts::of(section),
            Counts {
                syncs: 2,
                // pwrite64, writev, the failed write, pwritev and the end marker's own write.
                writes: 5,
                renames: 2,
                opens: 1,
                // 3 + 5 + 0: the failed and the unfinished line report no bytes, and
                // the marker lines are cut before or after their results.
                write_bytes: 8,
            }
        );
        assert_eq!(updates("no marker"), None);
        // Only the last begin marker counts; a missing end marker keeps the rest.
        assert_eq!(updates("BEGIN-UPDATES a BEGIN-UPDATES b"), Some(" b"));
    }

    #[test]
    fn a_write_line_needs_a_numeric_result() {
        assert_eq!(written("write(1, \"a\", 1) = 1"), Some(1));
        assert_eq!(written("pwrite(1, \"a\", 1, 0) = 4096 "), Some(4096));
        assert_eq!(written("<... pwrite64 resumed>) = 7"), Some(7));
        assert_eq!(written("<... fsync resumed>) = 0"), None);
        assert_eq!(written("fsync(3) = 0"), None);
        assert_eq!(written("write(1, \"a\", 1) = ?"), None);
        assert_eq!(written("write(1, \"a\", 1) =1"), None);
        assert_eq!(written("x = 5 write(1"), None);
        assert_eq!(written("rewrite(1, \"a\", 1) = 1"), None);
    }

    #[test]
    fn timed_syncs_keep_path_and_duration() {
        let section = "\
fsync(5</data/pages.0>)           = 0 <0.001250>
write(2</dev/pts/0>, \"x\", 1) = 1 <0.000010>
fdatasync(6</data/log>) = 0 <0.5>
fsync(7</data/anchor>) = 0 <0.000300>
fsync(8</data/bad>) = -1 EIO (Input/output error) <0.000001>
fsync(9) = 0 <0.1>
";
        let found = syncs(section);
        assert_eq!(found.len(), 2);
        assert_eq!(
            (found[0].path.as_str(), found[0].seconds.as_str()),
            ("/data/pages.0", "0.001250")
        );
        assert_eq!(
            (found[1].path.as_str(), found[1].seconds.as_str()),
            ("/data/anchor", "0.000300")
        );
    }

    #[test]
    fn a_tracer_prefixes_the_measured_command() {
        let child = TIME_SYNCS.wrap("five").args(["pc", "/data/t", "1"]);
        assert_eq!(
            child.describe(),
            "strace -f --seccomp-bpf -qq -T -y -e trace=write,fsync,fdatasync five pc /data/t 1"
        );
        assert!(
            COUNT_CALLS
                .wrap("five")
                .describe()
                .starts_with("strace -f -qq -s 32 -e trace=fsync,")
        );
    }
}
