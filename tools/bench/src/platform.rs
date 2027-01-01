//! Operating-system facilities that confine or disturb a measured child.
//!
//! A driver states what it needs as a value: a memory cap, a CPU pin, a file
//! size limit. This module turns the value into the words placed in front of
//! a command, or into a change applied to the child before it starts. The
//! driver never names `systemd-run`, `taskset` or a control-group file, so
//! its schedule, command lines and parsing can be exercised with the
//! unconfined strategies on a machine that offers none of these.
use std::{io, path::Path, process::Command};

/// Ordered `NAME=value` assignments handed to `/usr/bin/env` in front of a
/// measured program. A transient service does not inherit the caller's
/// environment, so every switch travels on the command line. Setting a name
/// again keeps its position, as a Python `dict` does; the archived command
/// lines were built that way.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Assignments(Vec<(String, String)>);

impl Assignments {
    pub fn new() -> Self {
        Self::default()
    }

    /// Assign `name`, in place when it is already present, else at the end.
    #[expect(
        clippy::needless_pass_by_value,
        reason = "callers pass literals and numbers; a reference would add a borrow at each of 70 calls"
    )]
    pub fn set(&mut self, name: &str, value: impl ToString) -> &mut Self {
        let value = value.to_string();
        match self.0.iter_mut().find(|(known, _)| known == name) {
            Some(entry) => entry.1 = value,
            None => self.0.push((name.to_owned(), value)),
        }
        self
    }

    /// Assign every pair of `other` in its order.
    pub fn merge(&mut self, other: &Assignments) -> &mut Self {
        for (name, value) in &other.0 {
            self.set(name, value);
        }
        self
    }

    pub fn remove(&mut self, name: &str) -> &mut Self {
        self.0.retain(|(known, _)| known != name);
        self
    }

    pub fn get(&self, name: &str) -> Option<&str> {
        self.0
            .iter()
            .find(|(known, _)| known == name)
            .map(|(_, value)| value.as_str())
    }

    /// Put an assignment before all others.
    #[expect(
        clippy::needless_pass_by_value,
        reason = "callers pass literals and numbers; a reference would add a borrow at each of 70 calls"
    )]
    pub fn lead(&mut self, name: &str, value: impl ToString) -> &mut Self {
        self.0.insert(0, (name.to_owned(), value.to_string()));
        self
    }

    /// Add an assignment after all others, even when the name is present.
    #[expect(
        clippy::needless_pass_by_value,
        reason = "callers pass literals and numbers; a reference would add a borrow at each of 70 calls"
    )]
    pub fn trail(&mut self, name: &str, value: impl ToString) -> &mut Self {
        self.0.push((name.to_owned(), value.to_string()));
        self
    }

    /// `NAME=value` words in order.
    pub fn words(&self) -> Vec<String> {
        self.0
            .iter()
            .map(|(name, value)| format!("{name}={value}"))
            .collect()
    }

    pub fn pairs(&self) -> impl Iterator<Item = (&str, &str)> {
        self.0.iter().map(|(n, v)| (n.as_str(), v.as_str()))
    }
}

/// The program that applies [`Assignments`]. The absolute path keeps a
/// transient service from resolving another `env` through its own `PATH`.
pub const ENV: &str = "/usr/bin/env";

/// Which CPUs a child may run on.
#[derive(Clone, Debug, PartialEq)]
pub enum Pin {
    /// Whatever the caller is allowed.
    Inherited,
    /// A CPU list in `taskset -c` syntax, such as `3` or `0-7`.
    Cpus(String),
}

impl Pin {
    /// Words placed in front of the command to pin it.
    pub fn prefix(&self) -> Vec<String> {
        match self {
            Self::Inherited => Vec::new(),
            Self::Cpus(list) => ["taskset", "-c", list].map(str::to_owned).to_vec(),
        }
    }
}

/// How the memory of one probe is bounded.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum MemoryCap {
    /// No bound. The probe stays in the caller's control group and the
    /// counters a capped probe would report are printed as zero.
    Unbounded,
    /// A transient service of the systemd user manager with a hard limit and
    /// no swap. Needs Linux control groups v2 with the memory controller
    /// delegated to the user manager.
    UserService,
}

/// What the shell around a capped probe does besides running it.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Report {
    /// Optionally read every file below a directory first, so the files are
    /// cached and charged to the group; afterwards print the group's peak
    /// memory, its `max` and `oom_kill` event counts and its cached file
    /// bytes, one per line. Arguments: limit, directory or `-`, command.
    Charges,
    /// Print the wall time of the command in nanoseconds and the group's
    /// `oom_kill` count, one per line. Arguments: limit, command.
    Elapsed,
}

// Each script first proves it runs under the requested cap: a service that
// silently lacked the limit would measure an unconstrained machine. The shell
// stays in the group until the engine has exited, because the counters
// disappear with the group. The texts are those of the archived runs.
const CAPPED_CHARGES: &str = r#"
set -eu
cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
test "$(cat "$cg/memory.max")" = "$1"
test "$(cat "$cg/memory.swap.max")" = 0
if test "$2" != "-"; then
    find "$2" -type f -exec cat {} + >/dev/null
fi
shift 2
"$@"
cat "$cg/memory.peak"
awk '$1=="max" || $1=="oom_kill" {print $2}' "$cg/memory.events"
awk '$1=="file" {print $2}' "$cg/memory.stat"
"#;

const CAPPED_ELAPSED: &str = r#"
set -eu
cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
test "$(cat "$cg/memory.max")" = "$1"
test "$(cat "$cg/memory.swap.max")" = 0
shift
start=$(date +%s%N)
"$@"
echo $(($(date +%s%N)-start))
awk '$1=="oom_kill" {print $2}' "$cg/memory.events"
"#;

// The same line protocol without a group to read: four and one zero.
const FREE_CHARGES: &str = r#"
set -eu
if test "$2" != "-"; then
    find "$2" -type f -exec cat {} + >/dev/null
fi
shift 2
"$@"
echo 0
echo 0
echo 0
echo 0
"#;

const FREE_ELAPSED: &str = r#"
set -eu
shift
start=$(date +%s%N)
"$@"
echo $(($(date +%s%N)-start))
echo 0
"#;

/// The name the shell reports as `$0` in its own error messages.
const SHELL_NAME: &str = "probe";

impl MemoryCap {
    /// Words that start the following command under a cap of `bytes`.
    pub fn prefix(self, bytes: u64) -> Vec<String> {
        match self {
            Self::Unbounded => Vec::new(),
            Self::UserService => [
                "systemd-run",
                "--user",
                "--quiet",
                "--pipe",
                "--wait",
                "-p",
                &format!("MemoryMax={bytes}"),
                "-p",
                "MemorySwapMax=0",
            ]
            .map(str::to_owned)
            .to_vec(),
        }
    }

    /// The shell that runs inside the cap, up to and including the limit it
    /// verifies. The caller appends the script's remaining arguments.
    pub fn shell(self, report: Report, bytes: u64) -> Vec<String> {
        let script = match (self, report) {
            (Self::UserService, Report::Charges) => CAPPED_CHARGES,
            (Self::UserService, Report::Elapsed) => CAPPED_ELAPSED,
            (Self::Unbounded, Report::Charges) => FREE_CHARGES,
            (Self::Unbounded, Report::Elapsed) => FREE_ELAPSED,
        };
        ["bash", "-c", script, SHELL_NAME, &bytes.to_string()]
            .map(str::to_owned)
            .to_vec()
    }
}

/// Lines a [`Report`] appends after the command's own output.
impl Report {
    pub const fn lines(self) -> usize {
        match self {
            Self::Charges => 4,
            Self::Elapsed => 2,
        }
    }
}

/// Let the child create no file longer than `bytes`, and make a write past
/// the limit fail with an error instead of the default fatal signal. This is
/// how a full disk is imitated for one process.
#[cfg(unix)]
pub fn limit_file_size(command: &mut Command, bytes: u64) {
    use std::os::unix::process::CommandExt;
    // SAFETY: the closure runs in the forked child before `exec`. It calls
    // only `signal` and `setrlimit`, which are async-signal-safe, and
    // allocates nothing unless one of them fails.
    unsafe {
        command.pre_exec(move || {
            if libc::signal(libc::SIGXFSZ, libc::SIG_IGN) == libc::SIG_ERR {
                return Err(io::Error::last_os_error());
            }
            let limit = libc::rlimit {
                rlim_cur: bytes as libc::rlim_t,
                rlim_max: bytes as libc::rlim_t,
            };
            if libc::setrlimit(libc::RLIMIT_FSIZE, &raw const limit) != 0 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
}

/// How a child that may have been stopped from outside ended.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Ending {
    Completed,
    /// Ended by the kill signal, which a process cannot catch: the closest
    /// imitation of power loss that leaves the page cache intact.
    Killed,
    /// Any other exit code or signal.
    Failed,
}

#[cfg(unix)]
pub fn ending(status: std::process::ExitStatus) -> Ending {
    use std::os::unix::process::ExitStatusExt;
    if status.success() {
        Ending::Completed
    } else if status.signal() == Some(libc::SIGKILL) {
        Ending::Killed
    } else {
        Ending::Failed
    }
}

/// The strongest setting of the system `gzip`, which is also the default of
/// the Python `gzip` module that wrote the archived traces.
const GZIP_LEVEL: &str = "-9";

/// Replace `path` by `path.gz` with the system `gzip`. Call it after the
/// last measured child has exited, so compression never shares the machine
/// with a measurement.
///
/// # Errors
///
/// When `gzip` cannot be started or exits with a failure.
pub fn compress(path: &Path) -> io::Result<()> {
    let status = Command::new("gzip")
        .args([GZIP_LEVEL, "-f", "--"])
        .arg(path)
        .status()?;
    if status.success() {
        Ok(())
    } else {
        Err(io::Error::other(format!(
            "gzip {} failed with {status}",
            path.display()
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn assignments_keep_first_position() {
        let mut env = Assignments::new();
        env.set("A", 1).set("B", 2).set("A", 3);
        assert_eq!(env.words(), ["A=3", "B=2"]);
        let mut more = Assignments::new();
        more.set("B", "x").set("C", "y");
        env.merge(&more).remove("A").set("A", 4);
        assert_eq!(env.words(), ["B=x", "C=y", "A=4"]);
        env.lead("Z", 0).trail("B", "again");
        assert_eq!(env.words(), ["Z=0", "B=x", "C=y", "A=4", "B=again"]);
        assert_eq!(env.get("C"), Some("y"));
    }

    #[test]
    fn strategies_become_command_prefixes() {
        assert!(Pin::Inherited.prefix().is_empty());
        assert_eq!(Pin::Cpus("0-3".into()).prefix(), ["taskset", "-c", "0-3"]);
        assert!(MemoryCap::Unbounded.prefix(1 << 20).is_empty());
        let capped = MemoryCap::UserService.prefix(1 << 20);
        assert_eq!(capped[0], "systemd-run");
        assert_eq!(
            capped[5..],
            ["-p", "MemoryMax=1048576", "-p", "MemorySwapMax=0"]
        );
        let shell = MemoryCap::UserService.shell(Report::Charges, 7);
        assert_eq!((shell[0].as_str(), shell[1].as_str()), ("bash", "-c"));
        assert!(shell[2].contains("memory.peak") && shell[2].starts_with("\nset -eu\n"));
        assert_eq!(shell[3..], ["probe", "7"]);
    }

    /// The unconfined shells keep the line protocol of the capped ones.
    #[cfg(unix)]
    #[test]
    fn unbounded_shells_report_the_same_shape() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("data"), b"xyz").unwrap();
        for (report, extra) in [
            (Report::Charges, vec![dir.path().to_str().unwrap()]),
            (Report::Elapsed, vec![]),
        ] {
            let output = Command::new("bash")
                .args(&MemoryCap::Unbounded.shell(report, 1)[1..])
                .args(extra)
                .args(["echo", "ran"])
                .output()
                .unwrap();
            let text = String::from_utf8(output.stdout).unwrap();
            let lines: Vec<&str> = text.lines().collect();
            assert!(output.status.success(), "{:?}", output.stderr);
            assert_eq!(lines.len(), 1 + report.lines());
            assert_eq!(lines[0], "ran");
            assert!(lines[1..].iter().all(|l| l.parse::<u64>().is_ok()));
        }
    }

    #[cfg(unix)]
    #[test]
    fn file_size_limit_truncates_and_fails_the_writer() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("grown");
        let mut writer = Command::new("sh");
        writer
            .arg("-c")
            .arg("head -c 100 /dev/zero > \"$0\"")
            .arg(&path)
            .stderr(std::process::Stdio::null());
        limit_file_size(&mut writer, 10);
        let status = writer.status().unwrap();
        assert_eq!(ending(status), Ending::Failed);
        assert_eq!(fs::metadata(&path).unwrap().len(), 10);
        let mut sleeper = Command::new("sleep").arg("30").spawn().unwrap();
        sleeper.kill().unwrap();
        assert_eq!(ending(sleeper.wait().unwrap()), Ending::Killed);
        assert_eq!(
            ending(Command::new("true").status().unwrap()),
            Ending::Completed
        );
    }

    #[cfg(unix)]
    #[test]
    fn compresses_in_place() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("trace.raw.csv");
        fs::write(&path, "a,b\n1,2\n").unwrap();
        compress(&path).unwrap();
        assert!(!path.exists());
        let text = Command::new("gzip")
            .arg("-dc")
            .arg(dir.path().join("trace.raw.csv.gz"))
            .output()
            .unwrap();
        assert_eq!(text.stdout, b"a,b\n1,2\n");
    }
}
