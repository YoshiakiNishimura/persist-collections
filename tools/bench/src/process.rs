//! Running one measured child and observing it from outside.
//!
//! The child times its own operations. This module only starts it, feeds it,
//! bounds its lifetime and reads counters the kernel keeps for it. The parent
//! blocks in `wait` while the child runs; a watchdog thread sleeps on a
//! channel until the deadline, so no polling competes with the child for CPU.
use crate::cast;
use std::{
    collections::BTreeMap,
    ffi::{OsStr, OsString},
    fs,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::{Child, Command, ExitStatus, Stdio},
    sync::mpsc,
    thread,
    time::Duration,
};

/// What a finished child left behind.
#[derive(Debug)]
pub struct Output {
    pub status: ExitStatus,
    pub stdout: String,
    pub stderr: String,
}

impl Output {
    pub fn lines(&self) -> Vec<&str> {
        self.stdout.lines().collect()
    }
}

/// One child process: a program, its arguments, environment and input.
#[derive(Clone, Debug)]
pub struct Trial {
    program: OsString,
    args: Vec<OsString>,
    env: Option<BTreeMap<OsString, OsString>>,
    input: Option<String>,
    limit: Option<Duration>,
}

impl Trial {
    pub fn new(program: impl AsRef<OsStr>) -> Self {
        Self {
            program: program.as_ref().to_owned(),
            args: Vec::new(),
            env: None,
            input: None,
            limit: None,
        }
    }

    #[must_use]
    pub fn arg(mut self, arg: impl AsRef<OsStr>) -> Self {
        self.args.push(arg.as_ref().to_owned());
        self
    }

    #[must_use]
    pub fn args<S: AsRef<OsStr>>(mut self, args: impl IntoIterator<Item = S>) -> Self {
        self.args
            .extend(args.into_iter().map(|a| a.as_ref().to_owned()));
        self
    }

    /// Replace the inherited environment with exactly this one.
    #[must_use]
    pub fn env(mut self, env: &Environment) -> Self {
        self.env = Some(env.0.clone());
        self
    }

    /// Text written to the child's standard input, then closed.
    #[must_use]
    pub fn input(mut self, text: impl Into<String>) -> Self {
        self.input = Some(text.into());
        self
    }

    /// Kill the child if it runs longer than this.
    #[must_use]
    pub fn limit(mut self, limit: Duration) -> Self {
        self.limit = Some(limit);
        self
    }

    pub fn command(&self) -> Command {
        let mut command = Command::new(&self.program);
        command.args(&self.args);
        if let Some(env) = &self.env {
            command.env_clear().envs(env);
        }
        command
    }

    /// The command line, for error messages.
    pub fn describe(&self) -> String {
        std::iter::once(&self.program)
            .chain(&self.args)
            .map(|part| part.to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join(" ")
    }

    /// Run to completion and capture both streams, whatever the exit status.
    ///
    /// # Errors
    ///
    /// When the child cannot be started, read or waited for, and when it outlives its time limit.
    ///
    /// # Panics
    ///
    /// When the thread that writes the child's input, or the one that reads
    /// its error stream, panicked.
    pub fn run(&self) -> io::Result<Output> {
        let mut command = self.command();
        command
            .stdin(if self.input.is_some() {
                Stdio::piped()
            } else {
                Stdio::null()
            })
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut child = command.spawn()?;
        let stdin = child.stdin.take();
        let input = self.input.clone();
        let feeder = thread::spawn(move || {
            if let (Some(mut pipe), Some(text)) = (stdin, input) {
                // A child that exits early closes the pipe; its status reports why.
                let _ = pipe.write_all(text.as_bytes());
            }
        });
        let errors = drain(child.stderr.take());
        let mut stdout = String::new();
        let guard = self.limit.map(|limit| Watchdog::start(&child, limit));
        let mut bytes = Vec::new();
        if let Some(mut pipe) = child.stdout.take() {
            pipe.read_to_end(&mut bytes)?;
        }
        stdout.push_str(&String::from_utf8_lossy(&bytes));
        let status = child.wait()?;
        let expired = guard.is_some_and(Watchdog::finish);
        feeder.join().expect("stdin writer");
        let stderr = errors.join().expect("stderr reader");
        if expired {
            return Err(io::Error::new(
                io::ErrorKind::TimedOut,
                format!("timed out: {}", self.describe()),
            ));
        }
        Ok(Output {
            status,
            stdout,
            stderr,
        })
    }

    /// Run and require success, as `subprocess.run(check=True)` does.
    ///
    /// # Errors
    ///
    /// As [`Trial::run`], and when the child exits with a failure. The message carries its standard
    /// error.
    pub fn check(&self) -> io::Result<Output> {
        let output = self.run()?;
        if output.status.success() {
            return Ok(output);
        }
        // Enough of the tail to show the cause without flooding the terminal.
        const TAIL: usize = 900;
        let start = output.stderr.len().saturating_sub(TAIL);
        let start = (start..=output.stderr.len())
            .find(|&i| output.stderr.is_char_boundary(i))
            .unwrap_or(0);
        Err(io::Error::other(format!(
            "{} failed with {}: {}",
            self.describe(),
            output.status,
            &output.stderr[start..]
        )))
    }
}

fn drain(pipe: Option<impl Read + Send + 'static>) -> thread::JoinHandle<String> {
    thread::spawn(move || {
        let mut bytes = Vec::new();
        if let Some(mut pipe) = pipe {
            let _ = pipe.read_to_end(&mut bytes);
        }
        String::from_utf8_lossy(&bytes).into_owned()
    })
}

/// Kills a child at its deadline unless told first that it finished.
struct Watchdog {
    done: mpsc::Sender<()>,
    thread: thread::JoinHandle<bool>,
}

impl Watchdog {
    fn start(child: &Child, limit: Duration) -> Self {
        let (done, wait) = mpsc::channel::<()>();
        let pid = child.id();
        let thread = thread::spawn(move || {
            let expired = wait.recv_timeout(limit) == Err(mpsc::RecvTimeoutError::Timeout);
            if expired {
                kill(pid);
            }
            expired
        });
        Self { done, thread }
    }

    /// True when the deadline passed and the child was killed.
    fn finish(self) -> bool {
        let _ = self.done.send(());
        self.thread.join().expect("watchdog")
    }
}

#[cfg(unix)]
fn kill(pid: u32) {
    // SAFETY: `kill` takes plain integers. The pid is our own unreaped child:
    // the parent calls `wait` only after this thread is told to stop or has fired.
    unsafe {
        libc::kill(pid as libc::pid_t, libc::SIGKILL);
    }
}

#[cfg(not(unix))]
fn kill(pid: u32) {
    let _ = Command::new("taskkill")
        .args(["/F", "/PID", &pid.to_string()])
        .status();
}

/// An explicit child environment. Measured programs read `PC_*` switches, so
/// a stray variable in the caller's shell would silently change an arm.
#[derive(Clone, Debug, Default)]
pub struct Environment(BTreeMap<OsString, OsString>);

impl Environment {
    /// The caller's environment as it is.
    pub fn inherited() -> Self {
        Self(std::env::vars_os().collect())
    }

    /// The caller's environment without any `PC_*` switch.
    pub fn without_switches() -> Self {
        Self(
            std::env::vars_os()
                .filter(|(name, _)| !name.to_string_lossy().starts_with("PC_"))
                .collect(),
        )
    }

    #[must_use]
    pub fn with(mut self, name: &str, value: impl AsRef<OsStr>) -> Self {
        self.0.insert(name.into(), value.as_ref().to_owned());
        self
    }

    #[must_use]
    pub fn without(mut self, name: &str) -> Self {
        self.0.remove(OsStr::new(name));
        self
    }

    pub fn get(&self, name: &str) -> Option<&OsStr> {
        self.0.get(OsStr::new(name)).map(OsString::as_os_str)
    }
}

/// The directory measurements write under. It must be named explicitly: the
/// default temporary directory is often memory-backed, which would turn a
/// durability measurement into a memory benchmark.
///
/// # Errors
///
/// When `TMPDIR` is not set.
pub fn scratch_root() -> io::Result<PathBuf> {
    std::env::var_os("TMPDIR")
        .map(PathBuf::from)
        .ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::NotFound,
                "set TMPDIR to a directory on the filesystem to measure",
            )
        })
}

/// A fresh private directory under `root`, removed when dropped.
///
/// # Errors
///
/// When the directory cannot be created.
pub fn scratch(root: &Path) -> io::Result<tempfile::TempDir> {
    tempfile::Builder::new().prefix("tmp").tempdir_in(root)
}

/// Regular files below `directory`, in no particular order.
///
/// # Errors
///
/// When a directory below `directory` cannot be read.
pub fn files(directory: &Path) -> io::Result<Vec<PathBuf>> {
    let mut out = Vec::new();
    let mut pending = vec![directory.to_owned()];
    while let Some(next) = pending.pop() {
        for entry in fs::read_dir(&next)? {
            let entry = entry?;
            let kind = entry.file_type()?;
            if kind.is_dir() {
                pending.push(entry.path());
            } else if entry.path().is_file() {
                out.push(entry.path());
            }
        }
    }
    Ok(out)
}

/// Total length of the regular files below `directory`.
///
/// # Errors
///
/// When a directory cannot be read or a file has no metadata.
pub fn stored_bytes(directory: &Path) -> io::Result<u64> {
    files(directory)?
        .iter()
        .try_fold(0, |total, path| Ok(total + fs::metadata(path)?.len()))
}

/// Page faults charged to children that have been waited for.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Faults {
    pub minor: i64,
    pub major: i64,
}

impl Faults {
    /// `getrusage(RUSAGE_CHILDREN)`. Take it before and after one child and
    /// subtract; the counter only moves when a child is reaped.
    ///
    /// # Errors
    ///
    /// When `getrusage` fails.
    #[cfg(unix)]
    pub fn of_children() -> io::Result<Self> {
        // SAFETY: `rusage` is plain integers, valid when zeroed, and
        // `getrusage` writes only into the struct it is handed.
        let usage = unsafe {
            let mut usage: libc::rusage = std::mem::zeroed();
            if libc::getrusage(libc::RUSAGE_CHILDREN, &raw mut usage) != 0 {
                return Err(io::Error::last_os_error());
            }
            usage
        };
        Ok(Self {
            minor: usage.ru_minflt as i64,
            major: usage.ru_majflt as i64,
        })
    }

    #[must_use]
    pub fn since(self, before: Self) -> Self {
        Self {
            minor: self.minor - before.minor,
            major: self.major - before.major,
        }
    }
}

impl Faults {
    /// Without `getrusage` there is nothing to read; say so instead of
    /// reporting zero faults.
    #[cfg(not(unix))]
    pub fn of_children() -> io::Result<Self> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "page faults of children need getrusage",
        ))
    }
}

/// Blocks the kernel wrote to storage on behalf of children that have been
/// waited for: `ru_oublock` of `getrusage(RUSAGE_CHILDREN)`. Like [`Faults`],
/// take it before and after one child and subtract.
///
/// # Errors
///
/// When `getrusage` fails.
#[cfg(unix)]
pub fn output_blocks_of_children() -> io::Result<i64> {
    // SAFETY: `rusage` is plain integers, valid when zeroed, and
    // `getrusage` writes only into the struct it is handed.
    let usage = unsafe {
        let mut usage: libc::rusage = std::mem::zeroed();
        if libc::getrusage(libc::RUSAGE_CHILDREN, &raw mut usage) != 0 {
            return Err(io::Error::last_os_error());
        }
        usage
    };
    Ok(usage.ru_oublock as i64)
}

#[cfg(not(unix))]
pub fn output_blocks_of_children() -> io::Result<i64> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "block output of children needs getrusage",
    ))
}

impl Trial {
    /// Feed `input` to the child, require success and return the bytes it
    /// wrote, as `subprocess.check_output(input=bytes)` does. Unlike
    /// [`Trial::run`] nothing is decoded as text, and the child's standard
    /// error stays connected to the caller's.
    ///
    /// # Errors
    ///
    /// When the child cannot be started, fed, read or waited for, and when it exits with a failure.
    pub fn exchange(&self, input: &[u8]) -> io::Result<Vec<u8>> {
        let mut command = self.command();
        command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit());
        let mut child = command.spawn()?;
        let stdin = child.stdin.take();
        let mut stdout = child.stdout.take();
        let guard = self.limit.map(|limit| Watchdog::start(&child, limit));
        let mut bytes = Vec::new();
        let read = thread::scope(|scope| {
            scope.spawn(move || {
                if let Some(mut pipe) = stdin {
                    // A child that exits early closes the pipe; its status reports why.
                    let _ = pipe.write_all(input);
                }
            });
            match stdout.as_mut() {
                Some(pipe) => pipe.read_to_end(&mut bytes).map(drop),
                None => Ok(()),
            }
        });
        let status = child.wait()?;
        let expired = guard.is_some_and(Watchdog::finish);
        read?;
        if expired {
            return Err(io::Error::new(
                io::ErrorKind::TimedOut,
                format!("timed out: {}", self.describe()),
            ));
        }
        if !status.success() {
            return Err(io::Error::other(format!(
                "{} failed with {status}",
                self.describe()
            )));
        }
        Ok(bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn runs_feeds_and_bounds_a_child() {
        let env = Environment::default()
            .with("PC_X", "1")
            .with("PATH", "/usr/bin:/bin");
        let echo = Trial::new("sh")
            .args(["-c", "cat; echo $PC_X >&2"])
            .env(&env)
            .input("hello");
        let output = echo.check().unwrap();
        assert_eq!(
            (output.stdout.as_str(), output.stderr.as_str()),
            ("hello", "1\n")
        );
        assert!(Trial::new("sh").args(["-c", "exit 3"]).check().is_err());
        let slow = Trial::new("sleep")
            .arg("30")
            .limit(Duration::from_millis(50));
        assert_eq!(slow.run().unwrap_err().kind(), io::ErrorKind::TimedOut);
        let dir = tempfile::tempdir().unwrap();
        fs::create_dir(dir.path().join("a")).unwrap();
        fs::write(dir.path().join("a/x"), b"12345").unwrap();
        fs::write(dir.path().join("y"), b"12").unwrap();
        assert_eq!(stored_bytes(dir.path()).unwrap(), 7);
        let before = Faults::of_children().unwrap();
        Trial::new("true").check().unwrap();
        assert!(Faults::of_children().unwrap().since(before).minor > 0);
    }

    #[cfg(unix)]
    #[test]
    fn exchanges_bytes_that_are_not_text() {
        let payload = [0xff, 0x00, 0xfe, b'\n', 0x80];
        let echoed = Trial::new("cat").exchange(&payload).unwrap();
        assert_eq!(echoed, payload);
        assert_eq!(Trial::new("cat").exchange(b"").unwrap(), b"");
        assert!(
            Trial::new("sh")
                .args(["-c", "exit 3"])
                .exchange(b"x")
                .is_err()
        );
        let slow = Trial::new("sleep")
            .arg("30")
            .limit(Duration::from_millis(50));
        assert_eq!(
            slow.exchange(b"").unwrap_err().kind(),
            io::ErrorKind::TimedOut
        );
        assert!(output_blocks_of_children().unwrap() >= 0);
    }
}

/// Run a child to completion and report the peak resident set the kernel
/// recorded for it, in KiB (`ru_maxrss`, what GNU `time -f %M` prints).
///
/// The counter for all children only ever grows, so the child is reaped with
/// `wait4`, which returns the usage of that one process.
///
/// # Errors
///
/// When the child cannot be started or read, or `wait4` fails.
#[cfg(unix)]
pub fn run_with_peak(trial: &Trial) -> io::Result<(Output, u64)> {
    use std::os::unix::process::ExitStatusExt;
    let mut child = trial
        .command()
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()?;
    let mut stdout = String::new();
    if let Some(mut pipe) = child.stdout.take() {
        pipe.read_to_string(&mut stdout)?;
    }
    // SAFETY: the pid is our unreaped child, the status and usage are plain
    // integers written by the kernel, and `child` is not waited on again.
    let (status, usage) = unsafe {
        let mut status = 0;
        let mut usage: libc::rusage = std::mem::zeroed();
        if libc::wait4(
            child.id() as libc::pid_t,
            &raw mut status,
            0,
            &raw mut usage,
        ) < 0
        {
            return Err(io::Error::last_os_error());
        }
        (ExitStatus::from_raw(status), usage)
    };
    let output = Output {
        status,
        stdout,
        stderr: String::new(),
    };
    Ok((output, cast::to_u64(usage.ru_maxrss)))
}

#[cfg(all(test, target_os = "linux"))]
mod peak_tests {
    use super::*;

    #[test]
    fn peak_is_reported_per_child() {
        let (small, small_peak) = run_with_peak(&Trial::new("sh").args(["-c", "echo ok"])).unwrap();
        assert_eq!(
            (small.stdout.as_str(), small.status.success()),
            ("ok\n", true)
        );
        // Sixty-four megabytes held in a shell variable must show in the peak
        // of that child and not in the peak of the one before it.
        let big = Trial::new("sh").args([
            "-c",
            "x=$(head -c 64000000 /dev/zero | tr '\\0' a); echo ${#x}",
        ]);
        let (output, big_peak) = run_with_peak(&big).unwrap();
        assert_eq!(output.stdout, "64000000\n");
        assert!(
            small_peak > 0 && big_peak > small_peak + 32_000,
            "{small_peak} {big_peak}"
        );
        assert!(
            !run_with_peak(&Trial::new("sh").args(["-c", "exit 4"]))
                .unwrap()
                .0
                .status
                .success()
        );
    }
}
