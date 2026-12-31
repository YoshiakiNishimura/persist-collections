//! Time a preload of a store's files and then a probe, from inside the
//! probe's own control group and CPU set.
//!
//! `timed_probe <directory | -> <command> [arguments ...]`
//!
//! With a directory, every regular file below it is read once by `cat`, so
//! the page cache holds the files and the group is charged for them before
//! the probe starts; `-` skips the preload. The probe's output passes
//! through. Afterwards one line is printed: preloaded bytes, nanoseconds
//! until the probe was started, nanoseconds the probe ran, and their sum.
//!
//! This is a separate small program rather than a subcommand of `lab`
//! because it stays resident inside the capped group while the probe runs:
//! it uses only the standard library and holds nothing but the file list.
use std::{
    env, fs, io,
    path::{Path, PathBuf},
    process::{Command, ExitCode, Stdio},
    time::Instant,
};

/// Regular files below `directory`, in directory order.
fn files(directory: &Path) -> io::Result<Vec<PathBuf>> {
    let mut out = Vec::new();
    let mut pending = vec![directory.to_owned()];
    while let Some(next) = pending.pop() {
        for entry in fs::read_dir(&next)? {
            let path = entry?.path();
            // Like the engines, follow links: a linked file is preloaded too.
            let kind = fs::metadata(&path)?;
            if kind.is_dir() {
                pending.push(path);
            } else if kind.is_file() {
                out.push(path);
            }
        }
    }
    Ok(out)
}

fn succeed(command: &mut Command) -> io::Result<()> {
    let status = command.status()?;
    if status.success() {
        Ok(())
    } else {
        Err(io::Error::other(format!("{command:?} ended with {status}")))
    }
}

fn run(directory: &str, command: &[String]) -> io::Result<String> {
    let (program, arguments) = command
        .split_first()
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "no command to time"))?;
    // The preload span covers listing the files, as it always has: the
    // listing is part of what a cold start pays before the engine runs.
    let start = Instant::now();
    let mut total = 0;
    if directory != "-" {
        let files = files(Path::new(directory))?;
        for file in &files {
            total += fs::metadata(file)?.len();
        }
        succeed(
            Command::new("cat")
                .arg("--")
                .args(&files)
                .stdout(Stdio::null()),
        )?;
    }
    let launch = Instant::now();
    succeed(Command::new(program).args(arguments))?;
    let end = Instant::now();
    let (warm, process) = (
        launch.duration_since(start).as_nanos(),
        end.duration_since(launch).as_nanos(),
    );
    Ok(format!("{total},{warm},{process},{}", warm + process))
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some((directory, command)) = args.split_first() else {
        eprintln!("usage: timed_probe <directory | -> <command> [arguments ...]");
        return ExitCode::FAILURE;
    };
    match run(directory, command) {
        Ok(line) => {
            println!("{line}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("timed_probe: {error}");
            ExitCode::FAILURE
        }
    }
}
