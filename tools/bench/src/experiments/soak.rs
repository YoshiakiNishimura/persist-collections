//! Process-level recovery checks against the release `inventory` example of
//! the library: a write cut short by a file size limit, writers killed at
//! varied moments, and a long run of transfers. Each step is a new process
//! that reopens the store. Run from the repository root on Linux.
use super::{Entry, checked::require, usage};
use crate::platform::{Ending, ending, limit_file_size};
use std::{
    collections::BTreeMap,
    env, fs, io,
    path::{Path, PathBuf},
    process::Command,
    thread,
    time::Duration,
};

pub const ENTRY: Entry = Entry {
    name: "soak",
    usage: "[transfers]",
    run,
};

/// Transfers of the final loop when the caller names no count.
const DEFAULT_TRANSFERS: u64 = 10_000;
/// Moves raced against the kill signal. Each consumes one unit of stock, so
/// the source location starts with this many units beyond the final loop.
const RACED: u64 = 100;
/// Bytes the page file may grow before the limited write fails: enough to
/// begin a record and too few to finish one.
const PARTIAL_RECORD: u64 = 5;
/// The kill is sent after 0, 250, ..., 6000 microseconds in turn, to hit the
/// writer before, during and after its publication.
const DELAY_STEP: Duration = Duration::from_micros(250);
const DELAY_STEPS: u64 = 25;
/// The balances are listed after every this many transfers of the final loop.
const CHECK_EVERY: u64 = 100;
/// The two locations stock moves between.
const SOURCE: u64 = 1;
const TARGET: u64 = 2;

/// How long the writer of raced move `index` runs before the kill.
pub fn delay(index: u64) -> Duration {
    DELAY_STEP * (index % DELAY_STEPS) as u32
}

/// The `list` output as location to count, required to hold exactly the two
/// locations with `total` units between them. Returns the target's count.
///
/// # Errors
///
/// When a line is malformed, or the listing is not exactly those two locations and that total.
pub fn moved(listing: &str, total: u64) -> io::Result<u64> {
    let rows = listing
        .lines()
        .map(|line| {
            let mut words = line.split_whitespace().map(str::parse::<u64>);
            match (words.next(), words.next(), words.next()) {
                (Some(Ok(id)), Some(Ok(count)), None) => Ok((id, count)),
                _ => Err(io::Error::other(format!("malformed balance {line:?}"))),
            }
        })
        .collect::<io::Result<BTreeMap<u64, u64>>>()?;
    require(
        rows.keys().copied().eq([SOURCE, TARGET]) && rows.values().sum::<u64>() == total,
        || format!("balances {rows:?} do not hold {total} units in two locations"),
    )?;
    Ok(rows[&TARGET])
}

/// The example under test and the directory of its store.
struct Store {
    program: PathBuf,
    directory: PathBuf,
    total: u64,
}

impl Store {
    fn command(&self, args: &[&str]) -> Command {
        let mut command = Command::new(&self.program);
        command.arg(&self.directory).args(args);
        command
    }

    /// Run to completion, require success and return what it printed.
    fn output(&self, args: &[&str]) -> io::Result<String> {
        let output = self
            .command(args)
            .stderr(std::process::Stdio::inherit())
            .output()?;
        require(output.status.success(), || {
            format!("inventory {args:?} failed with {}", output.status)
        })?;
        Ok(String::from_utf8_lossy(&output.stdout).into_owned())
    }

    fn transfer(&self, request: u64) -> Command {
        self.command(&["move", &request.to_string(), "1", "2", "1"])
    }

    fn check(&self) -> io::Result<u64> {
        moved(&self.output(&["list"])?, self.total)
    }
}

fn run(args: &[String]) -> io::Result<()> {
    let rounds = match args {
        [] => DEFAULT_TRANSFERS,
        [count] => count.parse().map_err(|_| usage(&ENTRY))?,
        _ => return Err(usage(&ENTRY)),
    };
    require(rounds >= 1, || {
        "expected a positive transfer count".to_owned()
    })?;
    let target = env::var_os("CARGO_TARGET_DIR").unwrap_or_else(|| "target".into());
    let directory = tempfile::Builder::new().prefix("tmp").tempdir()?;
    let store = Store {
        program: Path::new(&target).join("release/examples/inventory"),
        directory: directory.path().to_owned(),
        total: rounds + RACED,
    };
    store.output(&["put", "1", &store.total.to_string()])?;
    store.output(&["put", "2", "0"])?;

    // A write that cannot finish must leave the previous state readable.
    let pages = store.directory.join("pages.0");
    let limit = fs::metadata(&pages)?.len() + PARTIAL_RECORD;
    let mut limited = store.transfer(1);
    limit_file_size(&mut limited, limit);
    let failed = limited.output()?;
    require(
        !failed.status.success() && fs::metadata(&pages)?.len() == limit,
        || {
            format!(
                "the limited write ended with {}: {}",
                failed.status,
                String::from_utf8_lossy(&failed.stderr)
            )
        },
    )?;
    require(store.check()? == 0, || {
        "the failed transfer is visible".to_owned()
    })?;

    // A killed writer leaves the old or the new balances, and the retried
    // request takes effect exactly once.
    let (mut killed, mut visible) = (0, 0);
    for index in 0..RACED {
        let mut writer = store.transfer(index + 1).spawn()?;
        thread::sleep(delay(index));
        if writer.try_wait()?.is_none() {
            writer.kill()?;
        }
        let end = ending(writer.wait()?);
        require(end != Ending::Failed, || {
            format!("raced move {} failed on its own", index + 1)
        })?;
        killed += u64::from(end == Ending::Killed);
        let now = store.check()?;
        require(
            now == index + 1 || (end == Ending::Killed && now == index),
            || format!("after raced move {} the target holds {now}", index + 1),
        )?;
        visible += u64::from(now == index + 1);
        let retried = store.transfer(index + 1).status()?;
        require(retried.success(), || {
            format!("retry of move {} failed with {retried}", index + 1)
        })?;
        require(store.check()? == index + 1, || {
            format!("retry of move {} did not take effect once", index + 1)
        })?;
    }
    require(killed > 0, || "no writer was killed".to_owned())?;

    for index in 1..=rounds {
        store.output(&["move", &(RACED + index).to_string(), "1", "2", "1"])?;
        if index % CHECK_EVERY == 0 || index == rounds {
            require(store.check()? == RACED + index, || {
                format!("transfer {index} is missing")
            })?;
        }
    }
    println!(
        "file limit recovered, {killed}/{RACED} killed, {visible} moves visible after restart, {rounds} transfers verified"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_balances_and_spreads_the_kill() {
        assert_eq!(moved("1 97\n2 3\n", 100).unwrap(), 3);
        assert!(moved("1 97\n2 4\n", 100).is_err());
        assert!(moved("1 100\n", 100).is_err());
        assert!(moved("1 50\n2 25\n3 25\n", 100).is_err());
        assert!(moved("1 x\n2 3\n", 100).is_err());
        assert_eq!(delay(0), Duration::ZERO);
        assert_eq!(delay(24), Duration::from_micros(6000));
        assert_eq!(delay(26), Duration::from_micros(250));
    }
}
