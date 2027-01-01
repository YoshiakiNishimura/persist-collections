//! Parts shared by the drivers that run each probe under a memory cap on a
//! pinned CPU: where the probe runs, the skewed key traces written to files,
//! and their digests.
use crate::{
    platform::{MemoryCap, Pin},
    pyrandom::PyRandom,
    workload::{HOT_SHARE, skewed},
};
use sha2::{Digest, Sha256};
use std::{env, fmt::Write as _, io, path::PathBuf};

/// Rows in the store the `cold` example loads.
pub const ROWS: u64 = 1 << 18;
/// Keys below this rank are hot: one tenth of the rows.
pub const HOT: u64 = ROWS / HOT_SHARE;

/// How probes are confined on this machine.
#[derive(Clone, Debug, PartialEq)]
pub struct Site {
    pub cap: MemoryCap,
    pub pin: Pin,
    /// The program that times a preload and a probe from inside the cap.
    pub timer: PathBuf,
}

impl Site {
    /// The archived method: a transient user service per probe, pinned with
    /// `taskset`, and the `timed_probe` program built beside this one.
    ///
    /// # Errors
    ///
    /// When the path of the running program is unknown.
    pub fn capped(cpus: &str) -> io::Result<Self> {
        Ok(Self {
            cap: MemoryCap::UserService,
            pin: Pin::Cpus(cpus.to_owned()),
            timer: env::current_exe()?.with_file_name("timed_probe"),
        })
    }
}

/// `count` skewed ranks: hot with probability 9/10.
pub fn ranks(rng: &mut PyRandom, count: usize) -> Vec<u64> {
    (0..count).map(|_| skewed(rng, HOT, ROWS)).collect()
}

/// The same ranks counted from the other end of the key space, so that the
/// hot keys sit in the last pages of a sorted load instead of the first.
pub fn mirrored(ranks: &[u64]) -> Vec<u64> {
    ranks.iter().map(|rank| ROWS - 1 - rank).collect()
}

/// Lower-case hexadecimal SHA-256, recorded so that a row names its trace.
pub fn sha256(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .fold(String::new(), |mut text, byte| {
            write!(text, "{byte:02x}").expect("write to a string");
            text
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn digests_and_mirrors() {
        // hashlib.sha256(b"1 2 3").hexdigest()
        assert_eq!(
            sha256(b"1 2 3"),
            "7c8f5059290305cec8323d79521f0353c9ac308b60cb4c1976340d0ce4a121d5"
        );
        assert_eq!(mirrored(&[0, 5]), [ROWS - 1, ROWS - 6]);
        let drawn = ranks(&mut PyRandom::new(399), 2000);
        // r=random.Random(399); the same draws under CPython 3.14.
        assert_eq!(drawn[..3], [67224, 527, 7629]);
        assert_eq!(drawn.iter().filter(|&&rank| rank < HOT).count(), 1784);
    }
}
