//! Measurement drivers.
//!
//! A driver composes a schedule, a workload and child runs into CSV rows. It
//! owns no timing: each measured program reports its own numbers, and the
//! driver adds what only an outside observer sees, such as stored bytes.
use crate::{process::Trial, table::Sink};
use std::{
    fs::File,
    io::{self, BufWriter},
    path::Path,
    time::Duration,
};

pub mod blob_patch;
pub mod checked;
pub mod cold;
pub mod confined;
pub mod contention;
pub mod five;
pub mod five_sync;
pub mod history;
pub mod insert;
pub mod instrumented;
pub mod miss_profile;
pub mod mixed_groups;
pub mod mixed_reads;
pub mod periodic_release;
pub mod pin_cycles;
pub mod point_classes;
pub mod point_mix;
pub mod point_rotation;
pub mod points;
pub mod prefault;
pub mod pressure;
pub mod prime_spare;
pub mod report;
pub mod rolling_pins;
pub mod rotated_warm;
pub mod rotation_cache;
pub mod rotation_profile;
pub mod sizes;
pub mod soak;
pub mod switches;

/// The two executables that implement the compared engines. The pure-Rust
/// engines live in one program built from this crate's examples; RocksDB and
/// LMDB are driven by a companion program that links the system libraries.
#[derive(Clone, Copy)]
pub struct Programs<'a> {
    pub rust: &'a str,
    pub native: &'a str,
}

impl<'a> Programs<'a> {
    /// The program that implements `engine`, given the engines that are native.
    pub fn of(&self, engine: &str, native: &[&str]) -> &'a str {
        if native.contains(&engine) {
            self.native
        } else {
            self.rust
        }
    }
}

/// Engines in the two-library companion of most comparisons.
pub const NATIVE: [&str; 2] = ["rocksdb", "lmdb"];

/// A single child may sync thousands of times on a slow disk. Three minutes
/// is far above any archived run and still ends a hung engine.
pub const CHILD_LIMIT: Duration = Duration::from_secs(180);

/// Create the CSV at `path`, replacing an earlier file, and write its header.
///
/// # Errors
///
/// When the file cannot be created or the header cannot be written.
pub fn csv(path: &Path, header: &str) -> io::Result<Sink<BufWriter<File>>> {
    Sink::new(BufWriter::new(File::create(path)?), header)
}

/// The comma-separated numbers a measured program prints on one line.
pub fn fields(line: &str) -> Vec<String> {
    line.trim().split(',').map(str::to_owned).collect()
}

/// Run a child that must succeed and return its standard output.
///
/// # Errors
///
/// As [`Trial::check`].
pub fn measured(trial: &Trial) -> io::Result<String> {
    Ok(trial.check()?.stdout)
}

/// One driver and how to call it.
pub struct Entry {
    pub name: &'static str,
    /// Arguments after the name, for the usage message.
    pub usage: &'static str,
    pub run: fn(&[String]) -> io::Result<()>,
}

/// Every driver, by the name given on the command line.
pub const ALL: &[Entry] = &[
    insert::ENTRY,
    blob_patch::ENTRY,
    cold::ENTRY,
    contention::ENTRY,
    five::ENTRY,
    five_sync::ENTRY,
    miss_profile::ENTRY,
    mixed_groups::ENTRY,
    mixed_reads::ENTRY,
    periodic_release::ENTRY,
    pin_cycles::ENTRY,
    point_classes::ENTRY,
    point_mix::ENTRY,
    point_rotation::ENTRY,
    prefault::ENTRY,
    pressure::ENTRY,
    prime_spare::ENTRY,
    rolling_pins::ENTRY,
    rotated_warm::ENTRY,
    rotation_cache::ENTRY,
    rotation_profile::ENTRY,
    sizes::ENTRY,
    soak::ENTRY,
];

pub fn find(name: &str) -> Option<&'static Entry> {
    ALL.iter().find(|entry| entry.name == name)
}

/// A usage error for a driver called with the wrong arguments.
pub fn usage(entry: &Entry) -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        format!("usage: lab run {} {}", entry.name, entry.usage),
    )
}
