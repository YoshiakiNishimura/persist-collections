//! Charts rebuilt from archived CSV files.
//!
//! A chart is a function from tables to a [`Chart`]: the SVG text and the
//! Markdown rows quoted in the notebook. It reads no file and no clock, so
//! the archived SVG is the test oracle: `tests/archived_charts.rs` rebuilds
//! every chart whose inputs are archived and compares bytes.

#![expect(
    clippy::cast_precision_loss,
    reason = "charts turn measured integers into coordinates, rates and averages for display"
)]
use crate::table::Table;

pub mod bars;
pub mod blob_patch;
pub mod bounded_prefix;
pub mod classes;
pub mod five;
pub mod layout_sample;
pub mod leaf_heat;
pub mod misses;
pub mod parts;
pub mod points;
pub mod prefault;
pub mod preload_order;
pub mod preload_sweep;
pub mod ram_io;
pub mod rotated_warm;
pub mod rotation;
pub mod rotation_cache;
pub mod rotation_io;
pub mod spare_io;
pub mod startup;

/// What a chart function returns.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Chart {
    pub svg: String,
    /// The lines printed for the notebook, each ending in a newline.
    pub notes: String,
}

pub type Outcome = Result<Chart, String>;

/// Fail with a message when an archived table lacks the expected shape. The
/// checks are part of the method: a chart of an incomplete run would mislead.
///
/// # Errors
///
/// With `message` when `holds` is false.
pub fn ensure(holds: bool, message: impl FnOnce() -> String) -> Result<(), String> {
    if holds { Ok(()) } else { Err(message()) }
}

/// One chart and where its archived inputs and output live.
pub struct Entry {
    pub name: &'static str,
    /// CSV paths relative to `tools/bench`, in the order `build` takes them.
    pub inputs: &'static [&'static str],
    /// The archived SVG, relative to `tools/bench`.
    pub output: &'static str,
    pub build: fn(&[Table]) -> Outcome,
}

/// Every chart, by the name given on the command line.
pub const ALL: &[Entry] = &[
    rotation::ENTRY,
    prefault::ENTRY,
    preload_order::ENTRY,
    preload_sweep::ENGINES,
    preload_sweep::PACKING,
    preload_sweep::PLACEMENT,
    preload_sweep::ADVICE,
    preload_sweep::CROSSED,
    ram_io::ENTRY,
    rotated_warm::ENTRY,
    rotation_cache::ENTRY,
    rotation_io::ENTRY,
    spare_io::ENTRY,
    startup::ENTRY,
    five::ENTRY,
    blob_patch::ENTRY,
    bounded_prefix::ENTRY,
    bounded_prefix::REVERSE,
    classes::ENTRY,
    layout_sample::ENTRY,
    leaf_heat::ENTRY,
    leaf_heat::ONLINE,
    misses::ENTRY,
    points::ENGINES,
    points::CACHE,
    points::REUSE,
    points::SKEW,
    points::PRIME,
    points::INHERIT,
    points::MAPPING,
];

pub fn find(name: &str) -> Option<&'static Entry> {
    ALL.iter().find(|entry| entry.name == name)
}
