//! Shared parts of the measurement programs.
//!
//! An experiment is a composition of independent functions:
//!
//! | stage | module | function shape |
//! |---|---|---|
//! | workload | [`workload`], [`ranges`] | seed and parameters to a key sequence or a batch of ranges |
//! | schedule | [`schedule`] | arms and rounds to an ordered list of trials |
//! | execution | [`process`], [`host`] | one trial to the raw output of a child |
//! | observation | [`process`], [`host`], [`strace`] | counters read before and after a child |
//! | aggregation | [`stats`] | rows to grouped summaries |
//! | output | [`table`] | rows to CSV |
//! | chart | [`svg`], [`charts`] | CSV to SVG and a Markdown table |
//! | report | [`summaries`] | CSV text to a Markdown report |
//!
//! Each stage takes plain values and returns plain values, so a chart can be
//! rebuilt from an archived CSV without running anything, and a schedule can
//! be checked without a database. Measured programs are separate processes
//! that time themselves. The only part of this crate that they call inside a
//! timed region is [`cast`], whose integer conversions compile to nothing
//! where they cannot fail.
//!
//! [`pyrandom`] and [`pyfmt`] exist because the archive was produced by
//! Python programs. They keep new traces and new files comparable with it.
pub mod cast;
pub mod charts;
pub mod experiments;
pub mod host;
pub mod json;
#[cfg(feature = "native-engines")]
pub mod native;
pub mod platform;
pub mod process;
pub mod pyfmt;
pub mod pyrandom;
pub mod ranges;
pub mod schedule;
pub mod stats;
pub mod strace;
pub mod summaries;
pub mod svg;
pub mod table;
pub mod workload;
