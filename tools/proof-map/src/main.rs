//! Generates docs/proof-map.md: which Rust code each Lean proof is about.
//!
//! The inventory is syntactic. It reads the Rust proof kernel, the Lean files
//! that Aeneas generated from it, the handwritten Lean files and the
//! production crate, and reports references between them. It does not run
//! Lean and cannot tell what a theorem states. Run with `--check` to fail
//! when the committed file is stale.
//!
//! The work is four stages, each a function from data to data:
//!
//! 1. [`sources`] reads the repository into plain text values;
//! 2. [`facts`] extracts relations between names from that text, using the
//!    scanners in [`kernel`], [`production`], [`lean`] and [`documents`];
//! 3. [`report`] derives every count and list the page shows;
//! 4. [`render`] formats the report as Markdown and places it in the page.
//!
//! Only stage 1 and this file touch the file system.

mod documents;
mod facts;
mod kernel;
mod lean;
mod models;
mod production;
mod render;
mod report;
mod sources;
mod text;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

/// How to run this tool, as the stale-page message tells the reader.
const COMMAND: &str = "cargo run --manifest-path tools/proof-map/Cargo.toml";
const USAGE: &str = "usage: proof-map [--check] [--root <repository root>]";

#[derive(Debug, PartialEq, Eq)]
struct Options {
    check: bool,
    root: PathBuf,
}

/// The repository that contains this crate.
fn default_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn parse_options(mut arguments: impl Iterator<Item = String>) -> Result<Options, String> {
    let mut options = Options {
        check: false,
        root: default_root(),
    };
    while let Some(argument) = arguments.next() {
        match argument.as_str() {
            "--check" => options.check = true,
            "--root" => {
                options.root = arguments
                    .next()
                    .map(PathBuf::from)
                    .ok_or_else(|| format!("--root needs a directory\n{USAGE}"))?;
            }
            other => return Err(format!("unknown argument: {other}\n{USAGE}")),
        }
    }
    Ok(options)
}

/// The page the sources at `root` call for, and the page that is there.
fn pages(root: &Path) -> Result<(String, String), String> {
    let sources = sources::load(root)?;
    let facts = facts::extract(&sources, models::MODELS).map_err(|error| error.to_string())?;
    let generated = render::render(&report::derive(&facts));
    let current = sources::read_page(root)?;
    let updated = render::splice(&current, &generated).map_err(|_| {
        format!(
            "{}: the end marker does not follow the begin marker",
            sources::PAGE
        )
    })?;
    Ok((updated, current))
}

fn run(options: &Options) -> Result<(), String> {
    let (updated, current) = pages(&options.root)?;
    if !options.check {
        return sources::write_page(&options.root, &updated);
    }
    if updated == current {
        Ok(())
    } else {
        Err(format!("{} is stale: run {COMMAND}", sources::PAGE))
    }
}

fn main() -> ExitCode {
    match parse_options(std::env::args().skip(1)).and_then(|options| run(&options)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("{message}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parsed(arguments: &[&str]) -> Result<Options, String> {
        parse_options(arguments.iter().map(|argument| argument.to_string()))
    }

    #[test]
    fn options_default_to_writing_this_repository() {
        let options = parsed(&[]).unwrap();
        assert!(!options.check);
        assert_eq!(options.root, default_root());
    }

    #[test]
    fn options_accept_check_and_root_in_any_order() {
        let options = parsed(&["--root", "/tmp/copy", "--check"]).unwrap();
        assert!(options.check);
        assert_eq!(options.root, PathBuf::from("/tmp/copy"));
    }

    #[test]
    fn options_reject_what_they_do_not_know() {
        assert!(parsed(&["--root"]).is_err());
        assert!(parsed(&["--chekc"]).is_err());
    }
}
