//! A private, edited copy of the library and of the `five` example.
//!
//! Stage timings inside the library cannot be observed from outside, and
//! timing code must not enter the library itself. The profiling drivers
//! therefore copy the sources to a temporary directory, insert timers there
//! by text replacement, and build that copy. Each replacement names the code
//! it expects, so a change of the library that moves a marker stops the
//! driver instead of timing the wrong span.
use super::checked::require;
use std::{
    env, fs, io,
    path::{Path, PathBuf},
    process::Command,
};

/// What the build of the `five` example needs, relative to the repository
/// root: the library, its proof-kernel dependency and the bench crate's
/// manifest, lock file, examples and library (examples link the bench
/// library, and the manifest names its default program).
const SOURCES: [&str; 10] = [
    "Cargo.toml",
    "README.md",
    "examples",
    "src",
    "proof-kernel/src",
    "proof-kernel/Cargo.toml",
    "tools/bench/Cargo.toml",
    "tools/bench/Cargo.lock",
    "tools/bench/examples",
    "tools/bench/src",
];

/// The repository root as seen from `tools/bench`, where drivers are run.
const REPOSITORY: &str = "../..";

fn copy_tree(from: &Path, to: &Path) -> io::Result<()> {
    if fs::metadata(from)?.is_dir() {
        fs::create_dir_all(to)?;
        for entry in fs::read_dir(from)? {
            let entry = entry?;
            copy_tree(&entry.path(), &to.join(entry.file_name()))?;
        }
        Ok(())
    } else {
        fs::copy(from, to).map(drop)
    }
}

/// Copy the buildable sources below `root`.
///
/// # Errors
///
/// When a source cannot be read or the copy cannot be written.
pub fn copy(root: &Path) -> io::Result<()> {
    for name in SOURCES {
        let destination = root.join(name);
        if let Some(parent) = destination.parent() {
            fs::create_dir_all(parent)?;
        }
        copy_tree(&Path::new(REPOSITORY).join(name), &destination)?;
    }
    Ok(())
}

/// Rewrite one file of the copy with a pure edit.
///
/// # Errors
///
/// When the file cannot be read or written, and with the error of `edit`.
pub fn rewrite(path: &Path, edit: impl FnOnce(&str) -> io::Result<String>) -> io::Result<()> {
    fs::write(path, edit(&fs::read_to_string(path)?)?)
}

/// Build the copy's `five` example and return the program. The target
/// directory must be named, so the instrumented build never replaces the
/// normal one.
///
/// # Errors
///
/// When `CARGO_TARGET_DIR` is not set, or the build cannot be started or fails.
pub fn build(root: &Path) -> io::Result<PathBuf> {
    let target = env::var_os("CARGO_TARGET_DIR").ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::NotFound,
            "set CARGO_TARGET_DIR to a separate directory for the instrumented build",
        )
    })?;
    let status = Command::new("cargo")
        .args(["build", "--locked", "--release", "--example", "five"])
        .current_dir(root.join("tools/bench"))
        .status()?;
    require(status.success(), || {
        format!("the instrumented build failed with {status}")
    })?;
    Ok(Path::new(&target).join("release/examples/five"))
}

/// Byte offset of `marker` at or after `from`.
///
/// # Errors
///
/// When the marker does not occur there.
pub fn locate(text: &str, marker: &str, from: usize) -> io::Result<usize> {
    text[from..]
        .find(marker)
        .map(|at| from + at)
        .ok_or_else(|| io::Error::other(format!("marker {marker:?} not found")))
}

/// Replace `old`, which must occur exactly once.
///
/// # Errors
///
/// When `old` occurs more than once or not at all.
pub fn replace_once(text: &str, old: &str, new: &str) -> io::Result<String> {
    let count = text.matches(old).count();
    require(count == 1, || {
        format!("marker {old:?} occurs {count} times, expected once")
    })?;
    Ok(text.replacen(old, new, 1))
}

/// The key of every step of a mixed trace: each step is one write followed
/// by `width` reads.
pub fn written(trace: &[u64], width: usize) -> impl Iterator<Item = u64> + '_ {
    trace.iter().copied().step_by(width + 1)
}

/// Distinct keys a writer accepts before it rotates its redo log.
pub const ROTATION_KEYS: usize = 32;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn edits_require_unique_markers() {
        assert_eq!(replace_once("a b c", "b", "x").unwrap(), "a x c");
        assert!(replace_once("b b", "b", "x").is_err());
        assert!(replace_once("a", "b", "x").is_err());
        assert_eq!(locate("abcabc", "c", 3).unwrap(), 5);
        assert!(locate("abc", "d", 0).is_err());
        assert_eq!(written(&[1, 1, 9, 2, 2, 8], 2).collect::<Vec<_>>(), [1, 2]);
    }
}
