//! Stage 1: the repository files the page is derived from, as plain data.
//!
//! This is the only module that reads the file system. Everything after it
//! is a function of [`Sources`].

use std::collections::BTreeSet;
use std::fs;
use std::io;
use std::path::Path;

use crate::kernel::KERNEL_DIR;
use crate::text::normalize_newlines;

/// The generated page, relative to the repository root.
pub(crate) const PAGE: &str = "docs/proof-map.md";
const GENERATED_FUNS: &str = "verification/lean/Generated/Funs.lean";
const PROOF_DIR: &str = "verification/lean";
const MODEL_DIR: &str = "lean";
const PRODUCTION_DIR: &str = "src";
const TEST_DIR: &str = "tests";
const DOCS_DIR: &str = "docs";

/// One text file. The path is relative to the repository root and uses `/`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SourceFile {
    pub path: String,
    pub text: String,
}

/// Everything the generator reads, with line ends normalized to `\n`.
#[derive(Debug)]
pub(crate) struct Sources {
    /// `proof-kernel/src/*.rs`, by file name.
    pub kernel: Vec<SourceFile>,
    /// The Lean file Aeneas generated from the kernel.
    pub generated_funs: String,
    /// `verification/lean/*.lean`, by file name.
    pub proofs: Vec<SourceFile>,
    /// `lean/*.lean`, by file name.
    pub models: Vec<SourceFile>,
    /// `src/**/*.rs`, ordered component by component.
    pub production: Vec<SourceFile>,
    pub readme: SourceFile,
    pub lean_readme: SourceFile,
    pub verification_readme: SourceFile,
    /// `docs/*.md` except the generated page, by file name.
    pub docs: Vec<SourceFile>,
    /// Paths that exist in the directories a model or a link may point into:
    /// everything under `src`, `proof-kernel/src` and `tests`, and the direct
    /// entries of `lean` and `verification/lean`.
    pub existing: BTreeSet<String>,
}

impl Sources {
    /// The documents whose links relate Lean files to Rust files.
    pub(crate) fn link_documents(&self) -> Vec<&SourceFile> {
        [&self.readme, &self.lean_readme, &self.verification_readme]
            .into_iter()
            .chain(&self.docs)
            .collect()
    }
}

/// A directory entry: its repository path and whether it is a regular file.
#[derive(Clone)]
struct Entry {
    path: String,
    is_file: bool,
}

fn in_context<T>(path: &str, result: io::Result<T>) -> Result<T, String> {
    result.map_err(|error| format!("{path}: {error}"))
}

/// Lists a directory, descending into subdirectories when `recursive`. A
/// directory that does not exist has no entries. Symbolic links to
/// directories are not followed.
fn list(root: &Path, dir: &str, recursive: bool) -> Result<Vec<Entry>, String> {
    let mut entries = Vec::new();
    let mut pending = vec![dir.to_string()];
    while let Some(dir) = pending.pop() {
        let reader = match fs::read_dir(root.join(&dir)) {
            Ok(reader) => reader,
            Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
            Err(error) => return Err(format!("{dir}: {error}")),
        };
        for entry in reader {
            let entry = in_context(&dir, entry)?;
            let Ok(name) = entry.file_name().into_string() else {
                continue;
            };
            let path = format!("{dir}/{name}");
            let Ok(metadata) = fs::metadata(entry.path()) else {
                // A dangling link does not exist for the purposes of the page.
                continue;
            };
            if recursive && in_context(&path, entry.file_type())?.is_dir() {
                pending.push(path.clone());
            }
            entries.push(Entry {
                path,
                is_file: metadata.is_file(),
            });
        }
    }
    Ok(entries)
}

fn read(root: &Path, path: &str) -> Result<SourceFile, String> {
    let text = in_context(path, fs::read_to_string(root.join(path)))?;
    Ok(SourceFile {
        path: path.to_string(),
        text: normalize_newlines(&text),
    })
}

/// Reads the listed files with the given extension, ordered component by
/// component, which for one directory is the order of the file names.
fn read_all(root: &Path, entries: &[Entry], extension: &str) -> Result<Vec<SourceFile>, String> {
    let mut paths: Vec<&str> = entries
        .iter()
        .filter(|entry| entry.is_file && entry.path.ends_with(extension))
        .map(|entry| entry.path.as_str())
        .collect();
    paths.sort_by(|left, right| left.split('/').cmp(right.split('/')));
    paths.into_iter().map(|path| read(root, path)).collect()
}

/// Reads every source of the page from the repository at `root`.
pub(crate) fn load(root: &Path) -> Result<Sources, String> {
    let kernel = list(root, KERNEL_DIR, true)?;
    let production = list(root, PRODUCTION_DIR, true)?;
    let tests = list(root, TEST_DIR, true)?;
    let proofs = list(root, PROOF_DIR, false)?;
    let models = list(root, MODEL_DIR, false)?;
    let mut docs = list(root, DOCS_DIR, false)?;
    docs.retain(|entry| entry.path != PAGE);
    let top_level = |entries: &[Entry], dir: &str| -> Vec<Entry> {
        entries
            .iter()
            .filter(|entry| !entry.path[dir.len() + 1..].contains('/'))
            .cloned()
            .collect()
    };
    let existing = [&kernel, &production, &tests, &proofs, &models]
        .into_iter()
        .flatten()
        .map(|entry| entry.path.clone())
        .collect();
    Ok(Sources {
        kernel: read_all(root, &top_level(&kernel, KERNEL_DIR), ".rs")?,
        generated_funs: read(root, GENERATED_FUNS)?.text,
        proofs: read_all(root, &proofs, ".lean")?,
        models: read_all(root, &models, ".lean")?,
        production: read_all(root, &production, ".rs")?,
        readme: read(root, "README.md")?,
        lean_readme: read(root, "lean/README.md")?,
        verification_readme: read(root, "verification/README.md")?,
        docs: read_all(root, &docs, ".md")?,
        existing,
    })
}

/// The committed page, or an empty text when there is none.
pub(crate) fn read_page(root: &Path) -> Result<String, String> {
    match fs::read_to_string(root.join(PAGE)) {
        Ok(text) => Ok(normalize_newlines(&text)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(String::new()),
        Err(error) => Err(format!("{PAGE}: {error}")),
    }
}

pub(crate) fn write_page(root: &Path, text: &str) -> Result<(), String> {
    in_context(PAGE, fs::write(root.join(PAGE), text))
}
