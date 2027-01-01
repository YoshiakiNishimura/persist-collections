//! Links between Lean files and Rust files that documents and models state.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::lean::{LeanSummary, lean_stem, summarize};
use crate::models::{MODELS_HOME, Model};
use crate::sources::SourceFile;
use crate::text::{
    LEAN_COMMENTS, is_boundary, is_space, is_word, leftmost_matches, line_starts, occurrences,
    paragraphs, run_len, split_lines, strip_comments,
};

/// Directories whose Rust files a model may name.
const MODEL_SOURCE_ROOTS: [&str; 3] = ["src", "proof-kernel/src", "tests"];
/// The directory of the production crate.
const PRODUCTION_ROOT: [&str; 1] = ["src"];
/// How `lean/README.md` links a Rust file.
const README_LINK_PREFIX: &str = "](../";

/// Rust files that documents link next to a Lean file, by Lean path without
/// its extension.
pub(crate) type DocumentLinks = BTreeMap<String, BTreeSet<String>>;

/// A handwritten model in `lean/`.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct ModelFile {
    pub summary: LeanSummary,
    /// The Rust files the model describes.
    pub sources: BTreeSet<String>,
}

/// A model whose link to Rust code needs a decision by a person.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum ModelError {
    /// The model is not in the hand-maintained table.
    Unmapped { file: String },
    /// The model is mapped to Rust files that do not exist.
    MissingSources { file: String, missing: Vec<String> },
}

impl fmt::Display for ModelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unmapped { file } => {
                write!(f, "lean/{file} is new: add it to MODELS in {MODELS_HOME}")
            }
            Self::MissingSources { file, missing } => {
                write!(f, "lean/{file} is mapped to missing files: {missing:?}")
            }
        }
    }
}

/// A path `<root>/<segments>.rs` at `pos`, for one of `roots`. The segments
/// are word characters and slashes.
fn rust_path_at<'a>(text: &'a str, pos: usize, roots: &[&str]) -> Option<(&'a str, usize)> {
    const EXTENSION: &str = ".rs";
    let rest = &text[pos..];
    roots.iter().find_map(|root| {
        let segments = rest.strip_prefix(root)?.strip_prefix('/')?;
        let len = run_len(segments, |c| is_word(c) || c == '/');
        let complete = len > 0 && segments[len..].starts_with(EXTENSION);
        let end = pos + root.len() + 1 + len + EXTENSION.len();
        complete.then(|| (&text[pos..end], end))
    })
}

/// Rust paths under `roots` that stand as whole words in running text.
///
/// A root that follows a named directory is the tail of a longer path, such
/// as the `src` in `tools/bench/src/x.rs`, and names a file elsewhere. A
/// relative prefix such as `../src/x.rs` still names the production file.
fn rust_paths<'a>(text: &'a str, roots: &[&str]) -> Vec<&'a str> {
    leftmost_matches(text, |text, pos| {
        rust_path_at(text, pos, roots).filter(|&(_, end)| {
            is_boundary(text, pos) && is_boundary(text, end) && !inside_longer_path(text, pos)
        })
    })
}

/// Whether the text before `pos` ends in a directory name and a slash.
fn inside_longer_path(text: &str, pos: usize) -> bool {
    text[..pos]
        .strip_suffix('/')
        .and_then(|before| before.chars().next_back())
        .is_some_and(|c| is_word(c) || c == '-')
}

/// Rust paths that `lean/README.md` links as `](../<path>`.
fn readme_links(section: &str) -> Vec<&str> {
    leftmost_matches(section, |text, pos| {
        text[pos..].strip_prefix(README_LINK_PREFIX)?;
        rust_path_at(text, pos + README_LINK_PREFIX.len(), &MODEL_SOURCE_ROOTS)
    })
}

/// Splits a Markdown document at its second-level headings.
fn sections(text: &str) -> Vec<&str> {
    const HEADING: &str = "## ";
    let mut pieces = Vec::new();
    let mut start = 0;
    for at in line_starts(text).filter(|&at| text[at..].starts_with(HEADING)) {
        pieces.push(&text[start..at]);
        start = at + HEADING.len();
    }
    pieces.push(&text[start..]);
    pieces
}

/// Whether the text names `<stem>.lean` as a whole word.
fn mentions_lean_file(text: &str, stem: &str) -> bool {
    let file = format!("{stem}.lean");
    occurrences(text, &file).any(|at| is_boundary(text, at) && is_boundary(text, at + file.len()))
}

/// Handwritten models in `lean/`, by stem: theorem counts and the Rust files
/// each one describes. The files are those the model text names, those its
/// section of `lean/README.md` links, and those the `table` lists.
pub(crate) fn model_files(
    files: &[SourceFile],
    readme: &str,
    table: &[Model],
    exists: impl Fn(&str) -> bool,
) -> Result<BTreeMap<String, ModelFile>, ModelError> {
    let sections = sections(readme);
    let mut models = BTreeMap::new();
    for file in files {
        let stem = lean_stem(&file.path);
        let file_name = || format!("{stem}.lean");
        let mut sources: BTreeSet<&str> = rust_paths(&file.text, &MODEL_SOURCE_ROOTS)
            .into_iter()
            .collect();
        for section in sections.iter().filter(|s| mentions_lean_file(s, stem)) {
            sources.extend(readme_links(section));
        }
        let (_, mapped) = table
            .iter()
            .find(|(name, _)| *name == stem)
            .ok_or_else(|| ModelError::Unmapped { file: file_name() })?;
        sources.extend(mapped.iter());
        let missing: Vec<String> = sources
            .iter()
            .filter(|source| !exists(source))
            .map(|source| (*source).to_string())
            .collect();
        if !missing.is_empty() {
            return Err(ModelError::MissingSources {
                file: file_name(),
                missing,
            });
        }
        let model = ModelFile {
            summary: summarize(&strip_comments(&file.text, &LEAN_COMMENTS)),
            sources: sources.into_iter().map(String::from).collect(),
        };
        models.insert(stem.to_string(), model);
    }
    Ok(models)
}

/// The target of a Markdown link to a Lean or Rust file at `pos`:
/// `](<target>)`, where the target may carry a `#anchor` or `:line` suffix.
fn link_target_at(text: &str, pos: usize) -> Option<(&str, usize)> {
    let rest = text[pos..].strip_prefix("](")?;
    let len = run_len(rest, |c| is_word(c) || matches!(c, '.' | '/' | '-'));
    let target = &rest[..len];
    let stem = target
        .strip_suffix(".lean")
        .or_else(|| target.strip_suffix(".rs"))?;
    if stem.is_empty() {
        return None;
    }
    let after = &rest[len..];
    let after_anchor = after
        .strip_prefix([':', '#'])
        .and_then(|anchor| {
            let len = run_len(anchor, |c| is_word(c) || c == '-');
            (len > 0).then(|| &anchor[len..])
        })
        .unwrap_or(after);
    after_anchor
        .starts_with(')')
        .then(|| (target, text.len() - after_anchor.len() + 1))
}

fn link_targets(unit: &str) -> Vec<&str> {
    leftmost_matches(unit, link_target_at)
}

/// The repository path a link in `document` points at, resolved without the
/// file system. A link that leaves the repository has no path.
pub(crate) fn resolve_link(document: &str, target: &str) -> Option<String> {
    if target.starts_with('/') {
        return None;
    }
    let mut parts: Vec<&str> = document.split('/').collect();
    parts.pop();
    for part in target.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            name => parts.push(name),
        }
    }
    Some(parts.join("/"))
}

/// Whether a repository path is a handwritten Lean file directly in `lean/`
/// or `verification/lean/`.
fn is_handwritten_lean(path: &str) -> bool {
    let local = path.strip_prefix("verification/").unwrap_or(path);
    local
        .strip_prefix("lean/")
        .and_then(|file| file.strip_suffix(".lean"))
        .is_some_and(|stem| !stem.is_empty() && stem.chars().all(is_word))
}

/// The units of a document within which two links count as related: a
/// paragraph, or one row of a table.
fn link_units(text: &str) -> Vec<&str> {
    paragraphs(text)
        .into_iter()
        .flat_map(|block| {
            if block.trim_start_matches(is_space).starts_with('|') {
                split_lines(block)
            } else {
                vec![block]
            }
        })
        .collect()
}

/// Rust files that a document links next to a Lean file, by Lean file.
///
/// Two links count as related when they share a paragraph or a table row.
/// A Lean file linked with no production file beside it gets an empty entry.
pub(crate) fn documented_links(
    documents: &[&SourceFile],
    exists: impl Fn(&str) -> bool,
) -> DocumentLinks {
    let mut links = DocumentLinks::new();
    for document in documents {
        for unit in link_units(&document.text) {
            let targets: Vec<String> = link_targets(unit)
                .into_iter()
                .filter_map(|target| resolve_link(&document.path, target))
                .filter(|path| exists(path))
                .collect();
            let production = || targets.iter().filter(|path| path.starts_with("src/"));
            for lean in targets.iter().filter(|path| is_handwritten_lean(path)) {
                links
                    .entry(lean.strip_suffix(".lean").unwrap_or(lean).to_string())
                    .or_default()
                    .extend(production().cloned());
            }
        }
    }
    links
}

/// Production files named by any proof document, Lean file, table entry or
/// documented link.
pub(crate) fn documented_sources(
    texts: &[&str],
    table: &[Model],
    links: &DocumentLinks,
    exists: impl Fn(&str) -> bool,
) -> BTreeSet<String> {
    let in_text = texts
        .iter()
        .flat_map(|text| rust_paths(text, &PRODUCTION_ROOT));
    let in_table = table
        .iter()
        .flat_map(|(_, sources)| sources.iter().copied());
    let in_links = links.values().flatten().map(String::as_str);
    in_text
        .chain(in_table)
        .chain(in_links)
        .filter(|path| exists(path))
        .map(String::from)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn file(path: &str, text: &str) -> SourceFile {
        SourceFile {
            path: path.to_string(),
            text: text.to_string(),
        }
    }

    #[test]
    fn rust_paths_need_identifier_boundaries() {
        let text = "see src/a/b_c.rs, proof-kernel/src/lib.rs and tests/t.rs; \
not xsrc/no.rs src/no.rsx src/.rs srcs/no.rs";
        assert_eq!(
            rust_paths(text, &MODEL_SOURCE_ROOTS),
            ["src/a/b_c.rs", "proof-kernel/src/lib.rs", "tests/t.rs"]
        );
    }

    #[test]
    fn the_tail_of_a_longer_path_is_not_a_production_path() {
        assert!(rust_paths("proof-kernel/src/replica.rs", &PRODUCTION_ROOT).is_empty());
        assert!(
            rust_paths("tools/bench/src/experiments/insert.rs", &MODEL_SOURCE_ROOTS).is_empty()
        );
        assert_eq!(
            rust_paths("(src/replica.rs) ../src/x.rs a/src/y.rs", &PRODUCTION_ROOT),
            ["src/replica.rs", "src/x.rs"]
        );
        assert_eq!(
            rust_paths("src/a.rs.rs src/b.rs.", &PRODUCTION_ROOT),
            ["src/a.rs", "src/b.rs"]
        );
    }

    #[test]
    fn readme_links_are_relative_to_lean() {
        let section =
            "[a](../src/a.rs) [k](../proof-kernel/src/k.rs#L1) [b](src/b.rs) [c](../docs/c.rs)";
        assert_eq!(readme_links(section), ["src/a.rs", "proof-kernel/src/k.rs"]);
    }

    #[test]
    fn sections_split_at_second_level_headings() {
        let text = "# Title\nintro\n## One\nbody ## not a heading\n### deeper\n## Two\nend";
        assert_eq!(
            sections(text),
            [
                "# Title\nintro\n",
                "One\nbody ## not a heading\n### deeper\n",
                "Two\nend"
            ]
        );
    }

    #[test]
    fn lean_file_mentions_are_whole_words() {
        assert!(mentions_lean_file("see Model.lean.", "Model"));
        assert!(mentions_lean_file("(lean/Model.lean)", "Model"));
        assert!(!mentions_lean_file("see BigModel.lean", "Model"));
        assert!(!mentions_lean_file("see Model.leanx", "Model"));
    }

    const TABLE: &[Model] = &[("Model", &["src/operations.rs"]), ("Alone", &[])];

    #[test]
    fn model_sources_merge_text_readme_and_table() {
        let files = [
            file("lean/Alone.lean", "theorem a : True := trivial\n"),
            file(
                "lean/Model.lean",
                "/- Mirrors src/apply.rs. -/\ntheorem a : True := trivial\nlemma b : True := sorry\n",
            ),
        ];
        let readme =
            "## Model.lean\nSee [codec](../src/codec.rs).\n## Other.lean\n[x](../src/other.rs)\n";
        let models = model_files(&files, readme, TABLE, |_| true).unwrap();
        assert!(models["Alone"].sources.is_empty());
        assert_eq!(models["Model"].summary.theorems, 2);
        assert_eq!(models["Model"].summary.unproved, BTreeSet::from(["sorry"]));
        assert_eq!(
            models["Model"].sources.iter().collect::<Vec<_>>(),
            ["src/apply.rs", "src/codec.rs", "src/operations.rs"]
        );
    }

    #[test]
    fn model_errors_name_the_file_and_the_table() {
        let new = [file("lean/New.lean", "")];
        let error = model_files(&new, "", TABLE, |_| true).unwrap_err();
        assert_eq!(
            error.to_string(),
            "lean/New.lean is new: add it to MODELS in tools/proof-map/src/models.rs"
        );
        let mapped = [file("lean/Model.lean", "")];
        let error = model_files(&mapped, "", TABLE, |_| false).unwrap_err();
        assert_eq!(
            error.to_string(),
            "lean/Model.lean is mapped to missing files: [\"src/operations.rs\"]"
        );
    }

    #[test]
    fn link_targets_accept_anchors_and_reject_other_files() {
        let unit = "[a](../lean/A.lean) [b](../src/b.rs#L10) [c](src/c.rs:12) [d](x.md) \
[e](https://example.org/e.rs) [f](.rs) [g](g.rs#) [h](h.lean more)";
        assert_eq!(
            link_targets(unit),
            ["../lean/A.lean", "../src/b.rs", "src/c.rs"]
        );
    }

    #[test]
    fn links_resolve_inside_the_repository_only() {
        assert_eq!(
            resolve_link("docs/a.md", "../src/x.rs").as_deref(),
            Some("src/x.rs")
        );
        assert_eq!(
            resolve_link("README.md", "./lean/./A.lean").as_deref(),
            Some("lean/A.lean")
        );
        assert_eq!(resolve_link("README.md", "../src/x.rs"), None);
        assert_eq!(resolve_link("docs/a.md", "/src/x.rs"), None);
    }

    #[test]
    fn handwritten_lean_files_sit_directly_in_their_directory() {
        assert!(is_handwritten_lean("lean/Model.lean"));
        assert!(is_handwritten_lean("verification/lean/Folding.lean"));
        assert!(!is_handwritten_lean(
            "verification/lean/Generated/Funs.lean"
        ));
        assert!(!is_handwritten_lean("docs/lean/Model.lean"));
        assert!(!is_handwritten_lean("lean/.lean"));
    }

    #[test]
    fn links_relate_within_a_paragraph_or_a_table_row() {
        let text = "\
Intro [A](../lean/A.lean) and
[a](../src/a.rs).

[B](../verification/lean/B.lean) alone.

| [C](../verification/lean/C.lean) | [c](../src/c.rs) |
| [D](../verification/lean/D.lean) | [gone](../src/gone.rs) |
| none | [e](../src/e.rs) |
";
        let document = file("docs/page.md", text);
        let links = documented_links(&[&document], |path| path != "src/gone.rs");
        let shown: Vec<(&str, Vec<&str>)> = links
            .iter()
            .map(|(lean, rust)| (lean.as_str(), rust.iter().map(String::as_str).collect()))
            .collect();
        assert_eq!(
            shown,
            [
                ("lean/A", vec!["src/a.rs"]),
                ("verification/lean/B", vec![]),
                ("verification/lean/C", vec!["src/c.rs"]),
                ("verification/lean/D", vec![]),
            ]
        );
    }

    #[test]
    fn documented_sources_keep_existing_production_files() {
        let links = DocumentLinks::from([(
            "lean/A".to_string(),
            BTreeSet::from(["src/linked.rs".to_string()]),
        )]);
        let named = documented_sources(
            &["uses src/text.rs and src/gone.rs and tests/t.rs"],
            TABLE,
            &links,
            |path| path != "src/gone.rs",
        );
        assert_eq!(
            named.iter().collect::<Vec<_>>(),
            ["src/linked.rs", "src/operations.rs", "src/text.rs"]
        );
    }
}
