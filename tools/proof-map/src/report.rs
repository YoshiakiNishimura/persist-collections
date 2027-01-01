//! Stage 3: the report model, derived from the facts.
//!
//! Every count and every list on the page is decided here. Rendering only
//! formats what this module computed.

use std::collections::{BTreeMap, BTreeSet};

use crate::facts::Facts;
use crate::kernel::{KernelPath, reached};

/// The counts of the summary table.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Summary {
    pub functions: usize,
    pub translated: usize,
    pub proved_about: usize,
    pub used: usize,
    pub reached_indirectly: usize,
    pub proof_files: usize,
    pub proof_files_about_kernel: usize,
    pub proof_theorems: usize,
    pub model_files: usize,
    pub model_theorems: usize,
}

/// One kernel module: counts over its public functions.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct ModuleRow {
    pub module: String,
    pub functions: usize,
    pub translated: usize,
    pub proved_about: usize,
    pub used: usize,
    pub production_files: Vec<String>,
}

/// Public kernel functions for which one of the links is absent.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Gaps {
    /// Used by production but named by no proof file.
    pub unproved: Vec<KernelPath>,
    /// Reached from production only through another kernel function.
    pub indirect: Vec<KernelPath>,
    /// Not reached by name from production.
    pub unused: Vec<KernelPath>,
    /// Public but not translated.
    pub untranslated: Vec<KernelPath>,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct FunctionRow {
    pub path: KernelPath,
    pub translated: bool,
    pub proof_files: Vec<String>,
    pub production_files: Vec<String>,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct TraitRow {
    pub path: KernelPath,
    pub production_files: Vec<String>,
}

/// A Lean file with its theorem count and the Rust files linked to it.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct ModelRow {
    pub stem: String,
    pub theorems: usize,
    pub rust_files: Vec<String>,
}

/// Files in `verification/lean` that name no translated kernel function.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Standalone {
    pub count: usize,
    /// Those a document links next to a production file.
    pub linked: Vec<ModelRow>,
    /// The rest, with theorem counts.
    pub others: Vec<(String, usize)>,
}

/// A production file with no Lean link.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct UnlinkedRow {
    pub path: String,
    pub lines: usize,
    /// Lean files whose name matches the Rust file.
    pub same_name: Vec<String>,
}

#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Unlinked {
    /// Longest file first; files of equal length keep the listing order.
    pub rows: Vec<UnlinkedRow>,
    /// Total lines of the files that do have a link.
    pub covered_lines: usize,
}

/// Everything the generated section shows.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Report {
    pub summary: Summary,
    pub modules: Vec<ModuleRow>,
    pub gaps: Gaps,
    pub functions: Vec<FunctionRow>,
    pub traits: Vec<TraitRow>,
    pub models: Vec<ModelRow>,
    pub standalone: Standalone,
    /// Lean files with unproved steps and the kinds found, by file.
    pub unproved: Vec<(String, Vec<&'static str>)>,
    /// Files in `verification/lean` that open the `Classical` namespace.
    pub classical_files: usize,
    pub unlinked: Unlinked,
}

fn sorted(files: Option<&BTreeSet<String>>) -> Vec<String> {
    files.into_iter().flatten().cloned().collect()
}

/// Lean stems whose lower-case form equals the Rust file name, or the names
/// of its directory and file joined, underscores removed.
fn same_name_stems(path: &str, stems: &BTreeSet<&str>) -> Vec<String> {
    let parts: Vec<String> = path
        .strip_suffix(".rs")
        .unwrap_or(path)
        .split('/')
        .skip(1)
        .map(|part| part.replace('_', ""))
        .collect();
    let last_two = parts[parts.len().saturating_sub(2)..].concat();
    let last = parts.last().cloned().unwrap_or_default();
    stems
        .iter()
        .filter(|stem| {
            let lower = stem.to_lowercase();
            lower == last || lower == last_two
        })
        .map(|stem| stem.to_string())
        .collect()
}

fn count(functions: &BTreeSet<KernelPath>, keep: impl Fn(&KernelPath) -> bool) -> usize {
    functions.iter().filter(|path| keep(path)).count()
}

fn select(functions: &BTreeSet<KernelPath>, keep: impl Fn(&KernelPath) -> bool) -> Vec<KernelPath> {
    functions
        .iter()
        .filter(|path| keep(path))
        .cloned()
        .collect()
}

/// Derives the report from the facts.
pub(crate) fn derive(facts: &Facts) -> Report {
    let functions = &facts.items.functions;
    let callers = |path: &KernelPath| facts.callers.get(path);
    let used = |path: &KernelPath| callers(path).is_some_and(|files| !files.is_empty());
    let translated = |path: &KernelPath| facts.extracted.contains(path);

    let mut proved_by: BTreeMap<&KernelPath, BTreeSet<&str>> = BTreeMap::new();
    for (stem, proof) in &facts.proofs {
        for path in &proof.named {
            proved_by.entry(path).or_default().insert(stem);
        }
    }
    let proved = |path: &KernelPath| proved_by.contains_key(path);
    let live = reached(
        functions.iter().filter(|path| used(path)).cloned(),
        &facts.calls,
    );

    let gaps = Gaps {
        unproved: select(functions, |path| used(path) && !proved(path)),
        indirect: select(functions, |path| !used(path) && live.contains(path)),
        unused: select(functions, |path| !used(path) && !live.contains(path)),
        untranslated: select(functions, |path| !translated(path)),
    };
    let standalone_stems: Vec<&String> = facts
        .proofs
        .iter()
        .filter(|(_, proof)| proof.named.is_empty())
        .map(|(stem, _)| stem)
        .collect();
    let summary = Summary {
        functions: functions.len(),
        translated: count(functions, translated),
        proved_about: count(functions, proved),
        used: count(functions, used),
        reached_indirectly: gaps.indirect.len(),
        proof_files: facts.proofs.len(),
        proof_files_about_kernel: facts.proofs.len() - standalone_stems.len(),
        proof_theorems: facts
            .proofs
            .values()
            .map(|proof| proof.summary.theorems)
            .sum(),
        model_files: facts.models.len(),
        model_theorems: facts
            .models
            .values()
            .map(|model| model.summary.theorems)
            .sum(),
    };

    let module_names: BTreeSet<&str> = functions.iter().map(|path| path.module.as_str()).collect();
    let modules = module_names
        .into_iter()
        .map(|module| {
            let in_module = |path: &KernelPath| path.module == module;
            let files: BTreeSet<&String> = functions
                .iter()
                .filter(|path| path.module == module)
                .filter_map(callers)
                .flatten()
                .collect();
            ModuleRow {
                module: module.to_string(),
                functions: count(functions, in_module),
                translated: count(functions, |path| in_module(path) && translated(path)),
                proved_about: count(functions, |path| in_module(path) && proved(path)),
                used: count(functions, |path| in_module(path) && used(path)),
                production_files: files.into_iter().cloned().collect(),
            }
        })
        .collect();

    let function_rows = functions
        .iter()
        .map(|path| FunctionRow {
            path: path.clone(),
            translated: translated(path),
            proof_files: proved_by
                .get(path)
                .into_iter()
                .flatten()
                .map(|stem| stem.to_string())
                .collect(),
            production_files: sorted(callers(path)),
        })
        .collect();
    let traits = facts
        .items
        .traits
        .iter()
        .map(|path| TraitRow {
            path: path.clone(),
            production_files: sorted(callers(path)),
        })
        .collect();
    let models = facts
        .models
        .iter()
        .map(|(stem, model)| ModelRow {
            stem: stem.clone(),
            theorems: model.summary.theorems,
            rust_files: model.sources.iter().cloned().collect(),
        })
        .collect();

    let mut standalone = Standalone {
        count: standalone_stems.len(),
        ..Standalone::default()
    };
    for stem in standalone_stems {
        let theorems = facts.proofs[stem].summary.theorems;
        match facts.links.get(&format!("verification/lean/{stem}")) {
            Some(files) if !files.is_empty() => standalone.linked.push(ModelRow {
                stem: stem.clone(),
                theorems,
                rust_files: files.iter().cloned().collect(),
            }),
            _ => standalone.others.push((stem.clone(), theorems)),
        }
    }

    let flagged_proofs = facts
        .proofs
        .iter()
        .map(|(stem, proof)| (stem.clone(), &proof.summary.unproved));
    let flagged_models = facts
        .models
        .iter()
        .map(|(stem, model)| (format!("lean/{stem}"), &model.summary.unproved));
    let unproved: BTreeMap<String, Vec<&'static str>> = flagged_proofs
        .chain(flagged_models)
        .filter(|(_, kinds)| !kinds.is_empty())
        .map(|(name, kinds)| (name, kinds.iter().copied().collect()))
        .collect();

    let kernel_users: BTreeSet<&String> = facts.callers.values().flatten().collect();
    let linked = |path: &String| kernel_users.contains(path) || facts.documented.contains(path);
    let stems: BTreeSet<&str> = facts
        .proofs
        .keys()
        .chain(facts.models.keys())
        .map(String::as_str)
        .collect();
    let mut rows: Vec<UnlinkedRow> = facts
        .production_lines
        .iter()
        .filter(|(path, _)| !linked(path))
        .map(|(path, lines)| UnlinkedRow {
            path: path.clone(),
            lines: *lines,
            same_name: same_name_stems(path, &stems),
        })
        .collect();
    rows.sort_by_key(|row| std::cmp::Reverse(row.lines));
    let line_counts: BTreeMap<&String, usize> = facts
        .production_lines
        .iter()
        .map(|(path, lines)| (path, *lines))
        .collect();
    let covered_lines = kernel_users
        .iter()
        .copied()
        .chain(&facts.documented)
        .collect::<BTreeSet<&String>>()
        .into_iter()
        .filter_map(|path| line_counts.get(path))
        .sum();

    Report {
        summary,
        modules,
        gaps,
        functions: function_rows,
        traits,
        models,
        standalone,
        unproved: unproved.into_iter().collect(),
        classical_files: facts
            .proofs
            .values()
            .filter(|proof| proof.classical)
            .count(),
        unlinked: Unlinked {
            rows,
            covered_lines,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn same_name_matches_file_or_directory_and_file() {
        let stems = BTreeSet::from(["BPlusTree", "CowBtree", "Maintenance", "Other"]);
        assert_eq!(same_name_stems("src/b_plus_tree.rs", &stems), ["BPlusTree"]);
        assert_eq!(
            same_name_stems("src/cow_btree/maintenance.rs", &stems),
            ["Maintenance"]
        );
        assert_eq!(same_name_stems("src/cow/btree.rs", &stems), ["CowBtree"]);
        assert!(same_name_stems("src/cow/b/tree.rs", &stems).is_empty());
        assert!(same_name_stems("src/lib.rs", &stems).is_empty());
    }
}
