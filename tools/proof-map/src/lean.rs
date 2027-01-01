//! Facts read from handwritten Lean files.

use std::collections::{BTreeMap, BTreeSet};

use crate::kernel::KernelPath;
use crate::sources::SourceFile;
use crate::text::{
    LEAN_COMMENTS, char_at, char_before, is_boundary, is_line_start, is_space, is_word,
    leading_word, leftmost_matches, line_anchored_matches, occurrences, skip_required_spaces,
    skip_spaces, strip_comments,
};

/// The Lean namespace Aeneas gives the kernel crate.
const KERNEL_NAMESPACE: &str = "PersistCollectionsProofKernel";
/// Terms that close a goal without a proof.
const ADMITTED_TERMS: [&str; 2] = ["sorry", "native_decide"];
/// Declarations the Lean kernel does not check.
const UNCHECKED_DECLARATIONS: [&str; 3] = ["axiom", "opaque", "unsafe"];
const THEOREM_KEYWORDS: [&str; 2] = ["theorem", "lemma"];
const THEOREM_MODIFIERS: [&str; 2] = ["private", "protected"];
const DEFINITION_KEYWORDS: [&str; 4] = ["def", "abbrev", "structure", "inductive"];
const PRIVATE: [&str; 1] = ["private"];

/// What the scan finds in one Lean file, comments excluded.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct LeanSummary {
    /// Number of `theorem` and `lemma` declarations.
    pub theorems: usize,
    /// Which of `sorry`, `native_decide`, `axiom`, `opaque` and `unsafe` occur.
    pub unproved: BTreeSet<&'static str>,
}

/// A handwritten file in `verification/lean`.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct ProofFile {
    pub summary: LeanSummary,
    /// Translated kernel functions the file names.
    pub named: BTreeSet<KernelPath>,
    /// Whether the file opens the `Classical` namespace.
    pub classical: bool,
}

/// The stem of a Lean file path: `lean/Model.lean` gives `Model`.
pub(crate) fn lean_stem(path: &str) -> &str {
    let file = path.rsplit('/').next().unwrap_or(path);
    file.strip_suffix(".lean").unwrap_or(file)
}

/// One of `keywords` at `pos`, followed by white space. Returns the keyword
/// and the position after the white space.
fn keyword_at<'k>(text: &str, pos: usize, keywords: &[&'k str]) -> Option<(&'k str, usize)> {
    keywords.iter().find_map(|&keyword| {
        let after = pos + text[pos..].strip_prefix(keyword).map(|_| keyword.len())?;
        skip_required_spaces(text, after).map(|end| (keyword, end))
    })
}

fn skip_optional_keyword(text: &str, pos: usize, keywords: &[&str]) -> usize {
    keyword_at(text, pos, keywords).map_or(pos, |(_, end)| end)
}

/// Skips one `@[...]` attribute and the white space after it.
fn skip_attribute(text: &str, pos: usize) -> usize {
    const OPEN: &str = "@[";
    text[pos..]
        .strip_prefix(OPEN)
        .and_then(|inside| inside.find(']'))
        .map_or(pos, |close| skip_spaces(text, pos + OPEN.len() + close + 1))
}

/// A theorem or lemma declaration whose line starts at `pos`. Blank lines, an
/// attribute and a visibility modifier may precede the keyword.
fn theorem_at(text: &str, pos: usize) -> Option<((), usize)> {
    let pos = skip_attribute(text, skip_spaces(text, pos));
    let pos = skip_optional_keyword(text, pos, &THEOREM_MODIFIERS);
    keyword_at(text, pos, &THEOREM_KEYWORDS).map(|(_, end)| ((), end))
}

/// The name of a definition whose line starts at `pos`.
fn definition_at(text: &str, pos: usize) -> Option<(&str, usize)> {
    let pos = skip_optional_keyword(text, skip_spaces(text, pos), &PRIVATE);
    let (_, name_start) = keyword_at(text, pos, &DEFINITION_KEYWORDS)?;
    let name = leading_word(&text[name_start..])?;
    Some((name, name_start + name.len()))
}

/// An admitted term as a whole word at `pos`, or an unchecked declaration
/// whose line starts at `pos`.
fn unproved_at(text: &str, pos: usize) -> Option<(&'static str, usize)> {
    let admitted = ADMITTED_TERMS.iter().find_map(|&term| {
        let end = pos + term.len();
        (text[pos..].starts_with(term) && is_boundary(text, pos) && is_boundary(text, end))
            .then_some((term, end))
    });
    admitted.or_else(|| {
        if !is_line_start(text, pos) {
            return None;
        }
        let start = skip_optional_keyword(text, skip_spaces(text, pos), &PRIVATE);
        UNCHECKED_DECLARATIONS.iter().find_map(|&keyword| {
            let end = start + text[start..].strip_prefix(keyword).map(|_| keyword.len())?;
            let space = char_at(text, end).filter(|&c| is_space(c))?;
            Some((keyword, end + space.len_utf8()))
        })
    })
}

pub(crate) fn theorem_count(stripped: &str) -> usize {
    line_anchored_matches(stripped, theorem_at).len()
}

pub(crate) fn unproved_kinds(stripped: &str) -> BTreeSet<&'static str> {
    leftmost_matches(stripped, unproved_at)
        .into_iter()
        .collect()
}

pub(crate) fn opens_classical(stripped: &str) -> bool {
    stripped.contains("open Classical") || stripped.contains("open scoped Classical")
}

/// Names the file defines itself with `def`, `abbrev`, `structure` or
/// `inductive`.
fn local_definitions(stripped: &str) -> BTreeSet<&str> {
    line_anchored_matches(stripped, definition_at)
        .into_iter()
        .collect()
}

/// Summary of a Lean source after its comments are removed.
pub(crate) fn summarize(stripped: &str) -> LeanSummary {
    LeanSummary {
        theorems: theorem_count(stripped),
        unproved: unproved_kinds(stripped),
    }
}

/// Names written as `module.name`, where `module` is not the tail of a
/// longer dotted name.
fn module_references<'a>(text: &'a str, module: &str) -> Vec<&'a str> {
    let head = format!("{module}.");
    occurrences(text, &head)
        .filter(|&at| !char_before(text, at).is_some_and(|c| is_word(c) || c == '.'))
        .filter_map(|at| leading_word(&text[at + head.len()..]))
        .collect()
}

/// Whether the text names a crate-root function: through the kernel
/// namespace, or bare inside a file that enters that namespace.
fn names_root_function(text: &str, name: &str, in_namespace: bool) -> bool {
    let qualified = format!("{KERNEL_NAMESPACE}.{name}");
    let whole_qualified = |at: usize| is_boundary(text, at + qualified.len());
    let extends_name = |c: char| is_word(c) || c == '.';
    let whole_bare = |at: usize| {
        !char_before(text, at).is_some_and(extends_name)
            && !char_at(text, at + name.len()).is_some_and(|c| extends_name(c) || c == '\'')
    };
    occurrences(text, &qualified).any(whole_qualified)
        || (in_namespace && occurrences(text, name).any(whole_bare))
}

/// The translated kernel functions one stripped proof file names.
fn named_functions(
    stripped: &str,
    by_module: &BTreeMap<&str, BTreeSet<&str>>,
) -> BTreeSet<KernelPath> {
    // A file that defines the name itself is talking about its own model.
    let local = local_definitions(stripped);
    let in_namespace = stripped.contains(&format!("namespace {KERNEL_NAMESPACE}"));
    let mut named = BTreeSet::new();
    for (&module, names) in by_module {
        if module.is_empty() {
            // Root functions are referenced through the kernel namespace.
            named.extend(
                names
                    .iter()
                    .filter(|name| !local.contains(*name))
                    .filter(|name| names_root_function(stripped, name, in_namespace))
                    .map(|name| KernelPath::new(module, name)),
            );
        } else {
            named.extend(
                module_references(stripped, module)
                    .into_iter()
                    .filter(|name| names.contains(name))
                    .map(|name| KernelPath::new(module, name)),
            );
        }
    }
    named
}

/// For each handwritten verification file, by stem: theorem count, unproved
/// steps and the functions of `translated` it names.
pub(crate) fn proofs_about(
    files: &[SourceFile],
    translated: &BTreeSet<KernelPath>,
) -> BTreeMap<String, ProofFile> {
    let mut by_module: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for path in translated {
        by_module
            .entry(&path.module)
            .or_default()
            .insert(&path.name);
    }
    files
        .iter()
        .map(|file| {
            let stripped = strip_comments(&file.text, &LEAN_COMMENTS);
            let proof = ProofFile {
                summary: summarize(&stripped),
                named: named_functions(&stripped, &by_module),
                classical: opens_classical(&stripped),
            };
            (lean_stem(&file.path).to_string(), proof)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn theorems_are_counted_at_line_starts() {
        let text = "\
theorem a : True := trivial
  lemma b : True := trivial
@[simp] theorem c : True := trivial
@[simp, grind]
private theorem d : True := trivial
protected lemma e : True := trivial
def theorem_like := 1
example : True := by have theorem := 1
theoremx f : True := trivial
noncomputable theorem g : True := trivial
";
        assert_eq!(theorem_count(text), 5);
    }

    #[test]
    fn a_theorem_after_blank_lines_is_counted_once() {
        assert_eq!(theorem_count("\n\n\ntheorem a : True := trivial\n"), 1);
        // The white space after the keyword may run into the next line start.
        assert_eq!(theorem_count("theorem\ntheorem b"), 2);
    }

    #[test]
    fn unproved_steps_need_whole_words_and_line_starts() {
        let kinds = |text: &str| unproved_kinds(text).into_iter().collect::<Vec<_>>();
        assert_eq!(kinds("  exact sorry\n"), ["sorry"]);
        assert_eq!(kinds("by native_decide"), ["native_decide"]);
        assert_eq!(kinds("sorry'"), ["sorry"]);
        assert!(kinds("sorryNot not_sorry sorry_x").is_empty());
        assert_eq!(
            kinds("private axiom a : True\n  opaque b : Nat\n"),
            ["axiom", "opaque"]
        );
        assert_eq!(kinds("\n\nunsafe def f := 1"), ["unsafe"]);
        assert!(kinds("the axiom of choice\nopaqueness\naxiom").is_empty());
        assert_eq!(
            kinds("axiom a : True\nexample : True := sorry\n"),
            ["axiom", "sorry"]
        );
    }

    #[test]
    fn comments_hide_unproved_steps() {
        let text = "/- sorry -/\ntheorem a : True := trivial -- sorry\n";
        let summary = summarize(&strip_comments(text, &LEAN_COMMENTS));
        assert_eq!(summary.theorems, 1);
        assert!(summary.unproved.is_empty());
    }

    #[test]
    fn classical_namespace_is_detected() {
        assert!(opens_classical("open Classical in\n"));
        assert!(opens_classical("open scoped Classical\n"));
        assert!(!opens_classical("open Nat Classical\n"));
    }

    fn translated() -> BTreeSet<KernelPath> {
        BTreeSet::from([
            KernelPath::new("", "ceil_div"),
            KernelPath::new("", "encode"),
            KernelPath::new("replica", "hold"),
            KernelPath::new("replica", "merge"),
        ])
    }

    fn named(text: &str) -> Vec<String> {
        let files = [SourceFile {
            path: "verification/lean/Sample.lean".to_string(),
            text: text.to_string(),
        }];
        let proofs = proofs_about(&files, &translated());
        proofs["Sample"]
            .named
            .iter()
            .map(KernelPath::to_string)
            .collect()
    }

    #[test]
    fn module_functions_are_named_through_their_module() {
        assert_eq!(named("theorem t : replica.hold x = y"), ["replica::hold"]);
        assert_eq!(named("theorem t : (replica.merge' x)"), ["replica::merge"]);
        assert!(named("my_replica.hold x.replica.hold replica.holder hold").is_empty());
        assert!(named("-- replica.hold\n").is_empty());
    }

    #[test]
    fn root_functions_need_the_kernel_namespace() {
        assert!(named("theorem t : ceil_div a b = c").is_empty());
        assert_eq!(
            named("theorem t : PersistCollectionsProofKernel.ceil_div a b = c"),
            ["ceil_div"]
        );
        assert!(named("PersistCollectionsProofKernel.ceil_div_spec").is_empty());
        assert_eq!(
            named("namespace PersistCollectionsProofKernel\ntheorem t : ceil_div a b = c"),
            ["ceil_div"]
        );
        let primed = "namespace PersistCollectionsProofKernel\nceil_div' x.ceil_div ceil_div.go";
        assert!(named(primed).is_empty());
    }

    #[test]
    fn a_locally_defined_name_is_the_files_own_model() {
        let text = "\
namespace PersistCollectionsProofKernel
private def encode (x : Nat) := x
theorem t : encode 1 = ceil_div 1 1
";
        assert_eq!(named(text), ["ceil_div"]);
    }
}
