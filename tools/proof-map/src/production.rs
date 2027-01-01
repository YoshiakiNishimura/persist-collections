//! Which production source files name which kernel items.

use std::collections::{BTreeMap, BTreeSet};

use crate::kernel::{KERNEL_CRATE, KernelItems, KernelPath};
use crate::sources::SourceFile;
use crate::text::{
    RUST_COMMENTS, char_before, is_space, is_word, leading_word, leftmost_matches, occurrences,
    skip_required_spaces, strip_comments, trim,
};

/// Source files of the main crate that name each kernel function or trait.
pub(crate) type Callers = BTreeMap<KernelPath, BTreeSet<String>>;

/// One name a `use` declaration brings into scope.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct UseItem {
    /// The path segments after the common prefix was distributed.
    pub path: Vec<String>,
    /// The local name: the `as` alias, or the last segment.
    pub local: String,
}

/// Expands a use tree such as `a::{b, c::d as e}` into one item per leaf.
pub(crate) fn expand_use(tree: &str) -> Vec<UseItem> {
    let mut items = Vec::new();
    expand_use_into(tree, &[], &mut items);
    items
}

fn expand_use_into(tree: &str, prefix: &[String], items: &mut Vec<UseItem>) {
    let tree = trim(tree);
    if tree.is_empty() {
        return;
    }
    let mut path = prefix.to_vec();
    let Some(brace) = tree.find('{') else {
        let (name, alias) = match tree.split_once(" as ") {
            Some((name, alias)) => (trim(name), trim(alias)),
            None => (tree, ""),
        };
        path.extend(segments(name).map(String::from));
        let local = if alias.is_empty() {
            path.last().cloned().unwrap_or_default()
        } else {
            alias.to_string()
        };
        items.push(UseItem { path, local });
        return;
    };
    path.extend(
        tree[..brace]
            .split("::")
            .map(trim)
            .filter(|segment| !segment.is_empty())
            .map(String::from),
    );
    for item in split_top_level(group_body(tree, brace)) {
        expand_use_into(item, &path, items);
    }
}

fn segments(path: &str) -> impl Iterator<Item = &str> {
    path.split("::").filter(|segment| !segment.is_empty())
}

/// The text between the brace at `open` and the last closing brace. A tree
/// with no closing brace loses its last character instead.
fn group_body(tree: &str, open: usize) -> &str {
    let close = tree
        .rfind('}')
        .unwrap_or_else(|| tree.len() - tree.chars().next_back().map_or(0, char::len_utf8));
    tree.get(open + 1..close).unwrap_or("")
}

/// Splits at the commas that are outside every nested brace.
fn split_top_level(body: &str) -> Vec<&str> {
    let mut items = Vec::new();
    let mut depth = 0i64;
    let mut start = 0;
    for (at, c) in body.char_indices() {
        match c {
            '{' => depth += 1,
            '}' => depth -= 1,
            ',' if depth == 0 => {
                items.push(&body[start..at]);
                start = at + 1;
            }
            _ => {}
        }
    }
    items.push(&body[start..]);
    items
}

/// Whether the keyword `use` starts at `pos`, not as the tail of a word.
fn use_keyword_end(text: &str, pos: usize) -> Option<usize> {
    const KEYWORD: &str = "use";
    let starts_word = !char_before(text, pos).is_some_and(is_word);
    (starts_word && text[pos..].starts_with(KEYWORD))
        .then_some(pos + KEYWORD.len())
        .and_then(|end| skip_required_spaces(text, end))
}

/// The tree of a `use <kernel crate>...;` declaration at `pos`: the text
/// between the crate name and the semicolon. It is `::path`, ` as alias` or
/// empty.
fn kernel_use_at(text: &str, pos: usize) -> Option<(&str, usize)> {
    let start = use_keyword_end(text, pos)?;
    let rest = text[start..].strip_prefix(KERNEL_CRATE)?;
    let tree_start = text.len() - rest.len();
    let tree_len = if rest.starts_with("::") {
        rest.find(';')?
    } else if rest.starts_with(';') {
        0
    } else {
        const AS: &str = "as";
        let keyword = skip_required_spaces(rest, 0)?;
        let after_keyword = keyword + rest[keyword..].strip_prefix(AS).map(|_| AS.len())?;
        let alias = skip_required_spaces(rest, after_keyword)?;
        let end = alias + leading_word(&rest[alias..])?.len();
        rest[end..].starts_with(';').then_some(end)?
    };
    Some((&rest[..tree_len], tree_start + tree_len + 1))
}

/// The tree of a `use <local>::...;` declaration at `pos`.
fn local_use_at<'a>(text: &'a str, pos: usize, local: &str) -> Option<(&'a str, usize)> {
    let start = use_keyword_end(text, pos)?;
    let rest = text[start..].strip_prefix(local)?.strip_prefix("::")?;
    let len = rest.find(';').filter(|&len| len > 0)?;
    Some((&rest[..len], text.len() - rest.len() + len + 1))
}

/// A path written out in full, `<kernel crate>::a::b`, at `pos`. Only the
/// first two segments identify the item.
fn qualified_path_at(text: &str, pos: usize) -> Option<(KernelPath, usize)> {
    let mut rest = text[pos..].strip_prefix(KERNEL_CRATE)?;
    let mut parts = Vec::new();
    while let Some(word) = rest.strip_prefix("::").and_then(leading_word) {
        parts.push(word);
        rest = &rest["::".len() + word.len()..];
    }
    let path = match parts[..] {
        [] => return None,
        [name] => KernelPath::new("", name),
        [module, name, ..] => KernelPath::new(module, name),
    };
    Some((path, text.len() - rest.len()))
}

/// Names reached through a local module name: `local::name`, where `local`
/// is not the tail of a longer path or word.
fn module_qualified_names<'a>(text: &'a str, local: &str) -> Vec<&'a str> {
    let head = format!("{local}::");
    occurrences(text, &head)
        .filter(|&at| !char_before(text, at).is_some_and(|c| is_word(c) || c == ':'))
        .filter_map(|at| leading_word(&text[at + head.len()..]))
        .collect()
}

/// What the `use` declarations of one file import from the kernel.
#[derive(Debug, Default, PartialEq, Eq)]
struct Imports {
    /// Local name of each imported kernel module. The crate root is the
    /// empty module.
    modules: BTreeMap<String, String>,
    /// Items imported by name.
    direct: BTreeSet<KernelPath>,
}

fn kernel_imports(text: &str, modules: &BTreeSet<&str>) -> Imports {
    let mut imports = Imports::default();
    for tree in leftmost_matches(text, kernel_use_at) {
        if tree.contains(" as ") && !tree.contains("::") {
            // `use <kernel crate> as alias;`
            if let Some(alias) = tree.split(is_space).rfind(|word| !word.is_empty()) {
                imports.modules.insert(alias.to_string(), String::new());
            }
            continue;
        }
        for item in expand_use(tree.trim_start_matches(':')) {
            let (Some(first), Some(last)) = (item.path.first(), item.path.last()) else {
                continue;
            };
            if last == "self" {
                let local = if item.local == "self" {
                    first
                } else {
                    &item.local
                };
                imports.modules.insert(local.clone(), first.clone());
            } else if item.path.len() == 1 && modules.contains(first.as_str()) {
                imports.modules.insert(item.local, first.clone());
            } else if item.path.len() == 1 {
                imports.direct.insert(KernelPath::new("", first));
            } else {
                imports.direct.insert(KernelPath::new(first, last));
            }
        }
    }
    // A second use can import a function from a local module alias.
    for (local, module) in &imports.modules {
        let trees = leftmost_matches(text, |text, pos| local_use_at(text, pos, local));
        for item in trees.into_iter().flat_map(expand_use) {
            if let [name] = &item.path[..] {
                imports.direct.insert(KernelPath::new(module, name));
            }
        }
    }
    imports
}

/// Every kernel path one production file names, whether or not the kernel
/// has such an item. `modules` are the kernel's module names.
pub(crate) fn kernel_names(text: &str, modules: &BTreeSet<&str>) -> BTreeSet<KernelPath> {
    let text = strip_comments(text, &RUST_COMMENTS);
    if !text.contains(KERNEL_CRATE) {
        return BTreeSet::new();
    }
    let imports = kernel_imports(&text, modules);
    let qualified = leftmost_matches(&text, qualified_path_at);
    let through_modules = imports.modules.iter().flat_map(|(local, module)| {
        module_qualified_names(&text, local)
            .into_iter()
            .map(|name| KernelPath::new(module, name))
    });
    qualified
        .into_iter()
        .chain(through_modules)
        .chain(imports.direct.iter().cloned())
        .collect()
}

/// Source files of the main crate that name each kernel function or trait.
pub(crate) fn production_callers(files: &[SourceFile], items: &KernelItems) -> Callers {
    let known = || items.functions.iter().chain(&items.traits);
    let modules: BTreeSet<&str> = known().map(|path| path.module.as_str()).collect();
    let mut callers = Callers::new();
    for file in files {
        let names = kernel_names(&file.text, &modules);
        for path in known().filter(|path| names.contains(path)) {
            callers
                .entry(path.clone())
                .or_default()
                .insert(file.path.clone());
        }
    }
    callers
}

#[cfg(test)]
mod tests {
    use super::*;

    fn expanded(tree: &str) -> Vec<(String, String)> {
        expand_use(tree)
            .into_iter()
            .map(|item| (item.path.join("::"), item.local))
            .collect()
    }

    fn pairs(items: &[(&str, &str)]) -> Vec<(String, String)> {
        items
            .iter()
            .map(|(path, local)| (path.to_string(), local.to_string()))
            .collect()
    }

    #[test]
    fn plain_paths_and_aliases() {
        assert_eq!(
            expanded("replica::hold"),
            pairs(&[("replica::hold", "hold")])
        );
        assert_eq!(expanded(" replica as r "), pairs(&[("replica", "r")]));
        assert_eq!(expanded(""), pairs(&[]));
        assert_eq!(expanded("::"), pairs(&[("", "")]));
    }

    #[test]
    fn nested_braces_distribute_their_prefix() {
        assert_eq!(
            expanded(
                "{folding::Source, mapping as kernel, replica::{self, hold as h, inner::{a, b}}, ceil_div}"
            ),
            pairs(&[
                ("folding::Source", "Source"),
                ("mapping", "kernel"),
                ("replica::self", "self"),
                ("replica::hold", "h"),
                ("replica::inner::a", "a"),
                ("replica::inner::b", "b"),
                ("ceil_div", "ceil_div"),
            ])
        );
    }

    #[test]
    fn multi_line_group_with_trailing_comma() {
        let tree = "replica::{\n    self as r,\n    Barrier,\n}";
        assert_eq!(
            expanded(tree),
            pairs(&[("replica::self", "r"), ("replica::Barrier", "Barrier")])
        );
    }

    #[test]
    fn unclosed_group_drops_its_last_character() {
        assert_eq!(
            expanded("a::{b, cd"),
            pairs(&[("a::b", "b"), ("a::c", "c")])
        );
    }

    fn names(text: &str) -> Vec<String> {
        let modules = BTreeSet::from(["", "replica", "planner"]);
        kernel_names(text, &modules)
            .iter()
            .map(KernelPath::to_string)
            .collect()
    }

    #[test]
    fn direct_imports_and_full_paths() {
        let text = "\
use persist_collections_proof_kernel::{ceil_div, planner::{self, SearchMode}};
pub use persist_collections_proof_kernel::replica::{
    Barrier,
    hold as keep,
};
fn f() { persist_collections_proof_kernel::replica::merge::<u8>(1); planner::seek_cost(2); }
";
        assert_eq!(
            names(text),
            [
                "ceil_div",
                // The scan reads `crate::replica::{...}` as a root item too.
                "replica",
                "planner::SearchMode",
                "planner::seek_cost",
                "replica::Barrier",
                "replica::hold",
                "replica::merge",
            ]
        );
    }

    #[test]
    fn module_alias_resolves_qualified_names() {
        let text = "\
use persist_collections_proof_kernel::replica as r;
use r::{admit, inner::deep};
fn f() { r::hold(); other::r::skipped(); bar::miss(); xr::miss(); }
";
        assert_eq!(names(text), ["replica", "replica::admit", "replica::hold"]);
    }

    #[test]
    fn crate_alias_names_root_items() {
        let text = "\
use persist_collections_proof_kernel as kernel;
fn f() { kernel::ceil_div(1, 2); kernel::replica::hold(); }
";
        assert_eq!(names(text), ["ceil_div", "replica"]);
    }

    #[test]
    fn single_segment_import_is_a_module_only_when_the_kernel_has_it() {
        let text = "\
use persist_collections_proof_kernel::{replica, FANOUT};
fn f() { replica::hold(); FANOUT::nothing(); }
";
        assert_eq!(names(text), ["FANOUT", "replica::hold"]);
    }

    #[test]
    fn comments_and_other_crates_are_ignored() {
        assert!(names("// use persist_collections_proof_kernel::ceil_div;\n").is_empty());
        assert!(names("use other_kernel::replica;\nfn f() { replica::hold(); }\n").is_empty());
        // `use` must be a whole word and the statement needs its semicolon.
        assert!(names("reuse persist_collections_proof_kernel as k; k::a();").is_empty());
    }

    #[test]
    fn callers_keep_known_items_only() {
        let items = KernelItems {
            functions: BTreeSet::from([KernelPath::new("replica", "hold")]),
            traits: BTreeSet::from([KernelPath::new("replica", "Step")]),
        };
        let file = |path: &str, text: &str| SourceFile {
            path: path.to_string(),
            text: text.to_string(),
        };
        let files = [
            file(
                "src/a.rs",
                "use persist_collections_proof_kernel::replica::{hold, Step, Unknown};",
            ),
            file(
                "src/b.rs",
                "use persist_collections_proof_kernel::replica;\nfn f() { replica::hold() }",
            ),
            file("src/c.rs", "fn hold() {}"),
        ];
        let callers = production_callers(&files, &items);
        assert_eq!(
            callers[&KernelPath::new("replica", "hold")],
            BTreeSet::from(["src/a.rs".to_string(), "src/b.rs".to_string()])
        );
        assert_eq!(
            callers[&KernelPath::new("replica", "Step")],
            BTreeSet::from(["src/a.rs".to_string()])
        );
        assert_eq!(callers.len(), 2);
    }
}
