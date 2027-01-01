//! Facts about the Rust proof kernel and its Aeneas translation.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::sources::SourceFile;
use crate::text::{
    RUST_COMMENTS, is_boundary, is_word, leading_word, leftmost_matches, line_starts, occurrences,
    run_len, skip_spaces, split_lines, strip_comments,
};

/// The kernel crate as Rust source names it.
pub(crate) const KERNEL_CRATE: &str = "persist_collections_proof_kernel";
/// Where the kernel sources live, relative to the repository root.
pub(crate) const KERNEL_DIR: &str = "proof-kernel/src";
/// The kernel file that holds the reviewed dispatch sites.
const REPLICA_FILE: &str = "proof-kernel/src/replica.rs";
/// How a doc comment of the generated Lean file names a translated item.
const TRANSLATED_MARKER: &str = "/-- [persist_collections_proof_kernel::";

/// A top-level kernel item. The crate root is the empty module.
///
/// The derived order (module, then name) is the order of every sorted list
/// on the page.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct KernelPath {
    pub module: String,
    pub name: String,
}

impl KernelPath {
    pub(crate) fn new(module: &str, name: &str) -> Self {
        Self {
            module: module.to_string(),
            name: name.to_string(),
        }
    }
}

impl fmt::Display for KernelPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.module.is_empty() {
            f.write_str(&self.name)
        } else {
            write!(f, "{}::{}", self.module, self.name)
        }
    }
}

/// Public free functions and public traits of the kernel.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct KernelItems {
    pub functions: BTreeSet<KernelPath>,
    pub traits: BTreeSet<KernelPath>,
}

/// Which top-level kernel functions each top-level kernel function names.
pub(crate) type CallGraph = BTreeMap<KernelPath, BTreeSet<KernelPath>>;

/// A method call the scan cannot see, reviewed by hand: `caller` reaches the
/// `trait_name` implementation of `receiver`.
struct DispatchSite {
    caller: &'static str,
    receiver: &'static str,
    trait_name: &'static str,
}

/// Reviewed dispatch sites in the replica module. Each adds only the specific
/// implementation used at that caller, never every implementation of the
/// trait. The page text names these three receivers.
const REPLICA_DISPATCH: [DispatchSite; 3] = [
    DispatchSite {
        caller: "estimate",
        receiver: "Projection",
        trait_name: "Step",
    },
    DispatchSite {
        caller: "select",
        receiver: "Select",
        trait_name: "Step",
    },
    DispatchSite {
        caller: "open_sealed",
        receiver: "SplitDigest",
        trait_name: "Checksum",
    },
];

/// A dispatch site that no longer matches the kernel source.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum DispatchError {
    MissingReplicaFile,
    Unreviewed {
        caller: &'static str,
        receiver: &'static str,
    },
}

impl fmt::Display for DispatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingReplicaFile => write!(f, "{REPLICA_FILE} is missing"),
            Self::Unreviewed { caller, receiver } => {
                write!(
                    f,
                    "review replica dispatch from {caller} through {receiver}"
                )
            }
        }
    }
}

/// The module a kernel file defines: its stem, or the crate root for `lib.rs`.
pub(crate) fn module_name(path: &str) -> &str {
    let file = path.rsplit('/').next().unwrap_or(path);
    match file.strip_suffix(".rs") {
        Some("lib") => "",
        Some(stem) if !stem.is_empty() => stem,
        _ => file,
    }
}

/// Net number of braces a line opens.
fn brace_delta(line: &str) -> i64 {
    let count = |brace| {
        i64::try_from(line.matches(brace).count()).expect("a line has fewer than 2^63 braces")
    };
    count('{') - count('}')
}

fn strip_optional<'a>(text: &'a str, prefix: &str) -> &'a str {
    text.strip_prefix(prefix).unwrap_or(text)
}

/// The name in a line that starts with `pub fn` or `pub const fn`.
fn public_function_name(line: &str) -> Option<&str> {
    let rest = strip_optional(line.strip_prefix("pub ")?, "const ");
    leading_word(rest.strip_prefix("fn ")?)
}

/// The name in a line that starts with `pub trait`.
fn public_trait_name(line: &str) -> Option<&str> {
    leading_word(line.strip_prefix("pub trait ")?)
}

/// Removes `pub ` or `pub(...) ` from the start of a line.
fn strip_visibility(line: &str) -> &str {
    let Some(rest) = line.strip_prefix("pub") else {
        return line;
    };
    let unrestricted = rest
        .strip_prefix('(')
        .and_then(|inner| inner.find(')').map(|close| &inner[close + 1..]))
        .unwrap_or(rest);
    unrestricted.strip_prefix(' ').unwrap_or(line)
}

/// The name in a line that starts a function of any visibility.
fn function_name(line: &str) -> Option<&str> {
    let rest = strip_optional(strip_visibility(line), "const ");
    leading_word(rest.strip_prefix("fn ")?)
}

/// Whether an unindented line continues the item above it: an empty line, an
/// indented line, or the `)` that closes a multi-line parameter list.
fn continues_item(line: &str) -> bool {
    matches!(line.chars().next(), None | Some(' ' | ')'))
}

/// Public free functions and public trait names of the kernel, by module.
/// Only items that start in the first column outside every brace count.
pub(crate) fn kernel_items(files: &[SourceFile]) -> KernelItems {
    let mut items = KernelItems::default();
    for file in files {
        let module = module_name(&file.path);
        let text = strip_comments(&file.text, &RUST_COMMENTS);
        let mut depth = 0;
        for line in split_lines(&text) {
            if depth == 0 {
                if let Some(name) = public_function_name(line) {
                    items.functions.insert(KernelPath::new(module, name));
                }
                if let Some(name) = public_trait_name(line) {
                    items.traits.insert(KernelPath::new(module, name));
                }
            }
            depth += brace_delta(line);
        }
    }
    items
}

/// The text of one top-level function, signature included.
#[derive(Debug, PartialEq, Eq)]
struct FunctionBody {
    path: KernelPath,
    text: String,
}

/// The source text of every top-level kernel function, in source order.
///
/// A function starts at an unindented `fn` line outside every brace and runs
/// until another unindented line starts a different item. A second function
/// of the same name in the same module extends the first.
fn function_bodies(files: &[SourceFile]) -> Vec<FunctionBody> {
    let mut bodies: Vec<FunctionBody> = Vec::new();
    for file in files {
        let module = module_name(&file.path);
        let text = strip_comments(&file.text, &RUST_COMMENTS);
        let mut depth = 0;
        let mut current = None;
        for line in split_lines(&text) {
            if depth == 0 {
                if let Some(name) = function_name(line) {
                    let path = KernelPath::new(module, name);
                    let known = bodies.iter().position(|body| body.path == path);
                    current = Some(known.unwrap_or_else(|| {
                        bodies.push(FunctionBody {
                            path,
                            text: String::new(),
                        });
                        bodies.len() - 1
                    }));
                } else if !continues_item(line) {
                    current = None;
                }
            }
            if let Some(index) = current {
                bodies[index].text.push_str(line);
                bodies[index].text.push('\n');
            }
            depth += brace_delta(line);
        }
    }
    bodies
}

/// Whether a line is `impl ... Trait ... for Receiver`, both names whole.
fn implements(line: &str, site: &DispatchSite) -> bool {
    const KEYWORD: &str = "impl";
    if !line.starts_with(KEYWORD) {
        return false;
    }
    let receiver = format!(" for {}", site.receiver);
    occurrences(line, site.trait_name)
        .map(|at| (at, at + site.trait_name.len()))
        .find(|&(at, end)| at >= KEYWORD.len() && is_boundary(line, at) && is_boundary(line, end))
        .is_some_and(|(_, trait_end)| {
            occurrences(line, &receiver)
                .any(|at| at >= trait_end && is_boundary(line, at + receiver.len()))
        })
}

/// The first `impl Trait for Receiver` block, through the `}` that closes it
/// in the first column.
fn impl_block<'a>(text: &'a str, site: &DispatchSite) -> Option<&'a str> {
    let line_at = |start: usize| text[start..].split('\n').next().unwrap_or("");
    let start = line_starts(text).find(|&start| implements(line_at(start), site))?;
    let close = line_starts(text).find(|&at| at > start && text[at..].starts_with('}'))?;
    Some(&text[start..=close])
}

/// Appends each reviewed implementation to the body of its caller.
fn add_dispatch_bodies(
    bodies: &mut [FunctionBody],
    files: &[SourceFile],
) -> Result<(), DispatchError> {
    let replica = files
        .iter()
        .find(|file| file.path == REPLICA_FILE)
        .map(|file| strip_comments(&file.text, &RUST_COMMENTS))
        .ok_or(DispatchError::MissingReplicaFile)?;
    for site in &REPLICA_DISPATCH {
        let unreviewed = DispatchError::Unreviewed {
            caller: site.caller,
            receiver: site.receiver,
        };
        let caller = KernelPath::new(module_name(REPLICA_FILE), site.caller);
        let body = bodies.iter_mut().find(|body| body.path == caller);
        match (body, impl_block(&replica, site)) {
            (Some(body), Some(block)) if body.text.contains(site.receiver) => {
                body.text.push_str(block);
            }
            _ => return Err(unreviewed),
        }
    }
    Ok(())
}

/// A call expression: the last path segment before `(` and the segment
/// before that, if any.
#[derive(Debug, PartialEq, Eq)]
struct CallSite<'a> {
    qualifier: Option<&'a str>,
    callee: &'a str,
}

/// After a callee name: optional white space, an optional turbofish and the
/// opening parenthesis. Returns the position after the parenthesis.
fn call_tail(body: &str, pos: usize) -> Option<usize> {
    let rest = &body[skip_spaces(body, pos)..];
    let after_generics = rest
        .strip_prefix("::<")
        .and_then(|generics| generics.find('>').map(|close| &generics[close + 1..]))
        .unwrap_or(rest);
    after_generics
        .starts_with('(')
        .then(|| body.len() - after_generics.len() + 1)
}

/// The call that starts at `pos`, which must be the start of a word.
fn call_at(body: &str, pos: usize) -> Option<(CallSite<'_>, usize)> {
    if !is_boundary(body, pos) {
        return None;
    }
    let first = leading_word(&body[pos..])?;
    let after_first = pos + first.len();
    let qualified = body[after_first..]
        .strip_prefix("::")
        .and_then(leading_word)
        .and_then(|callee| {
            let after_callee = after_first + "::".len() + callee.len();
            let site = CallSite {
                qualifier: Some(first),
                callee,
            };
            call_tail(body, after_callee).map(|end| (site, end))
        });
    qualified.or_else(|| {
        let site = CallSite {
            qualifier: None,
            callee: first,
        };
        call_tail(body, after_first).map(|end| (site, end))
    })
}

fn call_sites(body: &str) -> Vec<CallSite<'_>> {
    leftmost_matches(body, call_at)
}

/// Resolves a call from `caller` to a known function other than the caller:
/// the qualified name as written first, then the caller's module, then the
/// crate root, then the first function of that name in source order.
fn resolve_call<'a>(
    site: &CallSite<'_>,
    caller: &KernelPath,
    bodies: &'a [FunctionBody],
) -> Option<&'a KernelPath> {
    let named = |module: &str| {
        bodies
            .iter()
            .map(|body| &body.path)
            .find(|path| path.module == module && path.name == site.callee)
    };
    let by_qualifier = site.qualifier.and_then(named);
    let same_module = named(&caller.module);
    let crate_root = named("");
    let any_module = bodies
        .iter()
        .map(|body| &body.path)
        .filter(|path| path.name == site.callee);
    [by_qualifier, same_module, crate_root]
        .into_iter()
        .flatten()
        .chain(any_module)
        .find(|path| *path != caller)
}

/// The call graph between top-level kernel functions, with the reviewed
/// dispatch sites added.
pub(crate) fn kernel_calls(files: &[SourceFile]) -> Result<CallGraph, DispatchError> {
    let mut bodies = function_bodies(files);
    add_dispatch_bodies(&mut bodies, files)?;
    let graph = bodies
        .iter()
        .map(|body| {
            let block = body.text.split_once('{').map_or("", |(_, block)| block);
            let callees = call_sites(block)
                .iter()
                .filter_map(|site| resolve_call(site, &body.path, &bodies))
                .cloned()
                .collect();
            (body.path.clone(), callees)
        })
        .collect();
    Ok(graph)
}

/// Everything reachable from `roots` along `calls`, roots included.
pub(crate) fn reached(
    roots: impl IntoIterator<Item = KernelPath>,
    calls: &CallGraph,
) -> BTreeSet<KernelPath> {
    let mut todo: Vec<KernelPath> = roots.into_iter().collect();
    let mut seen: BTreeSet<KernelPath> = todo.iter().cloned().collect();
    while let Some(caller) = todo.pop() {
        for callee in calls.get(&caller).into_iter().flatten() {
            if seen.insert(callee.clone()) {
                todo.push(callee.clone());
            }
        }
    }
    seen
}

/// The path in a generated doc comment `/-- [crate::path]` at `pos`.
fn translated_path_at(text: &str, pos: usize) -> Option<(&str, usize)> {
    let rest = text[pos..].strip_prefix(TRANSLATED_MARKER)?;
    let len = run_len(rest, |c| is_word(c) || c == ':');
    (len > 0 && rest[len..].starts_with(']'))
        .then(|| (&rest[..len], text.len() - rest.len() + len + 1))
}

/// Kernel paths that Aeneas translated, read from the generated doc comments.
/// Paths deeper than `module::name` are methods and are left out.
pub(crate) fn extracted_functions(generated: &str) -> BTreeSet<KernelPath> {
    leftmost_matches(generated, translated_path_at)
        .into_iter()
        .filter_map(|path| {
            let parts: Vec<&str> = path.split("::").collect();
            match parts[..] {
                [name] => Some(KernelPath::new("", name)),
                [module, name] => Some(KernelPath::new(module, name)),
                _ => None,
            }
        })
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

    fn path(module: &str, name: &str) -> KernelPath {
        KernelPath::new(module, name)
    }

    #[test]
    fn module_names_come_from_file_stems() {
        assert_eq!(module_name("proof-kernel/src/lib.rs"), "");
        assert_eq!(module_name("proof-kernel/src/history_gc.rs"), "history_gc");
    }

    #[test]
    fn only_top_level_public_items_count() {
        let text = "\
pub fn one() {}
pub const fn two() -> u8 { 0 }
pub(crate) fn hidden() {}
fn private() {}
// pub fn commented() {}
pub trait Step {
    fn run(&self);
}
impl Thing {
pub fn method(&self) {}
}
    pub fn indented() {}
pub fn generic<T>(
    value: T,
) -> T {
    value
}
";
        let items = kernel_items(&[file("proof-kernel/src/replica.rs", text)]);
        let names: Vec<String> = items.functions.iter().map(KernelPath::to_string).collect();
        assert_eq!(names, ["replica::generic", "replica::one", "replica::two"]);
        assert_eq!(items.traits, BTreeSet::from([path("replica", "Step")]));
    }

    #[test]
    fn visibility_prefixes_are_recognized() {
        assert_eq!(function_name("fn a() {"), Some("a"));
        assert_eq!(function_name("pub fn a() {"), Some("a"));
        assert_eq!(function_name("pub(crate) const fn a() {"), Some("a"));
        assert_eq!(function_name("pub(in crate::x) fn a() {"), Some("a"));
        assert_eq!(function_name("pub(crate)fn a() {"), None);
        assert_eq!(function_name("pub struct A;"), None);
        assert_eq!(function_name("    fn a() {"), None);
        assert_eq!(function_name("async fn a() {"), None);
    }

    #[test]
    fn multi_line_signature_stays_with_its_function() {
        let text = "\
pub fn wide(
    left: u64,
    right: u64,
) -> u64 {
    helper(left) + right
}

fn helper(value: u64) -> u64 {
    value
}
";
        let bodies = function_bodies(&[file("proof-kernel/src/lib.rs", text)]);
        assert_eq!(bodies.len(), 2);
        assert_eq!(bodies[0].path, path("", "wide"));
        assert!(bodies[0].text.starts_with("pub fn wide(\n    left: u64,\n"));
        assert!(
            bodies[0]
                .text
                .contains(") -> u64 {\n    helper(left) + right\n}\n")
        );
        assert!(bodies[1].text.starts_with("fn helper("));
    }

    #[test]
    fn an_unindented_where_clause_ends_the_function() {
        // A quirk kept from the first generator: `where` in the first column
        // starts "a different item", so the body below it is not scanned.
        let text = "\
pub fn bounded<T>(value: T) -> T
where
    T: Copy,
{
    helper(value)
}
fn helper<T>(value: T) -> T { value }
";
        let bodies = function_bodies(&[file("proof-kernel/src/lib.rs", text)]);
        assert_eq!(bodies[0].text, "pub fn bounded<T>(value: T) -> T\n");
    }

    #[test]
    fn items_between_functions_are_not_part_of_a_body() {
        let text = "\
fn first() {
    1
}

#[derive(Debug)]
struct Between {
    field: u8,
}
fn second() {}
";
        let bodies = function_bodies(&[file("proof-kernel/src/lib.rs", text)]);
        assert_eq!(bodies[0].text, "fn first() {\n    1\n}\n\n");
        assert_eq!(bodies[1].text, "fn second() {}\n");
    }

    #[test]
    fn call_sites_read_qualifier_and_turbofish() {
        let sites = call_sites("a(b::c(1), d::<u8>(2), e::f::g (3), h::i::<Vec<u8>>(4), j)");
        let pairs: Vec<(Option<&str>, &str)> = sites
            .iter()
            .map(|site| (site.qualifier, site.callee))
            .collect();
        assert_eq!(
            pairs,
            [(None, "a"), (Some("b"), "c"), (None, "d"), (Some("f"), "g"),]
        );
    }

    #[test]
    fn call_scan_needs_whole_words() {
        assert!(
            call_sites("x.len ()")
                .iter()
                .any(|site| site.callee == "len")
        );
        assert!(call_sites("no call here;").is_empty());
        let sites = call_sites("éa(1)");
        assert_eq!(sites.len(), 1);
        assert_eq!(sites[0].callee, "éa");
    }

    const REPLICA: &str = "\
pub fn estimate() -> u64 {
    run(Projection)
}
pub fn select() -> u64 {
    run(Select)
}
pub fn open_sealed() -> u64 {
    SplitDigest.sum()
}
fn run<S: Step>(step: S) -> u64 { step.step() }
impl Step for Projection {
    fn step(&self) -> u64 {
        projected()
    }
}
impl Step for Select {
    fn step(&self) -> u64 { selected() }
}
impl<T> Checksum for SplitDigest {
    fn sum(&self) -> u64 { digest() }
}
fn projected() -> u64 { crate::shared() }
fn selected() -> u64 { 2 }
fn digest() -> u64 { 3 }
pub fn idle() -> u64 { 4 }
";

    const LIB: &str = "\
pub fn shared() -> u64 {
    5
}
pub fn entry() -> u64 {
    replica::estimate() + shared()
}
";

    fn kernel() -> Vec<SourceFile> {
        vec![
            file("proof-kernel/src/lib.rs", LIB),
            file(REPLICA_FILE, REPLICA),
        ]
    }

    #[test]
    fn call_graph_follows_reviewed_dispatch() {
        let calls = kernel_calls(&kernel()).unwrap();
        assert_eq!(
            calls[&path("replica", "estimate")],
            BTreeSet::from([path("replica", "run"), path("replica", "projected")])
        );
        assert_eq!(
            calls[&path("replica", "open_sealed")],
            BTreeSet::from([path("replica", "digest")])
        );
        assert_eq!(
            calls[&path("replica", "projected")],
            BTreeSet::from([path("", "shared")])
        );
        assert_eq!(
            calls[&path("", "entry")],
            BTreeSet::from([path("replica", "estimate"), path("", "shared")])
        );
        let live = reached([path("", "entry")], &calls);
        assert!(live.contains(&path("replica", "projected")));
        assert!(!live.contains(&path("replica", "selected")));
        assert!(!live.contains(&path("replica", "idle")));
    }

    #[test]
    fn a_changed_dispatch_site_is_reported() {
        let mut files = kernel();
        files[1].text = REPLICA.replace("run(Select)", "run(Other)");
        assert_eq!(
            kernel_calls(&files),
            Err(DispatchError::Unreviewed {
                caller: "select",
                receiver: "Select"
            })
        );
        assert_eq!(
            kernel_calls(&files[..1]),
            Err(DispatchError::MissingReplicaFile)
        );
    }

    #[test]
    fn impl_header_needs_whole_names() {
        let site = &REPLICA_DISPATCH[1];
        assert!(implements("impl Step for Select {", site));
        assert!(implements("impl<T: Copy> Step for Select<T> {", site));
        assert!(!implements("impl Step for Selection {", site));
        assert!(!implements("impl Stepper for Select {", site));
        assert!(!implements("pub impl Step for Select {", site));
    }

    #[test]
    fn extracted_paths_keep_root_and_module_functions_only() {
        let generated = "\
/-- [persist_collections_proof_kernel::ceil_div]:
/-- [persist_collections_proof_kernel::replica::hold]:
/-- [persist_collections_proof_kernel::replica::{impl Step}::step]:
/-- [persist_collections_proof_kernel::a::b::c]:
/- [persist_collections_proof_kernel::skipped]:
";
        assert_eq!(
            extracted_functions(generated),
            BTreeSet::from([path("", "ceil_div"), path("replica", "hold")])
        );
    }
}
