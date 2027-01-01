//! Stage 2: facts extracted from the sources, with no interpretation yet.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::documents::{
    DocumentLinks, ModelError, ModelFile, documented_links, documented_sources, model_files,
};
use crate::kernel::{
    CallGraph, DispatchError, KernelItems, KernelPath, extracted_functions, kernel_calls,
    kernel_items,
};
use crate::lean::{ProofFile, proofs_about};
use crate::models::Model;
use crate::production::{Callers, production_callers};
use crate::sources::Sources;
use crate::text::split_lines;

/// Everything the page reports, as relations between names.
#[derive(Debug)]
pub(crate) struct Facts {
    /// Public functions and traits of the kernel.
    pub items: KernelItems,
    /// Kernel paths Aeneas translated. Some are not public functions.
    pub extracted: BTreeSet<KernelPath>,
    /// Production files that name each kernel item.
    pub callers: Callers,
    /// Calls between top-level kernel functions.
    pub calls: CallGraph,
    /// Handwritten files in `verification/lean`, by stem.
    pub proofs: BTreeMap<String, ProofFile>,
    /// Handwritten models in `lean/`, by stem.
    pub models: BTreeMap<String, ModelFile>,
    /// Rust files documents link next to each Lean file.
    pub links: DocumentLinks,
    /// Production files some proof document, Lean file or table entry names.
    pub documented: BTreeSet<String>,
    /// Line count of every production file, in listing order.
    pub production_lines: Vec<(String, usize)>,
}

/// A source state the generator refuses to describe without a review.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum FactError {
    Model(ModelError),
    Dispatch(DispatchError),
}

impl fmt::Display for FactError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Model(error) => error.fmt(f),
            Self::Dispatch(error) => error.fmt(f),
        }
    }
}

impl From<ModelError> for FactError {
    fn from(error: ModelError) -> Self {
        Self::Model(error)
    }
}

impl From<DispatchError> for FactError {
    fn from(error: DispatchError) -> Self {
        Self::Dispatch(error)
    }
}

/// Extracts every fact from the sources. `table` is the hand-maintained
/// model table.
pub(crate) fn extract(sources: &Sources, table: &[Model]) -> Result<Facts, FactError> {
    let exists = |path: &str| sources.existing.contains(path);
    let items = kernel_items(&sources.kernel);
    let extracted = extracted_functions(&sources.generated_funs);
    let callers = production_callers(&sources.production, &items);
    let translated = &extracted & &items.functions;
    let proofs = proofs_about(&sources.proofs, &translated);
    let models = model_files(&sources.models, &sources.lean_readme.text, table, exists)?;
    let calls = kernel_calls(&sources.kernel)?;
    let links = documented_links(&sources.link_documents(), exists);
    let proof_texts: Vec<&str> = [&sources.lean_readme, &sources.verification_readme]
        .into_iter()
        .chain(&sources.models)
        .chain(&sources.proofs)
        .map(|file| file.text.as_str())
        .collect();
    let documented = documented_sources(&proof_texts, table, &links, exists);
    let production_lines = sources
        .production
        .iter()
        .map(|file| (file.path.clone(), split_lines(&file.text).len()))
        .collect();
    Ok(Facts {
        items,
        extracted,
        callers,
        calls,
        proofs,
        models,
        links,
        documented,
        production_lines,
    })
}
