use crate::database::{
    ConstrainedDatabaseSystem, DatabaseAddress, DatabaseSystem, DatabaseVersion,
};
use crate::{
    ApplyBatch, Associate, Collection, DatabaseChange, DatabaseOperation, MapChange, One,
    PersistentBPlusTree, SnapshotFormat, apply, restrict,
};
use persist_collections_proof_kernel::{publish_staged, valid_child};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use std::{
    fs::{self, File, OpenOptions},
    io::{self, Read, Seek, SeekFrom, Write},
    marker::PhantomData,
    path::{Path, PathBuf},
};

/// Split ordered row positions into nearly equal strata, drawing one
/// contiguous block from each. Pass independent random words to vary
/// the starting positions, or zero for systematic sampling. Modulo
/// reduction can introduce bias. No rows or random state are allocated.
pub fn stratified_blocks(
    total: u64,
    strata: std::num::NonZeroU64,
    block: std::num::NonZeroU64,
    mut draw: impl FnMut() -> u64,
) -> io::Result<impl Iterator<Item = std::ops::Range<u64>>> {
    let width = total / strata;
    let extra = total % strata;
    let block = block.get();
    if block > width {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "sample exceeds population",
        ));
    }
    Ok((0..strata.get()).map(move |i| {
        let base = i * width + i.min(extra);
        let len = width + u64::from(i < extra);
        let start = base + draw() % (len - block + 1);
        start..start + block
    }))
}

/// Physical placement for new leaves. Estimates refer to the same workload
/// and measured boundary unit, including any non-leaf working set. Pass
/// the remaining cache allowance after reserving memory for other users.
/// No OS probes, allocation limits or automatic rewrites of existing pages.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeafPlacement {
    Dense,
    Boundary(std::num::NonZeroU32),
    /// Prefer avoiding split reads if the boundary layout fits. Otherwise
    /// use the smaller estimate, preferring dense on an over-budget tie.
    Adaptive {
        unit: std::num::NonZeroU32,
        budget: u64,
        dense_bytes: u64,
        boundary_bytes: u64,
    },
}

impl LeafPlacement {
    /// Resolve once before loading. None means dense placement.
    pub fn boundary(self) -> Option<std::num::NonZeroU32> {
        match self {
            Self::Dense => None,
            Self::Boundary(unit) => Some(unit),
            Self::Adaptive {
                unit,
                budget,
                dense_bytes,
                boundary_bytes,
            } => (boundary_bytes <= budget || boundary_bytes < dense_bytes).then_some(unit),
        }
    }
}

impl LeafPlacement {
    /// Estimate an empty sorted load using the same encoder and grouping as
    /// [DurableBPlusTree::with_predicted_leaf_budget]. No database is opened.
    /// Supply a representative ordered sample and the total row count.
    /// Replay leaf gaps from offset zero and scale both byte counts upward
    /// by the row ratio. Add an explicit allowance for branches, metadata and
    /// uncertainty. Estimates can miss skew, partial leaves and layout changes.
    pub fn estimate_predicted<K: Clone + Serialize, V: Serialize, F: SnapshotFormat>(
        sample: impl IntoIterator<Item = (K, V)>,
        total: u64,
        leaf_budget: std::num::NonZeroUsize,
        unit: std::num::NonZeroU32,
        budget: u64,
        allowance: u64,
    ) -> io::Result<Self> {
        Self::estimate_with_payload::<K, V, F>(
            sample,
            total,
            leaf_budget,
            unit,
            budget,
            allowance,
            None,
        )
    }

    /// Like [Self::estimate_predicted], optionally counting a known additive
    /// payload exactly and extrapolating only the remaining encoded bytes.
    /// The pair is (population bytes, sampled bytes), without the allowance.
    /// Both must measure the same component, present verbatim in the codec.
    /// Do not supply raw lengths for compressed or deduplicated values.
    pub fn estimate_with_payload<K: Clone + Serialize, V: Serialize, F: SnapshotFormat>(
        sample: impl IntoIterator<Item = (K, V)>,
        total: u64,
        leaf_budget: std::num::NonZeroUsize,
        unit: std::num::NonZeroU32,
        budget: u64,
        allowance: u64,
        known_payload: Option<(u64, u64)>,
    ) -> io::Result<Self> {
        let mut sample = sample.into_iter();
        let (mut dense, mut padded, mut count) = (0u64, 0u64, 0u64);
        let mut hint = FANOUT;
        loop {
            let rows: Vec<_> = sample.by_ref().take(hint).collect();
            if rows.is_empty() {
                break;
            }
            count = count
                .checked_add(rows.len() as u64)
                .filter(|n| *n <= total)
                .ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidInput, "sample exceeds population")
                })?;
            hint = predict_leaf::<K, V, F>(rows, leaf_budget.get(), hint, |_, payload| {
                if payload.is_empty() || payload.len() > MAX_RECORD_BYTES {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        "invalid sample leaf length",
                    ));
                }
                let size = payload.len() + size_of::<u32>();
                let gap = leaf_gap(padded, size, unit);
                padded = padded
                    .checked_add((gap + size) as u64)
                    .ok_or_else(|| invalid("sample byte overflow"))?;
                dense += size as u64; // bounded by the checked padded total
                Ok(())
            })?;
        }
        if count == 0 && total != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "missing sample",
            ));
        }
        let (population, sampled) = known_payload.unwrap_or_default();
        if sampled > dense || sampled > population || (count == total && sampled != population) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "inconsistent payload totals",
            ));
        }
        let scale = |bytes: u64| {
            let bytes = bytes - sampled;
            let scaled = (u128::from(bytes) * u128::from(total)).div_ceil(u128::from(count.max(1)));
            u64::try_from(scaled)
                .ok()
                .and_then(|n| n.checked_add(population))
                .and_then(|n| n.checked_add(allowance))
                .ok_or_else(|| invalid("estimated layout exceeds u64"))
        };
        Ok(Self::Adaptive {
            unit,
            budget,
            dense_bytes: scale(dense)?,
            boundary_bytes: scale(padded)?,
        })
    }
}

const ANCHOR_MAGIC: &[u8; 8] = b"PCRANCH1";
const ANCHOR_VERSION: u32 = 2;
const ANCHOR_SLOT_BYTES: usize = 64;
const ANCHOR_BYTES: usize = ANCHOR_SLOT_BYTES * 2;
const FANOUT: usize = 16;
const MAX_RECORD_BYTES: usize = 16 * 1024 * 1024;

const ANCHOR: &str = "anchor";
const LOCK: &str = "anchor.lock";
const PAGES_PREFIX: &str = "pages";

#[derive(Clone, Debug, Deserialize, Serialize)]
struct Link<K> {
    first: K,
    address: u64,
}

#[derive(Deserialize, Serialize)]
enum Page<K, V> {
    Leaf(Vec<(K, V)>),
    Branch(Vec<Link<K>>),
}

impl<K: Eq, V> Page<K, V> {
    // Cached pages retain their structural validation, but a different
    // incoming link can claim a different first key for the same address.
    fn matches_fence(&self, link: &Link<K>) -> bool {
        match self {
            Self::Leaf(rows) => rows.first().is_some_and(|row| row.0 == link.first),
            Self::Branch(children) => children
                .first()
                .is_some_and(|child| child.first == link.first),
        }
    }
}

#[derive(Deserialize, Serialize)]
struct Manifest<K> {
    root: Option<Link<K>>,
    len: u64,
}

#[derive(Clone, Copy)]
struct Anchor {
    arena: u32,
    schema: u64,
    generation: u64,
    end: u64,
    manifest: u64,
    manifest_len: u32,
}

#[derive(Clone)]
struct State<K> {
    manifest: u64,
    arena: u32,
    generation: u64,
    end: u64,
    root: Option<Link<K>>,
    len: u64,
}

/// Result of copying the live tree into a dense page arena.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CompactionStats {
    pub generation: u64,
    pub entries: u64,
    pub bytes_before: u64,
    pub bytes_after: u64,
    pub reclaimed_bytes: u64,
}

/// Local sync policy for normal commits overwriting an existing root slot.
/// Page files, first publication and compaction always use full sync.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum AnchorSync {
    /// Sync file data and metadata.
    #[default]
    Full,
    /// Linux only. Require persistence of slot bytes and retrieval metadata,
    /// without requiring unrelated metadata such as timestamps.
    #[cfg(target_os = "linux")]
    Data,
}

/// An append-only, copy-on-write B+ tree published through two fixed root slots.
///
/// `schema` identifies the key/value encoding chosen by the caller. Opening a
/// directory with another schema is rejected before any page is decoded.
pub struct DurableBPlusTree<K, V, F> {
    directory: PathBuf,
    schema: u64,
    state: State<K>,
    anchor_sync: AnchorSync,
    leaf_budget: Option<usize>,
    predict_leaf_size: bool,
    leaf_boundary: Option<LeafPadding>,
    format: PhantomData<fn() -> (V, F)>,
}

impl<K, V, F> DurableBPlusTree<K, V, F>
where
    K: Clone + Ord + DeserializeOwned + Serialize,
    V: DeserializeOwned + Serialize,
    F: SnapshotFormat,
{
    /// Open an existing store or an empty directory.
    pub fn open(directory: impl AsRef<Path>, schema: u64) -> io::Result<Self> {
        Self::open_guarded(directory.as_ref(), schema).map(|(tree, _)| tree)
    }

    fn open_guarded(directory: &Path, schema: u64) -> io::Result<(Self, File)> {
        fs::create_dir_all(directory)?;
        let guard = shared_anchor(directory)?;
        Ok((Self::open_locked(directory, schema, &guard)?, guard))
    }

    fn open_locked(directory: &Path, schema: u64, _lock: &File) -> io::Result<Self> {
        let state = read_state::<K, V, F>(directory, schema)?;
        Ok(Self {
            directory: directory.to_path_buf(),
            schema,
            state,
            anchor_sync: AnchorSync::Full,
            leaf_budget: None,
            predict_leaf_size: false,
            leaf_boundary: None,
            format: PhantomData,
        })
    }

    /// Choose the local barrier for this handle only. Reopening restores Full.
    pub fn with_anchor_sync(mut self, policy: AnchorSync) -> Self {
        self.anchor_sync = policy;
        self
    }

    /// Set the encoded leaf target for this handle only. Loading and
    /// compaction repack all leaves; ordinary writes repack touched leaves.
    /// An oversized singleton is allowed within the record limit. Readers
    /// need no configuration. Reopening restores count-only packing.
    pub fn with_leaf_budget(mut self, bytes: std::num::NonZeroUsize) -> Self {
        self.predict_leaf_size = false;
        self.leaf_budget = Some(bytes.get());
        self
    }

    /// Use prior encoded widths to reduce probe work. Can increase point-read
    /// amplification. Use with_leaf_budget to return to bisection.
    pub fn with_predicted_leaf_budget(mut self, bytes: std::num::NonZeroUsize) -> Self {
        self.leaf_budget = Some(bytes.get());
        self.predict_leaf_size = true;
        self
    }

    /// Apply a physical placement policy to future writes. As with
    /// [Self::with_leaf_boundary], the last explicit builder call wins.
    pub fn with_leaf_placement(self, placement: LeafPlacement) -> Self {
        self.with_leaf_boundary(placement.boundary())
    }

    /// Avoid crossing a physical byte boundary for newly written leaves
    /// that fit in one unit, including the length prefix. Pass the measured
    /// OS page size for sparse file-cache lookups. May increase file size.
    /// Orthogonal to the leaf byte budget. None restores packed placement.
    /// Reopening resets the policy; absolute links need no alignment metadata.
    pub fn with_leaf_boundary(mut self, unit: Option<std::num::NonZeroU32>) -> Self {
        self.leaf_boundary = unit.map(LeafPadding::Full);
        self
    }

    /// Allow up to one padding byte per `divisor` encoded leaf bytes
    /// (rounded down per leaf), and at most `max_bytes` per page writer.
    /// Credit carries forward within that write, never across publications.
    /// A gap is paid in full or skipped. The cap excludes actual records,
    /// including metadata, and is not a file size or disk allocation limit.
    /// Use the measured physical boundary for `unit`. Reopening resets it.
    pub fn with_leaf_padding_budget(
        mut self,
        unit: std::num::NonZeroU32,
        divisor: std::num::NonZeroU32,
        max_bytes: u64,
    ) -> Self {
        self.leaf_boundary = Some(LeafPadding::Budgeted {
            unit,
            divisor,
            remaining: max_bytes,
            credit: 0,
        });
        self
    }

    /// Generation currently observed by this handle.
    pub const fn generation(&self) -> u64 {
        self.state.generation
    }

    pub const fn len(&self) -> u64 {
        self.state.len
    }

    pub const fn is_empty(&self) -> bool {
        self.state.len == 0
    }

    /// Re-read the newest valid anchor slot and its manifest.
    pub fn refresh(&mut self) -> io::Result<()> {
        let _guard = shared_anchor(&self.directory)?;
        self.state = read_state::<K, V, F>(&self.directory, self.schema)?;
        Ok(())
    }

    /// Read one value under a shared anchor lock. A stale handle returns WouldBlock.
    pub fn get(&self, key: &K) -> io::Result<Option<V>> {
        let guard = guard_snapshot(
            &self.directory,
            self.schema,
            self.state.generation,
            self.state.arena,
            self.state.end,
        )?;
        self.get_locked(key, &guard)
    }

    fn get_locked(&self, key: &K, _lock: &File) -> io::Result<Option<V>> {
        if self.state.root.is_none() {
            return Ok(None);
        }
        let mut pages = PageReader::<F>::open(&self.directory, self.state.arena, self.state.end)?;
        tree_get(&mut pages, self.state.root.clone(), key)
    }

    /// Read an inclusive interval under a shared lock. A stale handle returns WouldBlock.
    pub fn range(&self, first: &K, last: &K) -> io::Result<Vec<(K, V)>> {
        self.range_limit(first, last, usize::MAX)
    }

    /// Return at most the first `limit` entries of an inclusive range in key order.
    /// The version check also applies to zero limits and reversed bounds.
    /// Pages after the requested prefix are not read or validated.
    pub fn range_limit(&self, first: &K, last: &K, limit: usize) -> io::Result<Vec<(K, V)>> {
        let guard = guard_snapshot(
            &self.directory,
            self.schema,
            self.state.generation,
            self.state.arena,
            self.state.end,
        )?;
        self.range_locked(first, last, limit, &guard)
    }

    fn range_locked(
        &self,
        first: &K,
        last: &K,
        limit: usize,
        _lock: &File,
    ) -> io::Result<Vec<(K, V)>> {
        if limit == 0 || first > last || self.state.root.is_none() {
            return Ok(Vec::new());
        }
        let mut pages = PageReader::<F>::open(&self.directory, self.state.arena, self.state.end)?;
        let mut rows = Vec::new();
        tree_visit(
            &mut pages,
            self.state.root.clone().expect("checked above"),
            first,
            last,
            limit,
            &mut rows,
        )?;
        Ok(rows)
    }

    fn all_entries(&self) -> io::Result<Vec<(K, V)>> {
        let Some(root) = self.state.root.clone() else {
            return Ok(Vec::new());
        };
        let mut pages = PageReader::<F>::open(&self.directory, self.state.arena, self.state.end)?;
        let mut rows = Vec::with_capacity(
            usize::try_from(self.state.len)
                .map_err(|_| invalid("collection is too large for this process"))?,
        );
        tree_collect(&mut pages, root, &mut rows)?;
        Ok(rows)
    }

    /// Apply a group of map changes and publish them with one anchor update.
    ///
    /// Publication succeeds only when the durable generation still equals
    /// `expected_generation`. New pages are synced before the inactive anchor
    /// slot is replaced and synced. Empty changes validate the generation without writing.
    pub fn publish(
        &mut self,
        expected_generation: u64,
        changes: impl IntoIterator<Item = MapChange<K, V>>,
    ) -> io::Result<u64> {
        let changes = changes.into_iter().collect::<Vec<_>>();
        if changes.is_empty() {
            return self.validate_noop(expected_generation);
        }

        if let Some(budget) = self.leaf_budget {
            return self.publish_with(expected_generation, |pages, mut state, journal| {
                // Keep the input order, including remove/reinsert pairs.
                for change in changes {
                    let edit = match change {
                        MapChange::Associate { key, value } => (key, Some(value)),
                        MapChange::Remove { key } => (key, None),
                    };
                    (state.root, state.len) = session::apply_changes(
                        pages,
                        state.clone(),
                        journal,
                        std::collections::BTreeMap::from([edit]),
                        (Some(budget), BatchSplit::Packed),
                    )?;
                }
                Ok((state.root, state.len))
            });
        }
        self.publish_with(expected_generation, |pages, durable, journal| {
            let mut root = durable.root;
            let mut len = durable.len;
            for change in changes {
                match change {
                    MapChange::Associate { key, value } => {
                        journal.lookup(pages, &root, &key, Some(&value))?;
                        let insertion = tree_insert(pages, root, key, value)?;
                        root = Some(insertion.root);
                        len = len
                            .checked_add(u64::from(insertion.added))
                            .ok_or_else(|| invalid("collection length overflow"))?;
                    }
                    MapChange::Remove { key } => {
                        journal.lookup::<V, F>(pages, &root, &key, None)?;
                        let deletion = tree_delete::<K, V, F>(pages, root, &key)?;
                        root = deletion.root;
                        len = len
                            .checked_sub(u64::from(deletion.removed))
                            .ok_or_else(|| invalid("collection length underflow"))?;
                    }
                }
            }

            Ok((root, len))
        })
    }

    /// Stream strictly increasing, unique keys into an empty tree in one publication.
    /// The iterator runs under the writer lock and must not reenter this store.
    /// Invalid input leaves the published generation unchanged. Unpublished pages
    /// are discarded by the next writer. Empty input only checks the generation.
    pub fn load_sorted(
        &mut self,
        expected_generation: u64,
        entries: impl IntoIterator<Item = (K, V)>,
    ) -> io::Result<u64> {
        self.load_sorted_layout(expected_generation, entries, self.leaf_budget)
    }

    /// Bulk-load with a target size for each encoded leaf, including its
    /// four-byte length. Check actual encoded sizes using the handle’s packing policy.
    /// A single row may exceed the target but not the record limit.
    /// Overrides the handle target for this load only. Use a deterministic codec suitable for repeated
    /// encoding. The iterator runs under the same lock as load_sorted.
    pub fn load_sorted_with_leaf_budget(
        &mut self,
        expected_generation: u64,
        entries: impl IntoIterator<Item = (K, V)>,
        bytes: std::num::NonZeroUsize,
    ) -> io::Result<u64> {
        self.load_sorted_layout(expected_generation, entries, Some(bytes.get()))
    }

    fn load_sorted_layout(
        &mut self,
        expected_generation: u64,
        entries: impl IntoIterator<Item = (K, V)>,
        budget: Option<usize>,
    ) -> io::Result<u64> {
        let mut entries = entries.into_iter().peekable();
        if entries.peek().is_none() {
            return self.validate_noop(expected_generation);
        }
        self.publish_with(expected_generation, |pages, durable, journal| {
            if durable.len != 0 {
                return Err(io::Error::new(
                    io::ErrorKind::AlreadyExists,
                    "bulk load requires an empty tree",
                ));
            }
            let mut last = None;
            let mut len = 0u64;
            let checked = entries.map(|(key, value)| {
                if last.as_ref().is_some_and(|prev| prev >= &key) {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        "bulk keys must strictly increase",
                    ));
                }
                journal.record::<V, F>(&key, None, Some(&value))?;
                last = Some(key.clone());
                len = len
                    .checked_add(1)
                    .ok_or_else(|| invalid("collection length overflow"))?;
                Ok((key, value))
            });
            let root = pages.buffered(|pages| build_sorted(pages, checked, budget))?;
            Ok((root, len))
        })
    }

    // Linearize empty writes under a shared lock. No new slot, page, or
    // history subscription is needed, but the expected version still matters.
    fn validate_noop(&mut self, expected: u64) -> io::Result<u64> {
        let _guard = shared_anchor(&self.directory)?;
        let durable = read_state::<K, V, F>(&self.directory, self.schema)?;
        let observed =
            persist_collections_proof_kernel::observe_generation(durable.generation, expected);
        self.state = durable;
        observed.ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::WouldBlock,
                "root generation changed before publication",
            )
        })
    }

    fn publish_with(
        &mut self,
        expected_generation: u64,
        build: impl FnOnce(
            &mut PageWriter<F>,
            State<K>,
            &mut history::Journal<K>,
        ) -> io::Result<(Option<Link<K>>, u64)>,
    ) -> io::Result<u64> {
        let lock = open_lock(&self.directory)?;
        lock.lock()?;
        let durable = read_state::<K, V, F>(&self.directory, self.schema)?;
        self.publish_locked(lock, durable, expected_generation, build)
    }

    // Consume the same exclusive lock held during validation, through anchor sync.
    fn publish_locked(
        &mut self,
        _lock: File,
        durable: State<K>,
        expected_generation: u64,
        build: impl FnOnce(
            &mut PageWriter<F>,
            State<K>,
            &mut history::Journal<K>,
        ) -> io::Result<(Option<Link<K>>, u64)>,
    ) -> io::Result<u64> {
        use persist_collections_proof_kernel::{GenerationError, committed_generation};
        let generation = match committed_generation(durable.generation, expected_generation) {
            Ok(next) => next,
            Err(GenerationError::RootOverflow) => return Err(invalid("root generation overflow")),
            Err(GenerationError::StaleCandidate | GenerationError::CandidateNewerThanRoot) => {
                self.state = durable;
                return Err(io::Error::new(
                    io::ErrorKind::WouldBlock,
                    "root generation changed before publication",
                ));
            }
        };
        ensure_anchor(&self.directory, durable.generation)?;

        let pages_path = page_path(&self.directory, durable.arena);
        let pages_existed = pages_path.try_exists()?;
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(pages_path)?;
        if file.metadata()?.len() > durable.end {
            let _exclusive = reclaim_lock(&self.directory, durable.arena)?;
            file.set_len(durable.end)?;
        }
        let mut pages = PageWriter::<F> {
            pending: None,
            leaf_hint: self.predict_leaf_size.then_some(FANOUT),
            leaf_boundary: self.leaf_boundary,
            file,
            committed_end: durable.end,
            tail: durable.end,
            format: PhantomData,
        };
        let arena = durable.arena;
        let mut journal = history::Journal::start(&self.directory, &durable)?;
        let (root, len) = build(&mut pages, durable, &mut journal)?;
        journal.finish(&mut pages)?;
        let manifest = Manifest {
            root: root.clone(),
            len,
        };
        let (manifest_address, manifest_len) = pages.write_record(&manifest)?;
        pages.file.sync_all()?;
        // A previous failed first import can leave a file whose directory entry
        // has never been synced. Publish it durably on the retry as well.
        if !pages_existed || pages.committed_end == 0 {
            sync_directory(&self.directory)?;
        }

        let anchor = Anchor {
            arena,
            schema: self.schema,
            generation,
            end: pages.tail,
            manifest: manifest_address,
            manifest_len,
        };
        publish_anchor_with(&self.directory, anchor, self.anchor_sync)?;
        self.state = State {
            manifest: manifest_address,
            arena,
            generation,
            end: pages.tail,
            root,
            len,
        };
        Ok(generation)
    }

    /// Copy only reachable entries into the inactive page arena and atomically
    /// make both anchor slots refer to the compacted tree.
    ///
    /// Two successive anchor generations are published after the new arena is
    /// synced. The old arena is removed only after either anchor slot can
    /// recover the compacted version.
    pub fn compact(&mut self, expected_generation: u64) -> io::Result<CompactionStats> {
        let lock = open_lock(&self.directory)?;
        lock.lock()?;
        let durable = read_state::<K, V, F>(&self.directory, self.schema)?;
        if durable.generation != expected_generation {
            self.state = durable;
            return Err(io::Error::new(
                io::ErrorKind::WouldBlock,
                "root generation changed before compaction",
            ));
        }
        if durable.generation > u64::MAX - 2 {
            return Err(invalid("root generation cannot advance through compaction"));
        }
        ensure_anchor(&self.directory, durable.generation)?;

        let _target = reclaim_lock(&self.directory, 1 - durable.arena)?;
        let old = match reclaim_lock(&self.directory, durable.arena) {
            Ok(lock) => Some(lock),
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => None,
            Err(e) => return Err(e),
        };
        let retained = if old.is_none() {
            arena_bytes(&self.directory, durable.arena)?
        } else {
            0
        };
        let bytes_before = arena_bytes(&self.directory, 0)?
            .checked_add(arena_bytes(&self.directory, 1)?)
            .ok_or_else(|| invalid("page arena size overflow"))?;

        let mut entries: Vec<(K, V)> = Vec::with_capacity(
            usize::try_from(durable.len)
                .map_err(|_| invalid("collection is too large for this process"))?,
        );
        if let Some(root) = durable.root.clone() {
            let mut reader = PageReader::<F>::open(&self.directory, durable.arena, durable.end)?;
            tree_collect(&mut reader, root, &mut entries)?;
        }
        if entries.len() as u64 != durable.len {
            return Err(invalid(
                "root manifest length does not match reachable entries",
            ));
        }

        let target_arena = 1 - durable.arena;
        let target_path = page_path(&self.directory, target_arena);
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(true)
            .open(&target_path)?;
        let mut pages = PageWriter::<F> {
            pending: None,
            leaf_hint: self.predict_leaf_size.then_some(FANOUT),
            leaf_boundary: self.leaf_boundary,
            file,
            committed_end: 0,
            tail: 0,
            format: PhantomData,
        };
        let root = if let Some(bytes) = self.leaf_budget {
            pages.buffered(|pages| build_sorted(pages, entries.into_iter().map(Ok), Some(bytes)))?
        } else {
            build_dense_tree(&mut pages, entries)?
        };
        history::Journal::start(&self.directory, &durable)?.finish(&mut pages)?;
        let (manifest, manifest_len) = pages.write_record(&Manifest {
            root: root.clone(),
            len: durable.len,
        })?;
        pages.file.sync_all()?;
        sync_directory(&self.directory)?;

        let first_generation = durable.generation + 1;
        let first_anchor = Anchor {
            arena: target_arena,
            schema: self.schema,
            generation: first_generation,
            end: pages.tail,
            manifest,
            manifest_len,
        };
        publish_anchor(&self.directory, first_anchor)?;
        let generation = first_generation + 1;
        publish_anchor(
            &self.directory,
            Anchor {
                generation,
                ..first_anchor
            },
        )?;

        let bytes_after = pages.tail.saturating_add(retained);
        self.state = State {
            manifest,
            arena: target_arena,
            generation,
            end: pages.tail,
            root,
            len: durable.len,
        };
        if old.is_some() {
            let old_path = page_path(&self.directory, durable.arena);
            match fs::remove_file(&old_path) {
                Ok(()) => sync_directory(&self.directory)?,
                Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                Err(error) => {
                    return Err(io::Error::new(
                        error.kind(),
                        format!(
                            "compaction was published, but the old page arena could not be removed: {error}"
                        ),
                    ));
                }
            }
        }
        Ok(CompactionStats {
            generation,
            entries: durable.len,
            bytes_before,
            bytes_after,
            reclaimed_bytes: bytes_before.saturating_sub(bytes_after),
        })
    }
}

/// A durable database system whose ROOT and candidates are elements of one set.
pub struct WholeValueDurableDatabaseSystem<T, C, F> {
    tree: DurableBPlusTree<DatabaseAddress<T>, DatabaseVersion<C>, F>,
    system: ConstrainedDatabaseSystem<T, C>,
}

impl<T, C, F> WholeValueDurableDatabaseSystem<T, C, F>
where
    T: Clone + Ord + DeserializeOwned + Serialize,
    C: Clone + Collection + DeserializeOwned + Serialize,
    F: SnapshotFormat,
{
    /// Create a system containing one initial database at ROOT.
    pub fn create(directory: impl AsRef<Path>, schema: u64, database: C) -> io::Result<Self> {
        let tree = DurableBPlusTree::open(directory, schema)?;
        if !tree.is_empty() {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                "durable database system already exists",
            ));
        }
        let constrained = ConstrainedDatabaseSystem::new(database)?;
        let mut system = Self {
            tree,
            system: constrained.clone(),
        };
        system.publish_transition(constrained, [DatabaseAddress::Root])?;
        Ok(system)
    }

    /// Open a durable database system. Use [`Self::create`] for a new store.
    pub fn open(directory: impl AsRef<Path>, schema: u64) -> io::Result<Self> {
        let (tree, lock) = DurableBPlusTree::open_guarded(directory.as_ref(), schema)?;
        let raw = load_database_system(&tree)?;
        drop(lock);
        let system = ConstrainedDatabaseSystem::try_from_raw(raw)?;
        Ok(Self { tree, system })
    }

    pub const fn physical_generation(&self) -> u64 {
        self.tree.generation()
    }

    pub fn refresh(&mut self) -> io::Result<()> {
        let result = Self::open(&self.tree.directory, self.tree.schema).map(|next| (next, ()));
        publish_staged(self, result)
    }

    /// Rebuild the durable database set into dense pages.
    pub fn compact(&mut self) -> io::Result<CompactionStats> {
        let mut tree = self.staged_tree();
        let result = tree.compact(tree.generation()).map(|stats| (tree, stats));
        publish_staged(&mut self.tree, result)
    }

    // Raw tree operations may refresh their state on a conflict. Never pair
    // that newer generation with the previous in-memory database system.
    fn staged_tree(&self) -> DurableBPlusTree<DatabaseAddress<T>, DatabaseVersion<C>, F> {
        DurableBPlusTree {
            directory: self.tree.directory.clone(),
            schema: self.tree.schema,
            state: self.tree.state.clone(),
            anchor_sync: self.tree.anchor_sync,
            leaf_budget: self.tree.leaf_budget,
            predict_leaf_size: self.tree.predict_leaf_size,
            leaf_boundary: self.tree.leaf_boundary,
            format: PhantomData,
        }
    }

    pub fn root(&self) -> io::Result<C> {
        Ok(self.system.root().clone())
    }

    pub fn begin(&mut self, transaction: T) -> io::Result<()> {
        let candidate = self
            .system
            .apply(DatabaseOperation::Begin(transaction.clone()))?;
        self.publish_transition(candidate, [DatabaseAddress::Candidate(transaction)])
    }

    pub fn change_whole(&mut self, transaction: T, change: C::Change) -> io::Result<()> {
        let candidate = self.system.apply(DatabaseOperation::Change {
            transaction: transaction.clone(),
            change,
        })?;
        self.publish_transition(candidate, [DatabaseAddress::Candidate(transaction)])
    }

    pub fn rollback(&mut self, transaction: T) -> io::Result<()> {
        let candidate = self
            .system
            .apply(DatabaseOperation::Rollback(transaction.clone()))?;
        self.publish_transition(candidate, [DatabaseAddress::Candidate(transaction)])
    }

    pub fn commit(&mut self, transaction: T) -> io::Result<()> {
        let candidate = self
            .system
            .apply(DatabaseOperation::Commit(transaction.clone()))?;
        self.publish_transition(
            candidate,
            [
                DatabaseAddress::Root,
                DatabaseAddress::Candidate(transaction),
            ],
        )
    }

    fn publish_transition(
        &mut self,
        candidate: ConstrainedDatabaseSystem<T, C>,
        addresses: impl IntoIterator<Item = DatabaseAddress<T>>,
    ) -> io::Result<()> {
        let changes = addresses
            .into_iter()
            .map(
                |address| match restrict(candidate.raw(), One(address.clone())).next() {
                    Some((_, value)) => MapChange::Associate {
                        key: address,
                        value: value.clone(),
                    },
                    None => MapChange::Remove { key: address },
                },
            )
            .collect::<Vec<_>>();
        let mut tree = self.staged_tree();
        let result = tree.publish(tree.generation(), changes).map(|_| {
            (
                Self {
                    tree,
                    system: candidate,
                },
                (),
            )
        });
        publish_staged(self, result)
    }
}

impl<T, N, K, V, F>
    WholeValueDurableDatabaseSystem<T, PersistentBPlusTree<N, PersistentBPlusTree<K, V>>, F>
where
    T: Clone + Ord + DeserializeOwned + Serialize,
    N: Clone + Ord + DeserializeOwned + Serialize,
    K: Clone + Ord + DeserializeOwned + Serialize,
    V: Clone + DeserializeOwned + Serialize,
    F: SnapshotFormat,
{
    /// Apply the same named-map change language as the partial-write strategy,
    /// then serialize the resulting candidate as a whole value.
    pub fn change(&mut self, transaction: T, change: DatabaseChange<N, K, V>) -> io::Result<()> {
        self.change_batch(transaction, ApplyBatch(vec![change]))
    }

    /// Apply a finite composition and serialize the candidate once.
    pub fn change_batch(
        &mut self,
        transaction: T,
        batch: ApplyBatch<DatabaseChange<N, K, V>>,
    ) -> io::Result<()> {
        let candidate = self
            .system
            .apply_database_batch(transaction.clone(), batch)?;
        self.publish_transition(candidate, [DatabaseAddress::Candidate(transaction)])
    }
}

mod history;
pub use history::{
    AdaptiveHistoryGc, HistoryDecision, HistoryGc, HistoryGcPolicy, HistoryGcStrategy,
    HistoryPlacement, HistoryRamp, HistoryReleaseGate, HistorySample, HistoryThrottle,
};
#[cfg(target_os = "linux")]
mod redo;
#[cfg(target_os = "linux")]
pub use redo::{
    EncodedRedo, PipelinedRedo, RedoLayerCache, RedoLayout, RedoLimits, RedoReadSession,
    RedoRecovery, RedoSync, RedoTree, SharedRedoReadSession,
};
#[cfg(all(feature = "postcard", feature = "mmap", target_os = "linux"))]
pub use session::{IndexAccess, MappedBinaryIndex, MappedLeafIndex};
#[cfg(target_os = "linux")]
pub use session::{RedoUpdateInbox, RedoUpdates};
mod ranges;
mod session;
pub use ranges::RangeBatch;
#[cfg(all(target_os = "linux", feature = "postcard"))]
pub use session::BinaryBatch;
#[cfg(all(target_os = "linux", feature = "mmap"))]
pub use session::FrozenPrefault;
#[cfg(unix)]
pub use session::LeafHeat;
pub use session::capacity as cache_capacity;
#[cfg(target_os = "linux")]
pub use session::{AccessPattern, PrefixPlan};
pub use session::{
    BatchSplit, CachePolicy, CacheStats, CertificationWindow, ConcurrencyControl, ConflictReply,
    CowPutInbox, CowPuts, CowRangeUpdateInbox, CowRangeUpdates, CowTransactionInbox,
    CowTransactions, CowUpdateInbox, CowUpdates, IntervalSummary, LeafDensity, PageEviction,
    RangeFold, ReadSession, ScanBuffers, ScanCacheStats, ScanMemo, SecondTouchFilter,
    SummaryPlanner, SummaryStrategy, Transaction, UpdateGathering, WarmPolicy, WriteBatch,
};
mod referenced_database;
pub use referenced_database::{
    DurableCollectionFamily, DurableCollectionReader, DurableCollectionWriter,
    DurableDatabaseSystem, DurableHeterogeneousDatabaseSystem, StoredCollectionRoot,
};

fn load_database_system<T, C, F>(
    tree: &DurableBPlusTree<DatabaseAddress<T>, DatabaseVersion<C>, F>,
) -> io::Result<DatabaseSystem<T, C>>
where
    T: Clone + Ord + DeserializeOwned + Serialize,
    C: Clone + DeserializeOwned + Serialize,
    F: SnapshotFormat,
{
    let mut system = DatabaseSystem::new();
    for (key, value) in tree.all_entries()? {
        apply(&mut system, Associate { key, value })?;
    }
    Ok(system)
}

struct PageReader<F> {
    #[cfg(all(feature = "mmap", target_os = "linux"))]
    mapping: Option<std::sync::Arc<memmap2::Mmap>>,
    file: std::sync::Arc<File>,
    end: u64,
    format: PhantomData<fn() -> F>,
}

impl<F: SnapshotFormat> PageReader<F> {
    fn open(directory: &Path, arena: u32, end: u64) -> io::Result<Self> {
        if end == 0 {
            return Err(invalid("empty store has no page file"));
        }
        let file = File::open(page_path(directory, arena))?;
        if file.metadata()?.len() < end {
            return Err(invalid("page file is shorter than the published root"));
        }
        Ok(Self {
            file: file.into(),
            end,
            #[cfg(all(feature = "mmap", target_os = "linux"))]
            mapping: None,
            format: PhantomData,
        })
    }

    fn read_page<K: DeserializeOwned + Ord, V: DeserializeOwned>(
        &self,
        link: &Link<K>,
    ) -> io::Result<Page<K, V>> {
        let (_, payload) = read_record_bytes(&self.file, link.address, self.end)?;
        Self::decode_page(link, &payload)
    }

    fn decode_page<K: DeserializeOwned + Ord, V: DeserializeOwned>(
        link: &Link<K>,
        payload: &[u8],
    ) -> io::Result<Page<K, V>> {
        Self::validate_page(link, F::decode_slice(payload)?)
    }

    fn validate_page<K: Ord, V>(link: &Link<K>, page: Page<K, V>) -> io::Result<Page<K, V>> {
        let valid = page.matches_fence(link)
            && match &page {
                Page::Leaf(rows) => {
                    rows.len() <= FANOUT && rows.windows(2).all(|pair| pair[0].0 < pair[1].0)
                }
                Page::Branch(children) => {
                    children.len() <= FANOUT
                        && children
                            .windows(2)
                            .all(|pair| pair[0].first < pair[1].first)
                        && children
                            .iter()
                            .all(|child| valid_child(child.address, link.address))
                }
            };
        if !valid {
            return Err(invalid("invalid B+ tree page"));
        }
        Ok(page)
    }
}

// Gaps are unreachable bytes, not logical records. A gap is strictly
// smaller than the record, even when the requested unit is very large.
fn leaf_gap(tail: u64, size: usize, unit: std::num::NonZeroU32) -> usize {
    let unit = u64::from(unit.get());
    let left = unit - tail % unit;
    if size as u64 <= unit && left < size as u64 {
        left as usize
    } else {
        0
    }
}

#[derive(Clone, Copy, Debug)]
enum LeafPadding {
    Full(std::num::NonZeroU32),
    Budgeted {
        unit: std::num::NonZeroU32,
        divisor: std::num::NonZeroU32,
        remaining: u64,
        credit: u64,
    },
}

impl LeafPadding {
    fn gap(&mut self, tail: u64, size: usize) -> usize {
        match self {
            Self::Full(unit) => leaf_gap(tail, size, *unit),
            Self::Budgeted {
                unit,
                divisor,
                remaining,
                credit,
            } => {
                let earned = size as u64 / u64::from(divisor.get());
                *credit += earned.min(*remaining - *credit);
                let gap = leaf_gap(tail, size, *unit);
                if gap as u64 > *credit {
                    return 0;
                }
                *credit -= gap as u64;
                *remaining -= gap as u64;
                gap
            }
        }
    }
}

struct PageWriter<F> {
    pending: Option<(Vec<u8>, usize)>,
    leaf_hint: Option<usize>,
    leaf_boundary: Option<LeafPadding>,
    file: File,
    committed_end: u64,
    tail: u64,
    format: PhantomData<fn() -> F>,
}

impl<F: SnapshotFormat> PageWriter<F> {
    const BUFFER: usize = 64 * 1024;

    // Only builders that read exclusively from the old tree may opt in.
    // Errors abort publication; never retry a partially written prefix on drop.
    fn buffered<T>(&mut self, build: impl FnOnce(&mut Self) -> io::Result<T>) -> io::Result<T> {
        self.buffered_limit(Self::BUFFER, build)
    }

    fn buffered_limit<T>(
        &mut self,
        limit: usize,
        build: impl FnOnce(&mut Self) -> io::Result<T>,
    ) -> io::Result<T> {
        debug_assert!(self.pending.is_none());
        self.pending = Some((Vec::new(), limit));
        let result = build(self).and_then(|value| {
            self.flush_pending()?;
            Ok(value)
        });
        self.pending = None;
        result
    }

    fn flush_pending(&mut self) -> io::Result<()> {
        if let Some((buf, _)) = &mut self.pending
            && !buf.is_empty()
        {
            // Readers may share this file description and change its offset.
            self.file
                .seek(SeekFrom::Start(self.tail - buf.len() as u64))?;
            crate::byte_writer::exact(&mut self.file, buf)?;
            buf.clear();
        }
        Ok(())
    }

    fn reader(&self) -> io::Result<PageReader<F>> {
        Ok(PageReader {
            file: self.file.try_clone()?.into(),
            #[cfg(all(feature = "mmap", target_os = "linux"))]
            mapping: None,
            end: if self.pending.is_some() {
                self.committed_end
            } else {
                self.committed_end.max(self.tail)
            },
            format: PhantomData,
        })
    }

    fn read_page<K: DeserializeOwned + Ord, V: DeserializeOwned>(
        &self,
        link: &Link<K>,
    ) -> io::Result<Page<K, V>> {
        // Buffered builders traverse only the immutable committed tree.
        // Other builders can also follow pages they have just written.
        #[cfg(unix)]
        if self.pending.is_some() {
            return session::positioned_prefix::<{ session::SMALL_RECORD_WINDOW }, _>(
                &self.file,
                link.address,
                self.committed_end,
                None,
                |payload| PageReader::<F>::decode_page(link, payload),
            )
            .map(|(page, _)| page);
        }
        self.reader()?.read_page(link)
    }

    fn write_page<K: Serialize, V: Serialize>(&mut self, page: &Page<K, V>) -> io::Result<u64> {
        let mut payload = Vec::new();
        F::encode_into_vec(&mut payload, page)?;
        self.write_payload(payload, matches!(page, Page::Leaf(_)))
            .map(|record| record.0)
    }

    fn write_record<T: Serialize + ?Sized>(&mut self, value: &T) -> io::Result<(u64, u32)> {
        let mut payload = Vec::new();
        F::encode_into_vec(&mut payload, value)?;
        self.write_payload(payload, false)
    }

    fn write_payload(&mut self, payload: Vec<u8>, leaf: bool) -> io::Result<(u64, u32)> {
        if payload.is_empty() || payload.len() > MAX_RECORD_BYTES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "encoded B+ tree record is empty or exceeds 16 MiB",
            ));
        }
        let length = u32::try_from(payload.len())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "record is too large"))?;
        let size = payload.len() + size_of::<u32>();
        let gap = if leaf {
            self.leaf_boundary
                .as_mut()
                .map_or(0, |policy| policy.gap(self.tail, size))
        } else {
            0
        };
        let address = self
            .tail
            .checked_add(gap as u64)
            .ok_or_else(|| invalid("leaf boundary offset overflow"))?;
        let next = address
            .checked_add(4 + u64::from(length))
            .ok_or_else(|| invalid("page file offset overflow"))?;
        if self
            .pending
            .as_ref()
            .is_some_and(|(buf, limit)| gap + size > *limit - buf.len())
        {
            self.flush_pending()?;
        }
        if let Some((buf, limit)) = &mut self.pending
            && gap + size <= *limit
        {
            buf.resize(buf.len() + gap, 0);
            buf.extend_from_slice(&length.to_le_bytes());
            buf.extend_from_slice(&payload);
        } else {
            self.file.seek(SeekFrom::Start(address))?;
            self.file.write_all(&length.to_le_bytes())?;
            self.file.write_all(&payload)?;
        }
        self.tail = next;
        Ok((address, length))
    }
}

struct Insertion<K> {
    root: Link<K>,
    added: bool,
}

struct Deletion<K> {
    root: Option<Link<K>>,
    removed: bool,
}

fn tree_get<K, V, F>(
    pages: &mut PageReader<F>,
    mut link: Option<Link<K>>,
    key: &K,
) -> io::Result<Option<V>>
where
    K: Clone + Ord + DeserializeOwned,
    V: DeserializeOwned,
    F: SnapshotFormat,
{
    let Some(mut current) = link.take() else {
        return Ok(None);
    };
    if key < &current.first {
        return Ok(None);
    }
    loop {
        match pages.read_page(&current)? {
            Page::Leaf(mut rows) => {
                return Ok(rows
                    .binary_search_by(|row| row.0.cmp(key))
                    .ok()
                    .map(|position| rows.swap_remove(position).1));
            }
            Page::Branch(children) => current = children[child_index(&children, key)].clone(),
        }
    }
}

fn tree_visit<K, V, F>(
    pages: &mut PageReader<F>,
    link: Link<K>,
    first: &K,
    last: &K,
    mut limit: usize,
    rows: &mut Vec<(K, V)>,
) -> io::Result<()>
where
    K: Clone + Ord + DeserializeOwned,
    V: DeserializeOwned,
    F: SnapshotFormat,
{
    visit_with::<false, _, _>(
        &mut |link| pages.read_page(link),
        link,
        first,
        last,
        &mut limit,
        &mut |k, v| {
            rows.push((k, v));
            Ok(())
        },
    )
}

fn visit_with<const DESC: bool, K: Clone + Ord, V>(
    read: &mut impl FnMut(&Link<K>) -> io::Result<Page<K, V>>,
    link: Link<K>,
    first: &K,
    last: &K,
    remaining: &mut usize,
    emit: &mut impl FnMut(K, V) -> io::Result<()>,
) -> io::Result<()> {
    visit_routed::<DESC, _, _>(
        &mut |l| read(l).map(VisitPage::Full),
        link,
        first,
        last,
        remaining,
        emit,
    )
}

enum VisitPage<K, V> {
    Full(Page<K, V>),
    // Already selected from a validated, borrowed branch.
    Window(Vec<Link<K>>),
}

fn visit_routed<const DESC: bool, K: Clone + Ord, V>(
    read: &mut impl FnMut(&Link<K>) -> io::Result<VisitPage<K, V>>,
    link: Link<K>,
    first: &K,
    last: &K,
    remaining: &mut usize,
    emit: &mut impl FnMut(K, V) -> io::Result<()>,
) -> io::Result<()> {
    if *remaining == 0 {
        return Ok(());
    }
    let page = read(&link)?;
    let selected = matches!(&page, VisitPage::Window(_));
    match page {
        VisitPage::Full(Page::Leaf(entries)) => {
            if DESC {
                for (k, v) in entries.into_iter().rev() {
                    if &k < first {
                        break;
                    }
                    if &k <= last {
                        emit(k, v)?;
                        *remaining -= 1;
                        if *remaining == 0 {
                            break;
                        }
                    }
                }
                return Ok(());
            }
            // Both readers validate strict leaf order in decode_page.
            // Interior leaves need only two comparisons, even for strings.
            if let (Some((lo, _)), Some((hi, _))) = (entries.first(), entries.last())
                && first <= lo
                && hi <= last
            {
                for (k, v) in entries {
                    emit(k, v)?;
                    *remaining -= 1;
                    if *remaining == 0 {
                        return Ok(());
                    }
                }
                return Ok(());
            }
            for (k, v) in entries {
                if &k >= first && &k <= last {
                    emit(k, v)?;
                    *remaining -= 1;
                    if *remaining == 0 {
                        return Ok(());
                    }
                }
            }
        }
        VisitPage::Full(Page::Branch(children)) | VisitPage::Window(children) => {
            let start = if selected {
                0
            } else {
                child_index(&children, first)
            };
            if DESC {
                let end = children.partition_point(|child| &child.first <= last);
                for child in children.into_iter().take(end).skip(start).rev() {
                    if *remaining == 0 {
                        break;
                    }
                    visit_routed::<true, _, _>(read, child, first, last, remaining, emit)?;
                }
                return Ok(());
            }
            for child in children.into_iter().skip(start) {
                if *remaining == 0 || &child.first > last {
                    break;
                }
                visit_routed::<false, _, _>(read, child, first, last, remaining, emit)?;
            }
        }
    }
    Ok(())
}

fn tree_collect<K, V, F>(
    pages: &mut PageReader<F>,
    link: Link<K>,
    entries: &mut Vec<(K, V)>,
) -> io::Result<()>
where
    K: Clone + Ord + DeserializeOwned,
    V: DeserializeOwned,
    F: SnapshotFormat,
{
    match pages.read_page(&link)? {
        Page::Leaf(rows) => entries.extend(rows),
        Page::Branch(children) => {
            for child in children {
                tree_collect(pages, child, entries)?;
            }
        }
    }
    Ok(())
}

fn build_dense_tree<K, V, F>(
    pages: &mut PageWriter<F>,
    entries: Vec<(K, V)>,
) -> io::Result<Option<Link<K>>>
where
    K: Clone + Serialize,
    V: Serialize,
    F: SnapshotFormat,
{
    build_sorted(pages, entries.into_iter().map(Ok), None)
}

fn emit_leaves<K: Clone + Serialize, V: Serialize, F: SnapshotFormat>(
    pages: &mut PageWriter<F>,
    rows: Vec<(K, V)>,
    budget: Option<usize>,
    level: &mut Vec<Link<K>>,
) -> io::Result<()> {
    if let Some(bytes) = budget {
        if let Some(hint) = pages.leaf_hint {
            let next = predict_leaf::<K, V, F>(rows, bytes, hint, |first, payload| {
                let (address, _) = pages.write_payload(payload, true)?;
                level.push(Link { first, address });
                Ok(())
            })?;
            pages.leaf_hint = Some(next);
            Ok(())
        } else {
            let mut body = Vec::new();
            let mut offsets = Vec::with_capacity(rows.len() + 1);
            offsets.push(0);
            for row in &rows {
                if !F::append_element(&mut body, row)? {
                    return pack_leaf(pages, rows, bytes, level);
                }
                offsets.push(body.len());
            }
            pack_fragments(pages, &rows, &body, &offsets, bytes, level)
        }
    } else {
        level.push(write_leaf(pages, rows)?);
        Ok(())
    }
}

// Offsets are absolute in the shared encoded block. Both children
// retain the split offset; no record bytes are shared across leaves.
fn pack_fragments<K: Clone, V, F: SnapshotFormat>(
    pages: &mut PageWriter<F>,
    rows: &[(K, V)],
    body: &[u8],
    offsets: &[usize],
    budget: usize,
    level: &mut Vec<Link<K>>,
) -> io::Result<()> {
    debug_assert_eq!(offsets.len(), rows.len() + 1);
    let data = &body[offsets[0]..offsets[rows.len()]];
    // Serialize the real discriminant and count, including format headers.
    // Unit pairs occupy no bytes for concatenative formats.
    let mut payload = Vec::new();
    F::encode_into_vec(&mut payload, &Page::Leaf(vec![((), ()); rows.len()]))?;
    let limit = budget
        .saturating_sub(size_of::<u32>())
        .min(MAX_RECORD_BYTES);
    if rows.len() > 1 && payload.len().saturating_add(data.len()) > limit {
        let mid = rows.len() / 2;
        pack_fragments(pages, &rows[..mid], body, &offsets[..=mid], budget, level)?;
        return pack_fragments(pages, &rows[mid..], body, &offsets[mid..], budget, level);
    }
    payload.extend_from_slice(data);
    let first = rows[0].0.clone();
    let (address, _) = pages.write_payload(payload, true)?;
    level.push(Link { first, address });
    Ok(())
}

fn pack_leaf<K: Clone + Serialize, V: Serialize, F: SnapshotFormat>(
    pages: &mut PageWriter<F>,
    rows: Vec<(K, V)>,
    budget: usize,
    level: &mut Vec<Link<K>>,
) -> io::Result<()> {
    let leaf = Page::Leaf(rows);
    let mut payload = Vec::new();
    F::encode_into_vec(&mut payload, &leaf)?;
    let Page::Leaf(mut rows) = leaf else {
        unreachable!()
    };
    if rows.len() > 1 && (payload.len() + 4 > budget || payload.len() > MAX_RECORD_BYTES) {
        drop(payload);
        let right = rows.split_off(rows.len() / 2);
        pack_leaf(pages, rows, budget, level)?;
        return pack_leaf(pages, right, budget, level);
    }
    let first = rows[0].0.clone();
    let (address, _) = pages.write_payload(payload, true)?;
    level.push(Link { first, address });
    Ok(())
}

fn predict_leaf<K: Clone + Serialize, V: Serialize, F: SnapshotFormat>(
    rows: Vec<(K, V)>,
    budget: usize,
    mut hint: usize,
    mut emit: impl FnMut(K, Vec<u8>) -> io::Result<()>,
) -> io::Result<usize> {
    // The hint only sizes a probe. Even non-monotone codecs must pass
    // the actual byte check before publication (except indivisible rows).
    let limit = budget
        .saturating_sub(size_of::<u32>())
        .min(MAX_RECORD_BYTES);
    let mut remaining = rows;
    while !remaining.is_empty() {
        let n = hint.min(remaining.len());
        let mut rest = remaining.split_off(n);
        let leaf = Page::Leaf(remaining);
        let mut payload = Vec::new();
        F::encode_into_vec(&mut payload, &leaf)?;
        let Page::Leaf(mut prefix) = leaf else {
            unreachable!()
        };
        let estimate = limit.saturating_mul(n) / payload.len().max(1);
        if n > 1 && payload.len() > limit {
            hint = estimate.clamp(1, n - 1);
            prefix.append(&mut rest);
            remaining = prefix;
            continue;
        }
        hint = estimate.clamp(1, FANOUT);
        let first = prefix[0].0.clone();
        emit(first, payload)?;
        remaining = rest;
    }
    Ok(hint)
}

fn build_sorted<K: Clone + Serialize, V: Serialize, F: SnapshotFormat>(
    pages: &mut PageWriter<F>,
    mut entries: impl Iterator<Item = io::Result<(K, V)>>,
    budget: Option<usize>,
) -> io::Result<Option<Link<K>>> {
    let mut level = Vec::new();
    loop {
        let rows = entries
            .by_ref()
            .take(if budget.is_some() {
                pages.leaf_hint.unwrap_or(FANOUT)
            } else {
                FANOUT
            })
            .collect::<io::Result<Vec<_>>>()?;
        if rows.is_empty() {
            break;
        }
        emit_leaves(pages, rows, budget, &mut level)?;
    }
    if level.is_empty() {
        return Ok(None);
    }
    while level.len() > 1 {
        let mut children = level.into_iter();
        let mut parents = Vec::new();
        loop {
            let group = children.by_ref().take(FANOUT).collect::<Vec<_>>();
            if group.is_empty() {
                break;
            }
            parents.push(write_branch::<K, V, F>(pages, group)?);
        }
        level = parents;
    }
    Ok(level.pop())
}

fn tree_insert<K, V, F>(
    pages: &mut PageWriter<F>,
    root: Option<Link<K>>,
    key: K,
    value: V,
) -> io::Result<Insertion<K>>
where
    K: Clone + Ord + DeserializeOwned + Serialize,
    V: DeserializeOwned + Serialize,
    F: SnapshotFormat,
{
    let Some(root) = root else {
        let page = Page::Leaf(vec![(key.clone(), value)]);
        return Ok(Insertion {
            root: Link {
                first: key,
                address: pages.write_page(&page)?,
            },
            added: true,
        });
    };
    let (left, right, added) = insert_at(pages, root, key, value)?;
    let root = if let Some(right) = right {
        write_branch::<K, V, F>(pages, vec![left, right])?
    } else {
        left
    };
    Ok(Insertion { root, added })
}

fn insert_at<K, V, F>(
    pages: &mut PageWriter<F>,
    link: Link<K>,
    key: K,
    value: V,
) -> io::Result<(Link<K>, Option<Link<K>>, bool)>
where
    K: Clone + Ord + DeserializeOwned + Serialize,
    V: DeserializeOwned + Serialize,
    F: SnapshotFormat,
{
    match pages.read_page(&link)? {
        Page::Leaf(mut rows) => {
            let added = match rows.binary_search_by(|row| row.0.cmp(&key)) {
                Ok(position) => {
                    rows[position].1 = value;
                    false
                }
                Err(position) => {
                    rows.insert(position, (key, value));
                    true
                }
            };
            let right = (rows.len() > FANOUT).then(|| rows.split_off(rows.len() / 2));
            let left = write_leaf(pages, rows)?;
            let right = right.map(|rows| write_leaf(pages, rows)).transpose()?;
            Ok((left, right, added))
        }
        Page::Branch(mut children) => {
            let slot = child_index(&children, &key);
            let (left, right, added) = insert_at(pages, children[slot].clone(), key, value)?;
            children[slot] = left;
            if let Some(right) = right {
                children.insert(slot + 1, right);
            }
            let right = (children.len() > FANOUT).then(|| children.split_off(children.len() / 2));
            let left = write_branch::<K, V, F>(pages, children)?;
            let right = right
                .map(|children| write_branch::<K, V, F>(pages, children))
                .transpose()?;
            Ok((left, right, added))
        }
    }
}

fn tree_delete<K, V, F>(
    pages: &mut PageWriter<F>,
    root: Option<Link<K>>,
    key: &K,
) -> io::Result<Deletion<K>>
where
    K: Clone + Ord + DeserializeOwned + Serialize,
    V: DeserializeOwned + Serialize,
    F: SnapshotFormat,
{
    let Some(root) = root else {
        return Ok(Deletion {
            root: None,
            removed: false,
        });
    };
    let (root, removed) = delete_at::<K, V, F>(pages, root, key, true)?;
    Ok(Deletion { root, removed })
}

fn delete_at<K, V, F>(
    pages: &mut PageWriter<F>,
    link: Link<K>,
    key: &K,
    is_root: bool,
) -> io::Result<(Option<Link<K>>, bool)>
where
    K: Clone + Ord + DeserializeOwned + Serialize,
    V: DeserializeOwned + Serialize,
    F: SnapshotFormat,
{
    match pages.read_page::<K, V>(&link)? {
        Page::Leaf(mut rows) => {
            let Ok(position) = rows.binary_search_by(|row| row.0.cmp(key)) else {
                return Ok((Some(link), false));
            };
            rows.remove(position);
            if rows.is_empty() {
                Ok((None, true))
            } else {
                Ok((Some(write_leaf(pages, rows)?), true))
            }
        }
        Page::Branch(mut children) => {
            let slot = child_index(&children, key);
            let (child, removed) = delete_at::<K, V, F>(pages, children[slot].clone(), key, false)?;
            if !removed {
                return Ok((Some(link), false));
            }
            match child {
                Some(child) => children[slot] = child,
                None => {
                    children.remove(slot);
                }
            }
            if children.is_empty() {
                Ok((None, true))
            } else if is_root && children.len() == 1 {
                Ok((Some(children.remove(0)), true))
            } else {
                Ok((Some(write_branch::<K, V, F>(pages, children)?), true))
            }
        }
    }
}

fn write_leaf<K: Clone + Serialize, V: Serialize, F: SnapshotFormat>(
    pages: &mut PageWriter<F>,
    rows: Vec<(K, V)>,
) -> io::Result<Link<K>> {
    let first = rows[0].0.clone();
    let address = pages.write_page(&Page::Leaf(rows))?;
    Ok(Link { first, address })
}

fn write_branch<K: Clone + Serialize, V: Serialize, F: SnapshotFormat>(
    pages: &mut PageWriter<F>,
    children: Vec<Link<K>>,
) -> io::Result<Link<K>> {
    let first = children[0].first.clone();
    let address = pages.write_page::<K, V>(&Page::Branch(children))?;
    Ok(Link { first, address })
}

#[inline]
fn full_slot(at_or_before: impl Fn(usize) -> bool) -> usize {
    let mut slot = 0;
    for step in [8, 4, 2, 1] {
        let probe = slot + step;
        if at_or_before(probe) {
            slot = probe;
        }
    }
    slot
}

fn child_index<K: Ord>(children: &[Link<K>], key: &K) -> usize {
    // On a full branch the four decisions select one of 16 slots.
    // Slot zero is the fallback even below the first fence.
    if let Ok(full) = <&[Link<K>; 16]>::try_from(children) {
        return full_slot(|i| &full[i].first <= key);
    }
    children
        .partition_point(|child| &child.first <= key)
        .saturating_sub(1)
}

fn read_state<K, V, F>(directory: &Path, schema: u64) -> io::Result<State<K>>
where
    K: Clone + Ord + DeserializeOwned,
    V: DeserializeOwned,
    F: SnapshotFormat,
{
    Ok(read_snapshot::<K, V, F>(directory, schema)?.state)
}

// Keep the file and root decoded for validation available to session capture.
struct LoadedSnapshot<K, V, F> {
    state: State<K>,
    pages: Option<PageReader<F>>,
    root: Option<(Page<K, V>, usize)>,
}

fn read_snapshot<K, V, F>(directory: &Path, schema: u64) -> io::Result<LoadedSnapshot<K, V, F>>
where
    K: Clone + Ord + DeserializeOwned,
    V: DeserializeOwned,
    F: SnapshotFormat,
{
    let Some(anchor) = read_anchor(directory, schema)? else {
        return Ok(LoadedSnapshot {
            state: empty_state(),
            pages: None,
            root: None,
        });
    };
    load_anchor_state::<K, V, F>(directory, anchor)
}

// Choose by anchor integrity before reading any pages. A failure loading
// the selected generation must never authorize truncation to an older end.
fn read_anchor(directory: &Path, schema: u64) -> io::Result<Option<Anchor>> {
    let anchor_path = directory.join(ANCHOR);
    let mut bytes = [0; ANCHOR_BYTES];
    match File::open(&anchor_path) {
        Ok(mut file) => {
            if file.metadata()?.len() != ANCHOR_BYTES as u64 {
                return Err(invalid("invalid root anchor length"));
            }
            file.read_exact(&mut bytes)?;
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            if page_path(directory, 0).try_exists()? || page_path(directory, 1).try_exists()? {
                return Err(invalid("page file exists without a root anchor"));
            }
            return Ok(None);
        }
        Err(error) => return Err(error),
    }

    let mut newest: Option<Anchor> = None;
    let mut nonzero = false;
    for slot in bytes.as_chunks::<ANCHOR_SLOT_BYTES>().0 {
        nonzero |= slot.iter().any(|byte| *byte != 0);
        if let Some(anchor) = decode_anchor(slot)? {
            if anchor.schema != schema {
                return Err(invalid("root anchor uses a different schema"));
            }
            if newest.is_none_or(|old| old.generation < anchor.generation) {
                newest = Some(anchor);
            }
        }
    }
    if newest.is_none() && nonzero {
        return Err(invalid("both root anchor slots are invalid"));
    }
    Ok(newest)
}

fn load_anchor_state<K, V, F>(
    directory: &Path,
    anchor: Anchor,
) -> io::Result<LoadedSnapshot<K, V, F>>
where
    K: Clone + Ord + DeserializeOwned,
    V: DeserializeOwned,
    F: SnapshotFormat,
{
    if anchor.generation == 0
        || anchor.arena > 1
        || u64::from(anchor.manifest_len) > MAX_RECORD_BYTES as u64
        || anchor
            .manifest
            .checked_add(4 + u64::from(anchor.manifest_len))
            != Some(anchor.end)
    {
        return Err(invalid("invalid root anchor fields"));
    }
    let pages = PageReader::<F>::open(directory, anchor.arena, anchor.end)?;
    let (length, payload) = read_record_bytes(&pages.file, anchor.manifest, anchor.end)?;
    if length != anchor.manifest_len {
        return Err(invalid("root manifest length does not match the anchor"));
    }
    let manifest: Manifest<K> = F::decode(payload.as_slice())?;
    if manifest
        .root
        .as_ref()
        .is_some_and(|root| root.address >= anchor.manifest)
    {
        return Err(invalid("root page is outside the published page region"));
    }
    let (pages, root) = match manifest.root.as_ref() {
        Some(link) => {
            let page = pages.read_sized(link)?;
            (Some(pages), Some(page))
        }
        None if manifest.len == 0 => (None, None),
        None => return Err(invalid("empty root has a nonzero length")),
    };
    Ok(LoadedSnapshot {
        state: State {
            manifest: anchor.manifest,
            arena: anchor.arena,
            generation: anchor.generation,
            end: anchor.end,
            root: manifest.root,
            len: manifest.len,
        },
        pages,
        root,
    })
}

fn empty_state<K>() -> State<K> {
    State {
        manifest: 0,
        arena: 0,
        generation: 0,
        end: 0,
        root: None,
        len: 0,
    }
}

fn validate_record_length(address: u64, end: u64, length: u32) -> io::Result<()> {
    if length == 0
        || length as usize > MAX_RECORD_BYTES
        || address
            .checked_add(4 + u64::from(length))
            .is_none_or(|record_end| record_end > end)
    {
        return Err(invalid("invalid encoded record length"));
    }
    Ok(())
}

fn read_record_bytes(file: &File, address: u64, end: u64) -> io::Result<(u32, Vec<u8>)> {
    if address
        .checked_add(4)
        .is_none_or(|header_end| header_end > end)
    {
        return Err(invalid(
            "record header is outside the published page region",
        ));
    }
    #[cfg(unix)]
    use std::os::unix::fs::FileExt;
    #[cfg(not(unix))]
    let mut file = file;
    #[cfg(not(unix))]
    file.seek(SeekFrom::Start(address))?;
    let mut header = [0; 4];
    #[cfg(unix)]
    file.read_exact_at(&mut header, address)?;
    #[cfg(not(unix))]
    file.read_exact(&mut header)?;
    let length = u32::from_le_bytes(header);
    validate_record_length(address, end, length)?;
    let mut payload = vec![0; length as usize];
    #[cfg(unix)]
    file.read_exact_at(&mut payload, address + 4)?;
    #[cfg(not(unix))]
    file.read_exact(&mut payload)?;
    Ok((length, payload))
}

// The lock lives in anchor.lock, so replacing the anchor inode is safe.
// Before generation one there is no valid fallback slot for a torn write.
fn install_anchor(directory: &Path, first: Option<Anchor>) -> io::Result<()> {
    let mut builder = tempfile::Builder::new();
    builder.prefix("stage-anchor-");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        builder.permissions(fs::Permissions::from_mode(0o666));
    }
    let mut tmp = builder.tempfile_in(directory)?;
    let mut bytes = [0; ANCHOR_BYTES];
    if let Some(anchor) = first {
        bytes[ANCHOR_SLOT_BYTES..].copy_from_slice(&encode_anchor(anchor));
        let old = OpenOptions::new()
            .write(true)
            .open(directory.join(ANCHOR))?;
        tmp.as_file()
            .set_permissions(old.metadata()?.permissions())?;
    }
    tmp.write_all(&bytes)?;
    tmp.as_file().sync_all()?;
    if first.is_some() {
        tmp.persist(directory.join(ANCHOR))
    } else {
        tmp.persist_noclobber(directory.join(ANCHOR))
    }
    .map_err(|e| e.error)?;
    sync_directory(directory)
}

fn ensure_anchor(directory: &Path, generation: u64) -> io::Result<()> {
    match fs::metadata(directory.join(ANCHOR)) {
        Err(e) if generation == 0 && e.kind() == io::ErrorKind::NotFound => {
            install_anchor(directory, None)
        }
        Err(e) => Err(e),
        // An earlier attempt may have installed the blank image but failed directory sync.
        Ok(meta) if meta.len() == ANCHOR_BYTES as u64 && generation == 0 => {
            sync_directory(directory)
        }
        Ok(meta) if meta.len() == ANCHOR_BYTES as u64 => Ok(()),
        Ok(_) => Err(invalid("invalid root anchor length")),
    }
}

fn publish_anchor(directory: &Path, anchor: Anchor) -> io::Result<()> {
    publish_anchor_with(directory, anchor, AnchorSync::Full)
}

fn publish_anchor_with(directory: &Path, anchor: Anchor, policy: AnchorSync) -> io::Result<()> {
    if anchor.generation == 1 {
        return install_anchor(directory, Some(anchor));
    }
    let mut file = OpenOptions::new()
        .read(true)
        .write(true)
        .open(directory.join(ANCHOR))?;
    let slot = anchor.generation % 2;
    file.seek(SeekFrom::Start(slot * ANCHOR_SLOT_BYTES as u64))?;
    file.write_all(&encode_anchor(anchor))?;
    match policy {
        AnchorSync::Full => file.sync_all(),
        #[cfg(target_os = "linux")]
        AnchorSync::Data => file.sync_data(),
    }
}

fn encode_anchor(anchor: Anchor) -> [u8; ANCHOR_SLOT_BYTES] {
    let mut bytes = [0; ANCHOR_SLOT_BYTES];
    bytes[0..8].copy_from_slice(ANCHOR_MAGIC);
    bytes[8..12].copy_from_slice(&ANCHOR_VERSION.to_le_bytes());
    bytes[12..16].copy_from_slice(&anchor.arena.to_le_bytes());
    bytes[16..24].copy_from_slice(&anchor.schema.to_le_bytes());
    bytes[24..32].copy_from_slice(&anchor.generation.to_le_bytes());
    bytes[32..40].copy_from_slice(&anchor.end.to_le_bytes());
    bytes[40..48].copy_from_slice(&anchor.manifest.to_le_bytes());
    bytes[48..52].copy_from_slice(&anchor.manifest_len.to_le_bytes());
    let checksum = crc32(&bytes[..52]);
    bytes[52..56].copy_from_slice(&checksum.to_le_bytes());
    bytes
}

fn decode_anchor(bytes: &[u8]) -> io::Result<Option<Anchor>> {
    if bytes.iter().all(|byte| *byte == 0) {
        return Ok(None);
    }
    if &bytes[0..8] != ANCHOR_MAGIC
        || read_u32(&bytes[8..12]) != ANCHOR_VERSION
        || read_u32(&bytes[52..56]) != crc32(&bytes[..52])
    {
        return Ok(None);
    }
    Ok(Some(Anchor {
        arena: read_u32(&bytes[12..16]),
        schema: read_u64(&bytes[16..24]),
        generation: read_u64(&bytes[24..32]),
        end: read_u64(&bytes[32..40]),
        manifest: read_u64(&bytes[40..48]),
        manifest_len: read_u32(&bytes[48..52]),
    }))
}

fn read_u32(bytes: &[u8]) -> u32 {
    u32::from_le_bytes(bytes.try_into().expect("fixed-size field"))
}

fn read_u64(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes.try_into().expect("fixed-size field"))
}

// The on-disk checksum remains IEEE CRC32 in every feature configuration.
// Delegate CPU dispatch to the same library used by checked snapshots.
#[cfg(feature = "checksum")]
fn crc32(bytes: &[u8]) -> u32 {
    crc32fast::hash(bytes)
}

#[cfg(not(feature = "checksum"))]
use crc32_table as crc32;

#[cfg(any(test, not(feature = "checksum")))]
const CRC32_TABLE: [u32; 256] = {
    let mut table = [0; 256];
    let mut i = 0;
    while i < table.len() {
        let mut x = i as u32;
        let mut rounds = 0;
        while rounds < 8 {
            x = (x >> 1) ^ (0xedb8_8320 & 0_u32.wrapping_sub(x & 1));
            rounds += 1;
        }
        table[i] = x;
        i += 1;
    }
    table
};

#[cfg(any(test, not(feature = "checksum")))]
fn crc32_table(bytes: &[u8]) -> u32 {
    let mut crc = u32::MAX;
    for &byte in bytes {
        crc = (crc >> 8) ^ CRC32_TABLE[usize::from(crc as u8 ^ byte)];
    }
    !crc
}

#[cfg(all(test, feature = "checksum"))]
#[test]
fn crc32_dispatch_agrees_on_unaligned_payloads() {
    let mut state = 419u64;
    let bytes: Vec<u8> = (0..65536 + 64)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state as u8
        })
        .collect();
    for offset in 0..64 {
        for len in (0..=256).chain([511, 512, 513, 4095, 4096, 4097, 16384, 32768, 65535, 65536]) {
            let payload = &bytes[offset..offset + len];
            assert_eq!(crc32(payload), crc32_table(payload));
        }
    }
}

#[cfg(all(test, feature = "checksum"))]
#[test]
#[ignore = "paired release CRC benchmark"]
fn crc32_dispatch_cpu() {
    use std::{hint::black_box, time::Instant};
    let bytes = vec![0x5a; 65536 + 1];
    for size in [24, 52, 4096, 32768, 65536] {
        let payload = &bytes[1..=size];
        let reps = (4 << 20) / size;
        for round in 0..13 {
            for phase in 0..2 {
                let fast = (round + phase) % 2 == 0;
                let t = Instant::now();
                if fast {
                    for _ in 0..reps {
                        black_box(crc32(black_box(payload)));
                    }
                } else {
                    for _ in 0..reps {
                        black_box(crc32_table(black_box(payload)));
                    }
                }
                println!(
                    "crc,{size},{round},{fast},{reps},{}",
                    t.elapsed().as_nanos()
                );
            }
        }
    }
}

#[test]
fn crc32_table_matches_bitwise_format() {
    assert_eq!(crc32(b""), 0);
    assert_eq!(crc32(b"123456789"), 0xcbf4_3926);
    let mut bytes = Vec::new();
    let mut expected = u32::MAX;
    for byte in (0..=255u8).chain((0..=255u8).rev()) {
        bytes.push(byte);
        expected ^= u32::from(byte);
        for _ in 0..8 {
            expected = (expected >> 1) ^ (0xedb8_8320 & 0_u32.wrapping_sub(expected & 1));
        }
        assert_eq!(crc32(&bytes), !expected);
        assert_eq!(crc32_table(&bytes), !expected);
    }
}

#[test]
fn anchor_prefixes_preserve_old_or_new_or_reject() -> io::Result<()> {
    for generation in [2, 256, u64::from(u32::MAX) + 1, u64::MAX] {
        let next = Anchor {
            arena: 1,
            schema: 42,
            generation,
            end: 0x12345678,
            manifest: 0x12345500,
            manifest_len: 372,
        };
        let old = Anchor {
            arena: 0,
            generation: generation - 2,
            end: 1024,
            manifest: 900,
            manifest_len: 120,
            ..next
        };
        let encoded = encode_anchor(next);
        for before in [encode_anchor(old), [0; ANCHOR_SLOT_BYTES]] {
            for cut in 0..=ANCHOR_SLOT_BYTES {
                let mut image = before;
                image[..cut].copy_from_slice(&encoded[..cut]);
                let decoded = decode_anchor(&image)?.map(encode_anchor);
                if cut >= 56 {
                    assert_eq!(decoded, Some(encoded));
                } else if let Some(valid) = decoded {
                    assert!(
                        valid == before || valid == encoded,
                        "generation={generation}, cut={cut}"
                    );
                }
            }
        }
    }
    Ok(())
}

#[cfg(feature = "postcard")]
#[test]
fn first_anchor_replaces_empty_image_and_ignores_staging_files() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let path = dir.path().join(ANCHOR);
    let stage = dir.path().join("stage-anchor-interrupted");
    fs::write(&stage, [1; 77])?;
    let open = || DurableBPlusTree::<u64, u64, crate::Postcard>::open(dir.path(), 42);
    assert_eq!(open()?.generation(), 0);
    ensure_anchor(dir.path(), 0)?;
    // Windows replacement requires the destination handle to be closed.
    // Check the old inode through a retained descriptor only on Unix.
    assert_eq!(fs::read(&path)?, [0; ANCHOR_BYTES]);
    #[cfg(unix)]
    let mut empty = File::open(&path)?;
    fs::write(page_path(dir.path(), 0), [0; 17])?;
    let mut tree = open()?;
    assert_eq!(tree.generation(), 0);
    tree.load_sorted(0, [(7, 42)])?;
    #[cfg(unix)]
    {
        let mut original = Vec::new();
        empty.read_to_end(&mut original)?;
        assert_eq!(original, [0; ANCHOR_BYTES]);
    }
    assert_ne!(fs::read(&path)?, [0; ANCHOR_BYTES]);
    assert_eq!(open()?.generation(), 1);
    let mut broken = fs::read(&path)?;
    broken[ANCHOR_SLOT_BYTES + 52] ^= 1;
    fs::write(path, broken)?;
    assert!(matches!(open(),Err(e) if e.kind() == io::ErrorKind::InvalidData));
    Ok(())
}

// Never unlink the lock files. Readers pin an arena under the anchor lock.
// Reclamation must not wait for a reader that might itself start a write.
fn pin_file(directory: &Path, arena: u32) -> io::Result<File> {
    OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(directory.join(format!("readers.{arena}.lock")))
}
fn reclaim_lock(directory: &Path, arena: u32) -> io::Result<File> {
    let lock = pin_file(directory, arena)?;
    lock.try_lock()?;
    Ok(lock)
}

fn shared_anchor(directory: &Path) -> io::Result<File> {
    let lock = match File::open(directory.join(LOCK)) {
        Ok(file) => file,
        Err(e) if e.kind() == io::ErrorKind::NotFound => open_lock(directory)?,
        Err(e) => return Err(e),
    };
    lock.lock_shared()?;
    Ok(lock)
}

// Keep the guard until the last page read. Checking before locking would
// allow compaction to recycle the address between validation and use.
fn guard_snapshot(
    directory: &Path,
    schema: u64,
    generation: u64,
    arena: u32,
    end: u64,
) -> io::Result<File> {
    let guard = shared_anchor(directory)?;
    let current = read_anchor(directory, schema)?;
    let matches = match current {
        Some(a) => persist_collections_proof_kernel::same_snapshot(
            generation,
            arena,
            end,
            a.generation,
            a.arena,
            a.end,
        ),
        None => generation == 0 && arena == 0 && end == 0,
    };
    if !matches {
        return Err(io::Error::new(
            io::ErrorKind::WouldBlock,
            "refresh stale generation",
        ));
    }
    Ok(guard)
}

fn open_lock(directory: &Path) -> io::Result<File> {
    OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(directory.join(LOCK))
}

fn page_path(directory: &Path, arena: u32) -> PathBuf {
    directory.join(format!("{PAGES_PREFIX}.{arena}"))
}

fn arena_bytes(directory: &Path, arena: u32) -> io::Result<u64> {
    match fs::metadata(page_path(directory, arena)) {
        Ok(metadata) => Ok(metadata.len()),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(0),
        Err(error) => Err(error),
    }
}

#[cfg(unix)]
fn sync_directory(directory: &Path) -> io::Result<()> {
    File::open(directory)?.sync_all()
}

#[cfg(not(unix))]
fn sync_directory(_directory: &Path) -> io::Result<()> {
    Ok(())
}

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

#[cfg(all(test, feature = "json", feature = "postcard"))]
mod tests {
    #[test]
    fn prefix_stops_before_next_leaf() {
        let mut out = vec![];
        let mut budget = 2;
        visit_with::<false, _, _>(
            &mut |link| {
                Ok(match link.address {
                    0 => Page::Branch(vec![
                        Link {
                            first: 1,
                            address: 1,
                        },
                        Link {
                            first: 4,
                            address: 2,
                        },
                    ]),
                    1 => Page::Leaf(vec![(1, ()), (2, ()), (3, ())]),
                    _ => panic!("read after limit"),
                })
            },
            Link {
                first: 1,
                address: 0,
            },
            &2,
            &9,
            &mut budget,
            &mut |k, ()| {
                out.push(k);
                Ok(())
            },
        )
        .unwrap();
        assert_eq!(out, [2, 3]);
    }

    #[test]
    fn suffix_stops_before_previous_leaf() {
        let mut out = vec![];
        let mut budget = 2;
        visit_with::<true, _, _>(
            &mut |link| {
                Ok(match link.address {
                    0 => Page::Branch(vec![
                        Link {
                            first: 1,
                            address: 1,
                        },
                        Link {
                            first: 4,
                            address: 2,
                        },
                    ]),
                    2 => Page::Leaf(vec![(4, ()), (5, ()), (6, ())]),
                    _ => panic!("read after limit"),
                })
            },
            Link {
                first: 1,
                address: 0,
            },
            &2,
            &9,
            &mut budget,
            &mut |k, ()| {
                out.push(k);
                Ok(())
            },
        )
        .unwrap();
        assert_eq!(out, [6, 5]);
    }

    use super::*;
    use crate::{Associate, Json, One, Postcard, restrict};
    use std::collections::BTreeMap;
    #[test]
    fn padding_spends_only_earned_bytes() {
        let unit = std::num::NonZeroU32::new(257).unwrap();
        for cap in [0, 1, 256, 4096, u64::MAX] {
            for d in [1, 3, 8, u32::MAX] {
                let mut policy = LeafPadding::Budgeted {
                    unit,
                    divisor: d.try_into().unwrap(),
                    remaining: cap,
                    credit: 0,
                };
                let (mut tail, mut earned, mut spent) = (0u64, 0u64, 0u64);
                for i in 1..4096 {
                    let size = 1 + (i * 47) % 400;
                    earned += size as u64 / u64::from(d);
                    let need = leaf_gap(tail, size, unit);
                    let gap = policy.gap(tail, size);
                    assert_eq!(
                        gap,
                        if need as u64 <= earned.min(cap) - spent {
                            need
                        } else {
                            0
                        }
                    );
                    spent += gap as u64;
                    assert!(spent <= cap && spent <= earned);
                    tail += gap as u64 + size as u64;
                }
            }
        }
    }

    #[test]
    fn capped_padding_keeps_snapshots_across_compaction() -> io::Result<()> {
        type Tree = DurableBPlusTree<u64, Vec<u8>, Postcard>;
        let dir = tempfile::tempdir()?;
        let open = || Tree::open(dir.path(), 1);
        let mut tree = open()?
            .with_leaf_budget(257.try_into().unwrap())
            .with_leaf_padding_budget(257.try_into().unwrap(), 8.try_into().unwrap(), 512);
        let mut data: Vec<_> = (0..1024).map(|k| (k, vec![k as u8; 100])).collect();
        tree.load_sorted(0, data.clone())?;
        let mut pin = tree.read_session(CachePolicy::Disabled)?;
        let mut write = tree.begin_write();
        write.put(17, vec![7; 70000]);
        write.commit()?;
        tree.compact(tree.generation())?;
        assert_eq!(pin.range_with_read_ahead(&0, &1023)?, data);
        data[17].1 = vec![7; 70000];
        assert_eq!(open()?.range(&0, &1023)?, data);
        Ok(())
    }

    #[test]
    fn leaf_boundary_preserves_absolute_links_and_pinned_versions() -> io::Result<()> {
        type Tree = DurableBPlusTree<u64, Vec<u8>, Postcard>;
        const UNIT: u32 = 257; // intentionally non-power-of-two
        fn check(tree: &Tree) -> io::Result<()> {
            let state = &tree.state;
            let reader = PageReader::<Postcard>::open(&tree.directory, state.arena, state.end)?;
            let mut todo = vec![state.root.clone().unwrap()];
            let mut contained = 0;
            while let Some(link) = todo.pop() {
                let (page, size) = reader.read_sized::<u64, Vec<u8>>(&link)?;
                if let Page::Branch(children) = page {
                    todo.extend(children);
                } else if size <= UNIT as usize {
                    assert!(link.address % u64::from(UNIT) + size as u64 <= u64::from(UNIT));
                    contained += 1;
                }
            }
            assert!(contained > 1);
            Ok(())
        }
        let dir = tempfile::tempdir()?;
        let open = || Tree::open(dir.path(), 1);
        let mut db = open()?
            .with_leaf_boundary(std::num::NonZeroU32::new(UNIT))
            .with_leaf_budget(std::num::NonZeroUsize::new(UNIT as usize).unwrap());
        let mut data: Vec<_> = (0..1024).map(|k| (k, vec![k as u8; 100])).collect();
        db.load_sorted(0, data.clone())?;
        check(&db)?;
        let mut old = db.read_session(CachePolicy::Disabled)?;
        let mut batch = db.begin_write();
        batch.put(17, vec![3; 70000]);
        batch.commit()?;
        check(&db)?;
        assert_eq!(old.range_with_read_ahead(&0, &1023)?, data);
        data[17].1 = vec![3; 70000];
        db.compact(db.generation())?;
        check(&db)?;
        assert_eq!(open()?.range(&0, &1023)?, data);
        assert_eq!(old.get(&17)?, Some(vec![17; 100]));
        Ok(())
    }

    #[test]
    fn fragment_bisection_matches_whole_page_bytes() -> io::Result<()> {
        struct Whole;
        impl SnapshotFormat for Whole {
            fn decode<T: DeserializeOwned>(reader: impl Read) -> io::Result<T> {
                Postcard::decode(reader)
            }
            fn encode<T: Serialize + ?Sized>(writer: impl Write, value: &T) -> io::Result<()> {
                Postcard::encode(writer, value)
            }
        }
        fn image<F: SnapshotFormat>(bytes: usize) -> io::Result<Vec<u8>> {
            let dir = tempfile::tempdir()?;
            let mut db = DurableBPlusTree::<u64, Vec<u8>, F>::open(dir.path(), 1)?;
            let entries = (120..151).map(|k| (k, vec![k as u8; (k as usize * 37) % 257]));
            db.load_sorted_with_leaf_budget(
                0,
                entries,
                std::num::NonZeroUsize::new(bytes).unwrap(),
            )?;
            fs::read(page_path(dir.path(), db.state.arena))
        }
        for limit in [1, 127, 128, 255, 512, 1024, usize::MAX] {
            assert_eq!(image::<Postcard>(limit)?, image::<Whole>(limit)?);
        }
        Ok(())
    }

    #[test]
    fn byte_layout_rewrites_touched_leaves_and_compacts_mixed_versions() -> io::Result<()> {
        type Tree = DurableBPlusTree<u64, Vec<u8>, Postcard>;
        fn oversized(tree: &Tree) -> io::Result<usize> {
            let state = &tree.state;
            let reader = PageReader::<Postcard>::open(&tree.directory, state.arena, state.end)?;
            let mut todo = vec![state.root.clone().unwrap()];
            let mut n = 0;
            while let Some(link) = todo.pop() {
                let (page, size) = reader.read_sized::<u64, Vec<u8>>(&link)?;
                match page {
                    Page::Leaf(rows) => {
                        assert!(!rows.is_empty() && rows.len() <= FANOUT);
                        n += usize::from(size > 256 && rows.len() > 1);
                    }
                    Page::Branch(children) => {
                        assert!(!children.is_empty() && children.len() <= FANOUT);
                        todo.extend(children);
                    }
                }
            }
            Ok(n)
        }
        for predict in [false, true] {
            let dir = tempfile::tempdir()?;
            let open = || Tree::open(dir.path(), 1);
            let target = std::num::NonZeroUsize::new(256).unwrap();
            let mut model: BTreeMap<_, _> = (0..64).map(|k| (k, vec![1; 90])).collect();
            let mut db = open()?;
            db.load_sorted(0, model.clone())?;
            assert_eq!(oversized(&db)?, 4);
            let mut db = if predict {
                db.with_predicted_leaf_budget(target)
            } else {
                db.with_leaf_budget(target)
            };
            let mut batch = db.begin_write();
            batch.put(1, vec![9; 500]);
            batch.remove(2);
            batch.commit()?;
            model.insert(1, vec![9; 500]);
            model.remove(&2);
            assert_eq!(oversized(&db)?, 3);
            let mut tx =
                db.begin_transaction(ConcurrencyControl::VersionHistory, CachePolicy::Disabled)?;
            tx.put(17, vec![3; 100]);
            tx.commit()?;
            model.insert(17, vec![3; 100]);
            assert_eq!(oversized(&db)?, 2);
            db.publish(
                db.generation(),
                [
                    MapChange::Remove { key: 33 },
                    MapChange::Associate {
                        key: 33,
                        value: vec![4; 90],
                    },
                ],
            )?;
            model.insert(33, vec![4; 90]);
            assert_eq!(oversized(&db)?, 1);
            let mut old = db.read_session(CachePolicy::Disabled)?;
            db.compact(db.generation())?;
            assert_eq!(oversized(&db)?, 0);
            let rows = model.into_iter().collect::<Vec<_>>();
            assert_eq!(old.range(&0, &64)?, rows);
            assert_eq!(open()?.range(&0, &64)?, rows);
        }
        Ok(())
    }

    #[test]
    fn two_anchor_slots_recover_the_last_complete_generation() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let mut tree = DurableBPlusTree::<u64, String, Json>::open(directory.path(), 7)?;
        tree.publish(
            0,
            [MapChange::Associate {
                key: 1,
                value: "one".into(),
            }],
        )?;
        tree.publish(
            1,
            [MapChange::Associate {
                key: 2,
                value: "two".into(),
            }],
        )?;
        assert_eq!(tree.generation(), 2);

        let mut anchor = OpenOptions::new()
            .write(true)
            .open(directory.path().join(ANCHOR))?;
        anchor.seek(SeekFrom::Start(0))?;
        anchor.write_all(b"broken!!")?;
        anchor.sync_all()?;

        let recovered = DurableBPlusTree::<u64, String, Json>::open(directory.path(), 7)?;
        assert_eq!(recovered.generation(), 1);
        assert_eq!(recovered.get(&1)?.as_deref(), Some("one"));
        assert_eq!(recovered.get(&2)?, None);
        Ok(())
    }

    #[test]
    fn stale_physical_generation_cannot_publish() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let mut first = DurableBPlusTree::<u64, String, Json>::open(directory.path(), 9)?;
        first.publish(
            0,
            [MapChange::Associate {
                key: 1,
                value: "one".into(),
            }],
        )?;
        let mut stale = DurableBPlusTree::<u64, String, Json>::open(directory.path(), 9)?;
        first.publish(
            1,
            [MapChange::Associate {
                key: 2,
                value: "two".into(),
            }],
        )?;
        let error = stale
            .publish(
                1,
                [MapChange::Associate {
                    key: 3,
                    value: "three".into(),
                }],
            )
            .unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::WouldBlock);
        assert_eq!(stale.generation(), 2);
        Ok(())
    }

    #[test]
    fn unpublished_page_tail_is_discarded_before_the_next_publication() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let mut tree = DurableBPlusTree::<u64, String, Json>::open(directory.path(), 12)?;
        tree.publish(
            0,
            [MapChange::Associate {
                key: 1,
                value: "one".into(),
            }],
        )?;
        let committed_end = tree.state.end;
        let mut pages = OpenOptions::new()
            .append(true)
            .open(page_path(directory.path(), tree.state.arena))?;
        pages.write_all(b"unpublished tail")?;
        pages.sync_all()?;
        drop(pages);

        let mut reopened = DurableBPlusTree::<u64, String, Json>::open(directory.path(), 12)?;
        assert_eq!(reopened.get(&1)?.as_deref(), Some("one"));
        reopened.publish(
            1,
            [MapChange::Associate {
                key: 2,
                value: "two".into(),
            }],
        )?;
        assert!(reopened.state.end > committed_end);
        assert_eq!(reopened.get(&2)?.as_deref(), Some("two"));
        Ok(())
    }

    #[test]
    fn postcard_pages_reopen_without_format_specific_root_logic() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let mut tree = DurableBPlusTree::<u64, String, Postcard>::open(directory.path(), 13)?;
        tree.publish(
            0,
            [MapChange::Associate {
                key: 4,
                value: "four".into(),
            }],
        )?;
        drop(tree);
        let tree = DurableBPlusTree::<u64, String, Postcard>::open(directory.path(), 13)?;
        assert_eq!(tree.get(&4)?.as_deref(), Some("four"));
        Ok(())
    }

    #[test]
    fn durable_pages_match_an_ordered_map_across_splits_and_reopen() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let mut tree = DurableBPlusTree::<u64, String, Json>::open(directory.path(), 10)?;
        let mut expected = BTreeMap::new();
        for step in 0..300_u64 {
            let key = step * 173 % 307;
            let value = format!("value-{step}");
            expected.insert(key, value.clone());
            let generation = tree.generation();
            tree.publish(generation, [MapChange::Associate { key, value }])?;
        }
        for key in (0..307_u64).step_by(4) {
            expected.remove(&key);
            let generation = tree.generation();
            tree.publish(generation, [MapChange::Remove { key }])?;
        }
        drop(tree);

        let tree = DurableBPlusTree::<u64, String, Json>::open(directory.path(), 10)?;
        assert_eq!(tree.len(), expected.len() as u64);
        assert_eq!(
            tree.range(&40, &220)?,
            expected
                .range(40..=220)
                .map(|(key, value)| (*key, value.clone()))
                .collect::<Vec<_>>()
        );
        for key in 0..307 {
            assert_eq!(tree.get(&key)?, expected.get(&key).cloned());
        }
        Ok(())
    }

    #[test]
    fn compaction_rebuilds_only_live_pages_and_keeps_two_recovery_roots() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let mut tree = DurableBPlusTree::<u64, String, Json>::open(directory.path(), 14)?;
        for key in 0..160_u64 {
            let generation = tree.generation();
            tree.publish(
                generation,
                [MapChange::Associate {
                    key,
                    value: format!("initial-{key}"),
                }],
            )?;
        }
        for step in 0..240_u64 {
            let key = step % 80;
            let generation = tree.generation();
            tree.publish(
                generation,
                [MapChange::Associate {
                    key,
                    value: format!("replacement-{step}"),
                }],
            )?;
        }
        for key in (80..160_u64).step_by(2) {
            let generation = tree.generation();
            tree.publish(generation, [MapChange::Remove { key }])?;
        }
        let old_arena = tree.state.arena;
        let expected = tree.range(&0, &u64::MAX)?;
        let bytes_before = fs::metadata(page_path(directory.path(), old_arena))?.len();

        let generation = tree.generation();
        let stats = tree.compact(generation)?;
        assert_eq!(stats.generation, generation + 2);
        assert_eq!(stats.entries, expected.len() as u64);
        assert_eq!(stats.bytes_before, bytes_before);
        assert!(stats.bytes_after < stats.bytes_before);
        assert_eq!(
            stats.reclaimed_bytes,
            stats.bytes_before - stats.bytes_after
        );
        assert!(!page_path(directory.path(), old_arena).try_exists()?);
        assert_eq!(tree.range(&0, &u64::MAX)?, expected);

        let newest_slot = (tree.generation() % 2) * ANCHOR_SLOT_BYTES as u64;
        let mut anchor = OpenOptions::new()
            .write(true)
            .open(directory.path().join(ANCHOR))?;
        anchor.seek(SeekFrom::Start(newest_slot))?;
        anchor.write_all(b"broken!!")?;
        anchor.sync_all()?;
        drop(anchor);

        let recovered = DurableBPlusTree::<u64, String, Json>::open(directory.path(), 14)?;
        assert_eq!(recovered.generation(), stats.generation - 1);
        assert_eq!(recovered.range(&0, &u64::MAX)?, expected);
        Ok(())
    }

    #[test]
    fn durable_system_reopens_the_database_at_root() -> io::Result<()> {
        type NamedCollection = crate::Database<String, i32>;
        type ExampleDatabase = crate::Database<String, NamedCollection>;
        let directory = tempfile::tempdir()?;
        let mut system = DurableDatabaseSystem::<u64, String, String, i32, Json>::create(
            directory.path(),
            11,
            ExampleDatabase::new(),
        )?;
        system.begin(1)?;
        system.change(
            1,
            DatabaseChange::CreateCollection {
                name: "people".into(),
            },
        )?;
        system.change(
            1,
            DatabaseChange::ApplyToCollection {
                name: "people".into(),
                change: MapChange::Associate {
                    key: "alpha".into(),
                    value: 1,
                },
            },
        )?;
        system.commit(1)?;
        drop(system);

        let system =
            DurableDatabaseSystem::<u64, String, String, i32, Json>::open(directory.path(), 11)?;
        let database = system.root()?;
        let people = restrict(&database, One("people".to_owned()))
            .next()
            .map(|(_, collection)| collection)
            .expect("committed collection");
        assert_eq!(
            restrict(people, One("alpha".to_owned())).next(),
            Some(("alpha".to_owned(), &1))
        );
        Ok(())
    }

    #[test]
    fn default_database_strategy_writes_only_changed_paths() -> io::Result<()> {
        type NamedCollection = crate::Database<u64, String>;
        type ExampleDatabase = crate::Database<String, NamedCollection>;
        let directory = tempfile::tempdir()?;
        let mut people = NamedCollection::new();
        for key in 0..256_u64 {
            apply(
                &mut people,
                Associate {
                    key,
                    value: format!("{key:04}-{}", "x".repeat(4096)),
                },
            )?;
        }
        let mut database = ExampleDatabase::new();
        apply(
            &mut database,
            Associate {
                key: "people".to_owned(),
                value: people,
            },
        )?;
        let mut system = DurableDatabaseSystem::<u64, String, u64, String, Json>::create(
            directory.path(),
            21,
            database,
        )?;
        system.begin(1)?;
        let before = arena_bytes(directory.path(), 0)? + arena_bytes(directory.path(), 1)?;
        system.change(
            1,
            DatabaseChange::ApplyToCollection {
                name: "people".to_owned(),
                change: MapChange::Associate {
                    key: 100,
                    value: format!("changed-{}", "y".repeat(4096)),
                },
            },
        )?;
        let after = arena_bytes(directory.path(), 0)? + arena_bytes(directory.path(), 1)?;
        let written = after - before;
        assert!(
            written < 256 * 4096 / 2,
            "one entry update unexpectedly wrote {written} bytes"
        );
        system.commit(1)?;
        drop(system);

        let reopened =
            DurableDatabaseSystem::<u64, String, u64, String, Json>::open(directory.path(), 21)?;
        let root = reopened.root()?;
        let people = restrict(&root, One("people".to_owned()))
            .next()
            .map(|(_, collection)| collection)
            .expect("people collection");
        assert!(
            restrict(people, One(100))
                .next()
                .is_some_and(|(_, value)| value.starts_with("changed-"))
        );
        Ok(())
    }

    #[test]
    fn failed_database_batch_publishes_none_of_its_changes() -> io::Result<()> {
        type NamedCollection = crate::Database<String, i32>;
        type ExampleDatabase = crate::Database<String, NamedCollection>;
        let directory = tempfile::tempdir()?;
        let mut system = DurableDatabaseSystem::<u64, String, String, i32, Json>::create(
            directory.path(),
            22,
            ExampleDatabase::new(),
        )?;
        system.begin(1)?;
        let generation = system.physical_generation();
        let result = system.change_batch(
            1,
            ApplyBatch(vec![
                DatabaseChange::CreateCollection {
                    name: "people".to_owned(),
                },
                DatabaseChange::CreateCollection {
                    name: "people".to_owned(),
                },
            ]),
        );
        assert_eq!(
            result.err().map(|error| error.kind()),
            Some(io::ErrorKind::AlreadyExists)
        );
        assert_eq!(system.physical_generation(), generation);

        system.commit(1)?;
        assert!(
            restrict(&system.root()?, One("people".to_owned()))
                .next()
                .is_none()
        );
        Ok(())
    }

    #[test]
    fn partial_and_whole_value_strategies_are_logically_equivalent() -> io::Result<()> {
        type NamedCollection = crate::Database<String, i32>;
        type ExampleDatabase = crate::Database<String, NamedCollection>;
        let partial_directory = tempfile::tempdir()?;
        let whole_directory = tempfile::tempdir()?;
        let mut partial = DurableDatabaseSystem::<u64, String, String, i32, Json>::create(
            partial_directory.path(),
            31,
            ExampleDatabase::new(),
        )?;
        let mut whole = WholeValueDurableDatabaseSystem::<u64, ExampleDatabase, Json>::create(
            whole_directory.path(),
            32,
            ExampleDatabase::new(),
        )?;
        partial.begin(7)?;
        whole.begin(7)?;
        let partial_generation = partial.physical_generation();
        let whole_generation = whole.physical_generation();
        let batch = || {
            ApplyBatch(vec![
                DatabaseChange::CreateCollection {
                    name: "people".to_owned(),
                },
                DatabaseChange::ApplyToCollection {
                    name: "people".to_owned(),
                    change: MapChange::Associate {
                        key: "alpha".to_owned(),
                        value: 1,
                    },
                },
                DatabaseChange::ApplyToCollection {
                    name: "people".to_owned(),
                    change: MapChange::Associate {
                        key: "beta".to_owned(),
                        value: 2,
                    },
                },
            ])
        };
        partial.change_batch(7, batch())?;
        whole.change_batch(7, batch())?;
        assert_eq!(partial.physical_generation(), partial_generation + 1);
        assert_eq!(whole.physical_generation(), whole_generation + 1);
        partial.commit(7)?;
        whole.commit(7)?;

        let partial_root = partial.root()?;
        let whole_root = whole.root()?;
        let partial_rows = partial_root
            .iter()
            .map(|(name, collection)| {
                (
                    name.clone(),
                    collection
                        .iter()
                        .map(|(key, value)| (key.clone(), *value))
                        .collect::<Vec<_>>(),
                )
            })
            .collect::<Vec<_>>();
        let whole_rows = whole_root
            .iter()
            .map(|(name, collection)| {
                (
                    name.clone(),
                    collection
                        .iter()
                        .map(|(key, value)| (key.clone(), *value))
                        .collect::<Vec<_>>(),
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(partial_rows, whole_rows);
        Ok(())
    }

    #[test]
    fn referenced_database_compaction_preserves_root() -> io::Result<()> {
        type NamedCollection = crate::Database<u64, u64>;
        type ExampleDatabase = crate::Database<String, NamedCollection>;
        let directory = tempfile::tempdir()?;
        let mut system = DurableDatabaseSystem::<u64, String, u64, u64, Json>::create(
            directory.path(),
            41,
            ExampleDatabase::new(),
        )?;
        system.begin(1)?;
        system.change(
            1,
            DatabaseChange::CreateCollection {
                name: "values".to_owned(),
            },
        )?;
        for key in 0..100 {
            system.change(
                1,
                DatabaseChange::ApplyToCollection {
                    name: "values".to_owned(),
                    change: MapChange::Associate {
                        key,
                        value: key * 2,
                    },
                },
            )?;
        }
        system.commit(1)?;
        let generation = system.physical_generation();
        let stats = system.compact()?;
        assert_eq!(stats.generation, generation + 2);
        drop(system);
        let reopened =
            DurableDatabaseSystem::<u64, String, u64, u64, Json>::open(directory.path(), 41)?;
        let root = reopened.root()?;
        let values = restrict(&root, One("values".to_owned()))
            .next()
            .map(|(_, collection)| collection)
            .expect("values collection");
        assert_eq!(restrict(values, One(63)).next(), Some((63, &126)));
        Ok(())
    }
}

#[test]
fn full_branch_routing_matches_partition_at_every_fence() {
    let children: Vec<_> = (1..=16u64)
        .map(|i| Link {
            first: 3 * i,
            address: i,
        })
        .collect();
    for len in 0..=16 {
        let branch = &children[..len];
        for key in (0..=50).chain([u64::MAX]) {
            let expected = branch
                .partition_point(|child| child.first <= key)
                .saturating_sub(1);
            assert_eq!(child_index(branch, &key), expected);
        }
    }
}
