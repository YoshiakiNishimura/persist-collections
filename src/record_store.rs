//! One exclusive, synchronous session for the three file representations.
use crate::{
    AccessPath, Collection, FileSnapshot, Histogram, IdRecord, IdRecords, IndexRecovery,
    IndexedWal, Maintained, Maintenance, QueryPlan, QueryStats, RecordPredicate, Statistics,
    WalFormat, cow_btree::Tree, optimizer, wal,
};
use std::{
    fs::{File, OpenOptions},
    io,
    path::{Path, PathBuf},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Persistence {
    Snapshot,
    Wal,
    CowBTree,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SearchMode {
    Auto,
    FullScan,
    OrderedRange,
    HashLookup,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StatisticsMode {
    None,
    Histogram,
    Exact,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreOptions {
    pub persistence: Persistence,
    pub search: SearchMode,
    pub statistics: StatisticsMode,
    pub maintenance: Maintenance,
    pub recovery: IndexRecovery,
}

impl StoreOptions {
    pub fn new(persistence: Persistence) -> Self {
        Self {
            persistence,
            search: SearchMode::Auto,
            statistics: StatisticsMode::Exact,
            maintenance: Maintenance::Immediate,
            recovery: IndexRecovery::Rebuild,
        }
    }
    /// Check structural compatibility before acquiring a lock or touching disk.
    pub fn validate(&self) -> io::Result<()> {
        if self.recovery == IndexRecovery::WalDelta && self.persistence != Persistence::Wal {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "WalDelta requires WAL persistence",
            ));
        }
        Ok(())
    }
}

pub(crate) struct StoreLock(File);

impl Drop for StoreLock {
    fn drop(&mut self) {
        // A concurrent fork may briefly retain a copy of this descriptor
        // until exec. Release our session explicitly before closing it.
        let _ = self.0.unlock();
    }
}

pub(crate) fn lock(base: &Path, blocking: bool) -> io::Result<StoreLock> {
    let file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(base.with_added_extension("lock"))?;
    if blocking {
        file.lock()?;
    } else {
        file.try_lock()?;
    }
    Ok(StoreLock(file))
}

enum Storage<F: WalFormat> {
    Wal(IndexedWal<F>),
    Direct {
        _lock: StoreLock,
        path: PathBuf,
        rows: Maintained<IdRecords>,
        loaded: bool,
        failed: bool,
        index_error: Option<io::Error>,
    },
}

fn index_path(path: &Path, kind: Persistence) -> PathBuf {
    match kind {
        Persistence::Snapshot => path.with_added_extension("secondary.saved"),
        Persistence::CowBTree => path.join("secondary.saved"),
        Persistence::Wal => unreachable!(),
    }
}

/// Snapshot paths name a file. WAL and COW paths name existing directories.
/// A concurrent session returns WouldBlock. Drop before changing persistence
/// or recovery. All COW rows are read once on open for secondary maintenance.
pub struct RecordStore<F: WalFormat = crate::Json> {
    options: StoreOptions,
    storage: Storage<F>,
    histogram: Option<Histogram>,
}

impl<F: WalFormat> RecordStore<F> {
    pub fn open(path: impl AsRef<Path>, options: StoreOptions) -> io::Result<Self> {
        options.validate()?;
        let path = std::path::absolute(path)?;
        let storage = if options.persistence == Persistence::Wal {
            let mut db = IndexedWal::open_mode(&path, options.recovery, false)?;
            db.set_maintenance(options.maintenance)?;
            Storage::Wal(db)
        } else {
            let (guard, source) = match options.persistence {
                Persistence::Snapshot => {
                    let guard = lock(&path, false)?;
                    let source = FileSnapshot::<F>::new(&path)?
                        .open_value(IdRecords::empty())?
                        .into_inner();
                    (guard, source)
                }
                Persistence::CowBTree => {
                    let guard = lock(&path.join("store"), false)?;
                    let source = Tree::<F>::open(&path, F::CODEC)?.load_records()?;
                    (guard, source)
                }
                Persistence::Wal => unreachable!(),
            };
            let mut loaded = false;
            let mut rows = if options.recovery == IndexRecovery::Saved {
                // Cursor is only a quick rejection. restore also checks the entire relation.
                wal::restore::<F>(
                    index_path(&path, options.persistence),
                    source.next_id(),
                    source,
                    &mut loaded,
                )
            } else {
                Maintained::new(source, options.maintenance)
            };
            rows.set_policy(options.maintenance);
            Storage::Direct {
                _lock: guard,
                path,
                rows,
                loaded,
                failed: false,
                index_error: None,
            }
        };
        let mut store = Self {
            options,
            storage,
            histogram: None,
        };
        store.refresh_statistics()?;
        Ok(store)
    }

    pub fn options(&self) -> StoreOptions {
        self.options
    }
    pub fn loaded_index(&self) -> bool {
        match &self.storage {
            Storage::Wal(db) => db.recovery().loaded_index,
            Storage::Direct { loaded, .. } => *loaded,
        }
    }
    pub fn index_save_error(&self) -> Option<&io::Error> {
        match &self.storage {
            Storage::Wal(db) => db.index_save_error(),
            Storage::Direct { index_error, .. } => index_error.as_ref(),
        }
    }
    fn rows(&self) -> io::Result<&Maintained<IdRecords>> {
        match &self.storage {
            Storage::Wal(db) => db.records(),
            Storage::Direct { failed: true, .. } => {
                Err(io::Error::other("reopen after primary write failure"))
            }
            Storage::Direct { rows, .. } => Ok(rows),
        }
    }
    pub fn set_search(&mut self, search: SearchMode) {
        self.options.search = search;
    }
    pub fn set_statistics(&mut self, mode: StatisticsMode) -> io::Result<()> {
        self.rows()?;
        self.options.statistics = mode;
        self.refresh_statistics()
    }
    /// Histogram estimates are snapshots. Exact statistics follow maintenance.
    pub fn refresh_statistics(&mut self) -> io::Result<()> {
        let rows = self.rows()?;
        self.histogram = (self.options.statistics == StatisticsMode::Histogram)
            .then(|| Histogram::analyze(rows));
        Ok(())
    }
    pub fn set_maintenance(&mut self, mode: Maintenance) -> io::Result<()> {
        self.rows()?;
        match &mut self.storage {
            Storage::Wal(db) => db.set_maintenance(mode)?,
            Storage::Direct { rows, .. } => rows.set_policy(mode),
        }
        self.options.maintenance = mode;
        Ok(())
    }
    pub fn flush_index(&mut self) -> io::Result<()> {
        self.rows()?;
        match &mut self.storage {
            Storage::Wal(db) => db.flush_index()?,
            Storage::Direct { rows, .. } => rows.flush(),
        }
        Ok(())
    }

    /// Actual path, including scan fallback for a dirty or inapplicable hash index.
    pub fn explain<T: AsRef<str>>(&self, p: &RecordPredicate<T>) -> io::Result<QueryPlan> {
        let rows = self.rows()?;
        let estimate = match self.options.statistics {
            StatisticsMode::None => None,
            StatisticsMode::Exact => rows.live_estimate(p),
            StatisticsMode::Histogram => self
                .histogram
                .as_ref()
                .and_then(|h| h.estimate(p, rows.entry_count() as u64)),
        };
        let mut plan = optimizer::plan_for(
            rows,
            p,
            estimate,
            self.options.persistence == Persistence::CowBTree,
        );
        plan.path = match self.options.search {
            SearchMode::Auto => plan.path,
            SearchMode::FullScan => AccessPath::FullScan,
            SearchMode::OrderedRange => AccessPath::OrderedRange,
            SearchMode::HashLookup if plan.hash_candidates.is_some() => AccessPath::HashLookup,
            SearchMode::HashLookup => AccessPath::FullScan,
        };
        Ok(plan)
    }

    /// Stream matches in ID order. Read and callback errors propagate.
    pub fn visit<T: AsRef<str>>(
        &self,
        p: RecordPredicate<T>,
        mut emit: impl FnMut(u64, &str) -> io::Result<()>,
    ) -> io::Result<()> {
        let plan = self.explain(&p)?;
        let rows = self.rows()?;
        if let Storage::Direct { path, .. } = &self.storage
            && self.options.persistence == Persistence::CowBTree
        {
            let tree = Tree::<F>::open(path, F::CODEC)?;
            let mut accept = |id, text: &str| {
                if p.matches(id, text) {
                    emit(id, text)
                } else {
                    Ok(())
                }
            };
            if plan.path == AccessPath::HashLookup {
                let ids = optimizer::lookup_key(&p)
                    .and_then(|t| rows.posting_ids(t))
                    .ok_or_else(|| io::Error::other("missing planned index"))?;
                for &id in ids {
                    let value = tree.get(id)?.ok_or_else(|| {
                        io::Error::new(
                            io::ErrorKind::InvalidData,
                            "indexed ID missing from COW root",
                        )
                    })?;
                    accept(id, &value)?;
                }
                return Ok(());
            }
            let bounds = if plan.path == AccessPath::OrderedRange {
                p.id_bounds()
            } else {
                1..=u64::MAX
            };
            return tree.visit(*bounds.start(), *bounds.end(), accept);
        }
        for (id, row) in crate::restrict(rows, p.using(plan.path)) {
            emit(id, row.text())?;
        }
        Ok(())
    }
    pub fn restrict<T: AsRef<str>>(&self, p: RecordPredicate<T>) -> io::Result<Vec<IdRecord>> {
        let mut out = Vec::new();
        self.visit(p, |id, text| {
            out.push(IdRecord::from_parts(id, text.to_owned()));
            Ok(())
        })?;
        Ok(out)
    }

    fn save_index(&mut self) {
        if self.options.recovery == IndexRecovery::Saved
            && let Storage::Direct {
                path,
                rows,
                index_error,
                ..
            } = &mut self.storage
        {
            *index_error = wal::save_index::<F>(
                index_path(path, self.options.persistence),
                rows.source().next_id(),
                rows,
            )
            .err();
        }
    }

    fn write(&mut self, change: crate::IdChange<String>) -> io::Result<()> {
        let Storage::Direct {
            path, rows, failed, ..
        } = &mut self.storage
        else {
            unreachable!()
        };
        *failed = true;
        if self.options.persistence == Persistence::CowBTree {
            let tree = Tree::<F>::open(&*path, F::CODEC)?;
            let consistent = match &change {
                crate::IdChange::Insert { id, text, .. } => tree.insert(text.clone())? == *id,
                crate::IdChange::Delete { id } => tree.delete(*id)?,
            };
            if !consistent {
                return Err(io::Error::other("COW primary and index diverged; reopen"));
            }
        }
        rows.apply(change)?;
        if self.options.persistence == Persistence::Snapshot {
            FileSnapshot::<F>::new(&*path)?.save_value(rows.source())?;
        }
        *failed = false;
        self.save_index();
        Ok(())
    }
    pub fn insert(&mut self, text: String) -> io::Result<u64> {
        if let Storage::Wal(db) = &mut self.storage {
            return db.insert(text);
        }
        let change = self.rows()?.source().prepare_insert(text)?;
        let crate::IdChange::Insert { id, .. } = change else {
            unreachable!()
        };
        self.write(change)?;
        Ok(id)
    }
    pub fn delete(&mut self, id: u64) -> io::Result<bool> {
        if let Storage::Wal(db) = &mut self.storage {
            return db.delete(id);
        }
        if self.rows()?.at(id).is_none() {
            return Ok(false);
        }
        self.write(crate::IdChange::Delete { id })?;
        Ok(true)
    }
    /// Publish a WAL checkpoint or refresh the saved secondary image.
    /// Snapshot and COW primary writes are already published per update.
    pub fn checkpoint(&mut self) -> io::Result<()> {
        self.rows()?;
        if let Storage::Wal(db) = &mut self.storage {
            return db.checkpoint();
        }
        self.save_index();
        Ok(())
    }
}
