//! One generation covers the selector, allocation cursor and every primary file.

// Safety lints required for this module. A value that comes from outside is
// checked and reported as an error. An exception needs #[expect] with the
// invariant that makes it safe. Tests are not restricted.
#![cfg_attr(
    not(test),
    deny(
        clippy::arithmetic_side_effects,
        clippy::cast_possible_truncation,
        clippy::expect_used,
        clippy::indexing_slicing,
        clippy::unreachable,
        clippy::unwrap_used
    )
)]

use super::{Persistence, RecordStore, StoreOptions, WalFormat, invalid, is_image};
use crate::{ReplicatedBytes, Replication, ReplicationUnit};
use std::{fs, io, path::Path};
use tempfile::TempDir;

// Fixed positions avoid trusting archived paths. Missing optional files use
// a sentinel distinct from a present zero-length log or page file.
const FILES: &[&str] = &[
    "records",
    "format",
    "checkpoint",
    "changes.wal",
    "root",
    "pages",
    "pages.alternate",
    "secondary.saved",
    "secondary.base",
    "records.secondary.saved",
    "store.undo-policy",
];
const MAGIC: &[u8] = b"PCSTORE\x01";

fn capture<F: WalFormat>(store: &RecordStore<F>) -> io::Result<Vec<u8>> {
    store.check_session()?;
    let session = store
        .managed
        .as_ref()
        .ok_or_else(|| invalid("not managed"))?;
    let mut buf = MAGIC.to_vec();
    let image = &session.active.image;
    buf.extend_from_slice(image.as_bytes());
    let dir = session.root.join("images").join(image);
    for path in
        std::iter::once(session.root.join("active")).chain(FILES.iter().map(|name| dir.join(name)))
    {
        match fs::read(path) {
            Ok(data) => {
                buf.extend_from_slice(&(data.len() as u64).to_le_bytes());
                buf.extend(data);
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                buf.extend_from_slice(&u64::MAX.to_le_bytes())
            }
            Err(e) => return Err(e),
        }
    }
    Ok(buf)
}

fn unpack(root: &Path, bytes: &[u8]) -> io::Result<()> {
    let bad = || invalid("invalid managed replica");
    let (id, mut rest) = bytes
        .strip_prefix(MAGIC)
        .and_then(|s| s.split_at_checked(22))
        .ok_or_else(bad)?;
    let image = std::str::from_utf8(id).map_err(|_| bad())?;
    if !is_image(image) {
        return Err(bad());
    }
    let dir = root.join("images").join(image);
    fs::create_dir_all(&dir)?;
    for path in std::iter::once(root.join("active")).chain(FILES.iter().map(|name| dir.join(name)))
    {
        let (length, tail) = rest.split_first_chunk::<8>().ok_or_else(bad)?;
        rest = tail;
        let n = u64::from_le_bytes(*length);
        if n == u64::MAX {
            continue;
        }
        let (file, tail) = rest
            .split_at_checked(usize::try_from(n).map_err(|_| bad())?)
            .ok_or_else(bad)?;
        fs::write(path, file)?;
        rest = tail;
    }
    if !rest.is_empty() {
        return Err(bad());
    }
    Ok(())
}

/// Generation-based replication of a managed store, including migration metadata.
/// The working copy is private. Only a synced replica generation is acknowledged.
pub struct ReplicatedStore<F: WalFormat = crate::Json> {
    db: RecordStore<F>,
    _work: TempDir,
    replicas: ReplicatedBytes,
    failed: bool,
}

fn private(root: &Path) -> io::Result<TempDir> {
    tempfile::Builder::new()
        .prefix(".replica-work-")
        .tempdir_in(root)
}

impl<F: WalFormat> ReplicatedStore<F> {
    pub fn create(
        root: impl AsRef<Path>,
        options: StoreOptions,
        policy: Replication,
    ) -> io::Result<Self> {
        Self::create_with_unit(root, options, policy, ReplicationUnit::Whole)
    }
    /// Select the layout used for the entire managed image and its metadata.
    pub fn create_with_unit(
        root: impl AsRef<Path>,
        options: StoreOptions,
        policy: Replication,
        unit: ReplicationUnit,
    ) -> io::Result<Self> {
        let root = root.as_ref();
        let work = private(root)?;
        let db = RecordStore::create_managed(work.path(), options)?;
        let replicas = ReplicatedBytes::create_with_unit(root, policy, unit, &capture(&db)?)?;
        Ok(Self {
            db,
            _work: work,
            replicas,
            failed: false,
        })
    }
    pub fn open(root: impl AsRef<Path>) -> io::Result<Self> {
        let root = root.as_ref();
        let (replicas, bytes) = ReplicatedBytes::open_with_bytes(root)?;
        let work = private(root)?;
        unpack(work.path(), &bytes)?;
        let db = RecordStore::open_managed(work.path())?;
        Ok(Self {
            db,
            _work: work,
            replicas,
            failed: false,
        })
    }
    /// Automatically plan the next update, checkpoint or migration.
    pub fn enable_adaptive(&mut self, tuning: crate::ReplicationTuning) {
        self.replicas.enable_adaptive(tuning);
    }
    pub fn disable_adaptive(&mut self) {
        self.replicas.disable_adaptive();
    }
    pub fn replication_plan(&self) -> Option<&crate::ReplicationPlan> {
        self.replicas.replication_plan()
    }
    pub fn unit(&self) -> ReplicationUnit {
        self.replicas.unit()
    }
    /// Rebase the current image in the chosen layout and publish it atomically.
    pub fn set_unit(&mut self, unit: ReplicationUnit) -> io::Result<()> {
        self.view()?;
        self.failed = true;
        self.replicas.set_unit(unit)?;
        self.failed = false;
        Ok(())
    }
    pub fn generation(&self) -> u64 {
        self.replicas.generation()
    }
    pub fn policy(&self) -> Replication {
        self.replicas.policy()
    }
    /// Immutable access prevents writes that bypass replication.
    pub fn view(&self) -> io::Result<&RecordStore<F>> {
        if self.failed {
            return Err(io::Error::other(
                "reopen replicated store after failed update",
            ));
        }
        Ok(&self.db)
    }
    fn update<T>(&mut self, f: impl FnOnce(&mut RecordStore<F>) -> io::Result<T>) -> io::Result<T> {
        self.view()?;
        self.failed = true;
        let result = f(&mut self.db)?;
        self.replicas.write(&capture(&self.db)?)?;
        self.failed = false;
        Ok(result)
    }
    pub fn insert(&mut self, text: String) -> io::Result<u64> {
        self.update(|db| db.insert(text))
    }
    pub fn delete(&mut self, id: u64) -> io::Result<bool> {
        if self.view()?.rows()?.source().restrict(id..=id).is_empty() {
            return Ok(false);
        }
        self.update(|db| db.delete(id))
    }
    pub fn migrate(&mut self, target: Persistence) -> io::Result<()> {
        if self.view()?.options().persistence == target {
            return Ok(());
        }
        self.update(|db| db.migrate(target))
    }
    pub fn checkpoint(&mut self) -> io::Result<()> {
        self.update(RecordStore::checkpoint)
    }
    pub fn repair(&mut self) -> io::Result<()> {
        self.view()?;
        self.failed = true;
        self.replicas.repair()?;
        self.failed = false;
        Ok(())
    }
}
