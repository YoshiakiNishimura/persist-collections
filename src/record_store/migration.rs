//! A stable lock protects the selector and every private installation.
//! Individual backends continue using their own commit and replay protocols.
use super::{Persistence, RecordStore, StoreLock, StoreOptions, Tree, WalFormat, lock};
use crate::{Checked, FileSnapshot, IdRecords, IndexRecovery, Json, SavePoint, wal::Wal};
use serde::{Deserialize, Serialize};
use std::{
    fs::{self, File},
    io,
    path::{Path, PathBuf},
};

type SelectorFile = FileSnapshot<Checked<Json>>;

#[derive(Serialize, Deserialize)]
struct Selector {
    version: u8,
    codec: String,
    backend: String,
    image: String,
    epoch: u64,
    installed_cursor: u64,
}

pub(super) struct Session {
    _lock: StoreLock,
    root: PathBuf,
    active: Selector,
    uncertain: bool,
}

fn invalid(msg: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg)
}
fn sync(path: &Path) -> io::Result<()> {
    File::open(path)?.sync_all()
}
fn stage(_name: &str) {
    #[cfg(test)]
    if std::env::var("PC_MIGRATION_STOP").as_deref() == Ok(_name) {
        std::process::exit(87);
    }
}

fn acquire(path: &Path) -> io::Result<(PathBuf, StoreLock)> {
    if !cfg!(unix) {
        return Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "migration requires Unix directory sync",
        ));
    }
    let root = fs::canonicalize(path)?;
    let guard = lock(&root.join("migration"), false)?;
    Ok((root, guard))
}
fn is_image(name: &str) -> bool {
    name.strip_prefix("image-")
        .is_some_and(|s| s.len() == 16 && s.bytes().all(|c| c.is_ascii_alphanumeric()))
}
fn data_path(dir: &Path, kind: Persistence) -> PathBuf {
    match kind {
        Persistence::Snapshot => dir.join("records"),
        _ => dir.into(),
    }
}
fn kind_name(kind: Persistence) -> &'static str {
    match kind {
        Persistence::Snapshot => "snapshot",
        Persistence::Wal => "wal",
        Persistence::CowBTree => "cow",
    }
}
fn same(a: &IdRecords, b: &IdRecords) -> bool {
    let rows = |s: &IdRecords| s.restrict(..).len();
    a.next_id() == b.next_id()
        && rows(a) == rows(b)
        && a.restrict(..)
            .iter()
            .zip(b.restrict(..))
            .all(|(x, y)| x.id() == y.id() && x.text() == y.text())
}

impl Session {
    // Called only under the stable lock after validating and pinning the
    // selected directory. Cleanup failures do not undo a confirmed switch.
    fn cleanup(&self) {
        let images = self.root.join("images");
        let Ok(entries) = fs::read_dir(&images) else {
            return;
        };
        for entry in entries.flatten() {
            let name = entry.file_name();
            if name
                .to_str()
                .is_some_and(|n| is_image(n) && n != self.active.image)
                && entry.file_type().is_ok_and(|t| t.is_dir())
            {
                let _ = fs::remove_dir_all(entry.path());
            }
        }
    }
}

impl<F: WalFormat> RecordStore<F> {
    pub(super) fn check_session(&self) -> io::Result<()> {
        if self.managed.as_ref().is_some_and(|s| s.uncertain) {
            return Err(io::Error::other(
                "migration outcome unknown; reopen the managed store",
            ));
        }
        Ok(())
    }

    /// Create in an existing empty, dedicated directory on a local Unix filesystem.
    pub fn create_managed(root: impl AsRef<Path>, options: StoreOptions) -> io::Result<Self> {
        Self::initialize_managed(root.as_ref(), options, &IdRecords::empty())
    }
    /// Import a locked existing store into a new managed root. The original
    /// remains an independent copy. Use the new root for subsequent opens.
    pub fn into_managed(self, root: impl AsRef<Path>) -> io::Result<Self> {
        Self::initialize_managed(root.as_ref(), self.options, self.rows()?.source())
    }
    fn initialize_managed(
        path: &Path,
        options: StoreOptions,
        rows: &IdRecords,
    ) -> io::Result<Self> {
        options.validate()?;
        let (root, guard) = acquire(path)?;
        for entry in fs::read_dir(&root)? {
            if entry?.file_name() != "migration.lock" {
                return Err(io::Error::new(
                    io::ErrorKind::AlreadyExists,
                    "managed root must be empty",
                ));
            }
        }
        fs::create_dir(root.join("images"))?;
        sync(&root)?;
        let (mut store, active) = Self::stage_image(&root, options, rows, 0)?;
        SelectorFile::new(root.join("active"))?.create_value(&active)?;
        store.managed = Some(Session {
            _lock: guard,
            root,
            active,
            uncertain: false,
        });
        Ok(store)
    }

    /// Read the durable selector. Search and maintenance use their defaults.
    pub fn open_managed(path: impl AsRef<Path>) -> io::Result<Self> {
        let (root, guard) = acquire(path.as_ref())?;
        let selector = root.join("active");
        if !fs::symlink_metadata(&selector)?.is_file() {
            return Err(invalid("invalid selector file"));
        }
        let active: Selector = SelectorFile::new(selector)?.read_value()?;
        if active.version != 1 || active.codec != F::CODEC || !is_image(&active.image) {
            return Err(invalid("unsupported or invalid migration selector"));
        }
        let kind = match active.backend.as_str() {
            "snapshot" => Persistence::Snapshot,
            "wal" => Persistence::Wal,
            "cow" => Persistence::CowBTree,
            _ => return Err(invalid("unknown migration backend")),
        };
        let images = root.join("images");
        let dir = images.join(&active.image);
        for path in [&images, &dir] {
            if !fs::symlink_metadata(path)?.is_dir() {
                return Err(invalid("invalid managed directory"));
            }
        }
        // A selected backend is never an uninitialized store.
        let required: &[&str] = match kind {
            Persistence::Snapshot => &["records"],
            Persistence::Wal => &["format", "checkpoint"],
            Persistence::CowBTree => &["root", "pages"],
        };
        for file in required {
            if !fs::symlink_metadata(dir.join(file))?.is_file() {
                return Err(invalid("missing primary image"));
            }
        }
        let mut store = Self::open(data_path(&dir, kind), StoreOptions::new(kind))?;
        if store.rows()?.source().next_id() < active.installed_cursor {
            return Err(invalid("allocation cursor regressed"));
        }
        stage("reopened");
        sync(&root)?;
        stage("pinned");
        let session = Session {
            _lock: guard,
            root,
            active,
            uncertain: false,
        };
        session.cleanup();
        store.managed = Some(session);
        Ok(store)
    }

    fn stage_image(
        root: &Path,
        options: StoreOptions,
        rows: &IdRecords,
        epoch: u64,
    ) -> io::Result<(Self, Selector)> {
        let images = root.join("images");
        let temp = tempfile::Builder::new()
            .prefix("image-")
            .rand_bytes(16)
            .tempdir_in(&images)?;
        let dir = temp.path();
        let kind = options.persistence;
        let data = data_path(dir, kind);
        stage("allocated");
        match kind {
            Persistence::Snapshot => FileSnapshot::<F>::new(&data)?.create_value(rows)?,
            Persistence::Wal => Wal::<F>::open(dir, F::CODEC)?.0.checkpoint(rows)?,
            Persistence::CowBTree => Tree::<F>::open_locked(dir, F::CODEC)?.import(rows)?,
        }
        #[cfg(all(test, unix))]
        tests::inject_copy_fault(&data, kind)?;
        stage("copied");
        let store = Self::open(&data, options)?;
        if !same(rows, store.rows()?.source()) {
            return Err(invalid("migration verification failed"));
        }
        stage("verified");
        sync(dir)?;
        sync(&images)?;
        let image = dir.file_name().unwrap().to_string_lossy().into_owned();
        if !is_image(&image) {
            return Err(invalid("invalid staging name"));
        }
        let selector = Selector {
            version: 1,
            codec: F::CODEC.into(),
            backend: kind_name(kind).into(),
            image,
            epoch,
            installed_cursor: rows.next_id(),
        };
        // The selector may become visible even if publication returns an error.
        let _ = temp.keep();
        Ok((store, selector))
    }

    /// Switch persistence while retaining this session. WAL-only delta
    /// recovery becomes rebuild when leaving WAL. Reopen on SaveOutcomeUnknown.
    pub fn migrate(&mut self, target: Persistence) -> io::Result<()> {
        let rows = self.rows()?.source();
        let session = self
            .managed
            .as_ref()
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "use into_managed first"))?;
        if self.options.persistence == target {
            return Ok(());
        }
        let mut options = self.options;
        options.persistence = target;
        if options.recovery == IndexRecovery::WalDelta {
            options.recovery = IndexRecovery::Rebuild;
        }
        let epoch = session
            .active
            .epoch
            .checked_add(1)
            .ok_or_else(|| invalid("migration epoch exhausted"))?;
        let selector = SelectorFile::new(session.root.join("active"))?;
        let (mut next, active) = Self::stage_image(&session.root, options, rows, epoch)?;
        let session = self.managed.as_mut().unwrap();
        selector.write_with(&active, true, |point| {
            match point {
                SavePoint::Written => stage("selector-written"),
                SavePoint::FileSynced => stage("selector-synced"),
                SavePoint::Published => {
                    session.uncertain = true;
                    stage("published");
                    #[cfg(test)]
                    if std::env::var("PC_MIGRATION_STOP").as_deref() == Ok("sync-error") {
                        return Err(io::Error::other("injected directory sync failure"));
                    }
                }
            }
            Ok(())
        })?;
        stage("confirmed");
        session.active = active;
        session.uncertain = false;
        next.managed = self.managed.take();
        *self = next;
        self.managed.as_ref().unwrap().cleanup();
        stage("cleaned");
        Ok(())
    }
}

#[cfg(all(test, unix))]
mod tests;
