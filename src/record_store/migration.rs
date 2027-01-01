//! A stable lock protects the selector and every private installation.
//! Individual backends continue using their own commit and replay protocols.
#[cfg(unix)]
pub(super) mod replicated;
use super::{Persistence, RecordStore, StoreLock, StoreOptions, Tree, WalFormat, lock};
use crate::{Checked, FileSnapshot, IdRecords, IndexRecovery, Json, wal::Wal};
use crate::{IdRecord, SaveOutcomeUnknown};
use persist_collections_proof_kernel::filesystem::{Files, Op, retire};
use persist_collections_proof_kernel::migration::{self, Outcome, Rows};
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
fn primary_files(kind: Persistence) -> &'static [&'static str] {
    match kind {
        Persistence::Snapshot => &["records"],
        Persistence::Wal => &["format", "checkpoint"],
        Persistence::CowBTree => &["root", "pages"],
    }
}
fn kind_name(kind: Persistence) -> &'static str {
    match kind {
        Persistence::Snapshot => "snapshot",
        Persistence::Wal => "wal",
        Persistence::CowBTree => "cow",
    }
}
struct Scan<'a>(std::slice::Iter<'a, IdRecord>);
impl<'a> Rows for Scan<'a> {
    type Text = &'a str;
    fn next_row(&mut self) -> Option<(u64, Self::Text)> {
        self.0.next().map(|row| (row.id(), row.text()))
    }
    fn equal(a: Self::Text, b: Self::Text) -> bool {
        a == b
    }
}

struct Image<F: WalFormat> {
    db: RecordStore<F>,
    active: Selector,
    temp: tempfile::TempDir,
}

impl<F: WalFormat> Image<F> {
    fn verify(&self, rows: &IdRecords) -> io::Result<()> {
        let copy = self.db.rows()?.source();
        if !migration::matches(
            rows.next_id(),
            copy.next_id(),
            Scan(rows.restrict(..).iter()),
            Scan(copy.restrict(..).iter()),
        ) {
            return Err(invalid("migration verification failed"));
        }
        stage("verified");
        Ok(())
    }
    fn sync(&self, root: &Path) -> io::Result<()> {
        sync(self.temp.path())?;
        sync(&root.join("images"))
    }
}

impl Session {
    // Called only under the stable lock after validating and pinning the
    // selected directory. Cleanup failures do not undo a confirmed switch.
    fn cleanup(&self) -> io::Result<()> {
        for entry in fs::read_dir(self.root.join("images"))? {
            let entry = entry?;
            let name = entry.file_name();
            let Some(name) = name.to_str() else { continue };
            if retire(
                entry.file_type()?.is_dir(),
                is_image(name),
                name == self.active.image,
            ) {
                fs::remove_dir_all(entry.path())?;
            }
        }
        Ok(())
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
        let image = Self::copy_image(&root, options, rows, 0)?;
        image.verify(rows)?;
        image.sync(&root)?;
        let Image {
            db: mut store,
            active,
            temp,
        } = image;
        let _ = temp.keep();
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
        for file in primary_files(kind) {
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
        let _ = session
            .cleanup()
            .and_then(|()| sync(&session.root.join("images")));
        store.managed = Some(session);
        Ok(store)
    }

    fn copy_image(
        root: &Path,
        options: StoreOptions,
        rows: &IdRecords,
        epoch: u64,
    ) -> io::Result<Image<F>> {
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
        Ok(Image {
            db: store,
            active: selector,
            temp,
        })
    }

    /// Switch persistence while retaining this session. WAL-only delta
    /// recovery becomes rebuild when leaving WAL. Reopen on SaveOutcomeUnknown.
    pub fn migrate(&mut self, target: Persistence) -> io::Result<()> {
        self.rows()?;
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
        let mut io = Transfer {
            root: session.root.clone(),
            db: self,
            options,
            epoch,
            image: None,
            selector: None,
            ready: None,
            error: None,
        };
        match migration::run(&mut io) {
            Outcome::Installed => Ok(()),
            Outcome::Aborted => Err(io.error.unwrap()),
            Outcome::Uncertain => Err(io::Error::other(SaveOutcomeUnknown::new(io.error.unwrap()))),
        }
    }
}

// The driver is extracted. This adapter implements one filesystem effect
// at a time. Publication consumes TempDir before rename so Drop can never
// delete an image that might be named by a surviving selector.
struct Transfer<'a, F: WalFormat> {
    root: PathBuf,
    db: &'a mut RecordStore<F>,
    options: StoreOptions,
    epoch: u64,
    image: Option<Image<F>>,
    selector: Option<tempfile::NamedTempFile>,
    ready: Option<(RecordStore<F>, Selector)>,
    error: Option<io::Error>,
}

impl<F: WalFormat> Files for Transfer<'_, F> {
    fn execute(&mut self, command: Op) -> bool {
        #[cfg(all(test, unix))]
        if tests::interrupt_before(command) {
            self.error = Some(io::Error::other("injected before publication"));
            return false;
        }
        match self.primitive(command) {
            Ok(()) => true,
            Err(e) => {
                self.error = Some(e);
                false
            }
        }
    }
}

impl<F: WalFormat> Transfer<'_, F> {
    fn primitive(&mut self, command: Op) -> io::Result<()> {
        match command {
            Op::WriteImage => {
                self.image = Some(RecordStore::copy_image(
                    &self.root,
                    self.options,
                    self.db.rows()?.source(),
                    self.epoch,
                )?);
            }
            Op::VerifyImage => self
                .image
                .as_ref()
                .unwrap()
                .verify(self.db.rows()?.source())?,
            Op::SyncFiles => {
                let image = self.image.as_ref().unwrap();
                for name in primary_files(self.options.persistence) {
                    sync(&image.temp.path().join(name))?;
                }
                stage("files-synced");
            }
            Op::SyncImage => {
                sync(self.image.as_ref().unwrap().temp.path())?;
                stage("image-synced");
            }
            Op::SyncParent => {
                sync(&self.root.join("images"))?;
                stage("parent-synced");
            }
            Op::WriteTemp => {
                self.selector = Some(SelectorFile::write_temp(
                    &self.root,
                    &self.image.as_ref().unwrap().active,
                )?);
                stage("selector-written");
            }
            Op::SyncTemp => {
                self.selector.as_ref().unwrap().as_file().sync_all()?;
                stage("selector-synced");
            }
            Op::Rename => {
                let Image { db, active, temp } = self.image.take().unwrap();
                let _ = temp.keep();
                self.ready = Some((db, active));
                self.selector
                    .take()
                    .unwrap()
                    .persist(self.root.join("active"))
                    .map_err(|e| e.error)?;
                self.db.managed.as_mut().unwrap().uncertain = true;
                stage("published");
            }
            Op::SyncRoot => {
                #[cfg(test)]
                if std::env::var("PC_MIGRATION_STOP").as_deref() == Ok("sync-error") {
                    return Err(io::Error::other("injected directory sync failure"));
                }
                sync(&self.root)?;
                stage("confirmed");
            }
            Op::Activate => {
                let (mut next, active) = self.ready.take().unwrap();
                let mut session = self.db.managed.take().unwrap();
                session.active = active;
                session.uncertain = false;
                next.managed = Some(session);
                *self.db = next;
                stage("activated");
            }
            Op::Remove => {
                #[cfg(all(test, unix))]
                if std::env::var("PC_MIGRATION_STOP").as_deref() == Ok("cleanup-error") {
                    return Err(io::Error::other("injected after activation"));
                }
                self.db.managed.as_ref().unwrap().cleanup()?;
                stage("removed");
            }
            Op::SyncRemoval => {
                sync(&self.root.join("images"))?;
                stage("cleaned");
            }
        }
        Ok(())
    }
}

#[cfg(all(test, unix))]
mod tests;
