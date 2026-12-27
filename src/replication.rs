mod optimizer;
pub use optimizer::{ReplicationCost, ReplicationPlan, ReplicationTuning};
mod units;
use crate::record_store::{StoreLock, lock};
use persist_collections_proof_kernel::replica::{self, Barrier, Outcome};
use serde::{Deserialize, Serialize};
use std::{
    fs::{self, File},
    io::{self, Read},
    path::{Path, PathBuf},
};
pub use units::ReplicationUnit;
// A short EOF is a missing vote, even if the prefix is a valid envelope.
fn read_slot(reader: impl Read, size: u64) -> Option<Vec<u8>> {
    let expected = usize::try_from(size).ok()?;
    if expected > isize::MAX as usize {
        return None;
    }
    let mut bytes = Vec::new();
    reader.take(size + 1).read_to_end(&mut bytes).ok()?;
    replica::final_len(bytes.len(), expected).then_some(bytes)
}

fn invalid() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "invalid replica set")
}
/// Strict byte majority for one immutable payload. Missing slots still count.
#[derive(Clone, Copy, Default, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub enum Replication {
    /// Two identical copies out of three. Tolerates one faulty slot.
    #[default]
    Majority3,
    /// Three identical copies out of five. Tolerates two faulty slots.
    Majority5,
}

impl Replication {
    pub fn width(self) -> usize {
        match self {
            Self::Majority3 => 3,
            Self::Majority5 => 5,
        }
    }

    pub fn select(self, slots: &[Option<Vec<u8>>]) -> io::Result<&[u8]> {
        if slots.len() != self.width() {
            return Err(invalid());
        }
        replica::majority(slots, matches!(self, Self::Majority5))
            .and_then(|index| slots.get(index)?.as_deref())
            .ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "no identical majority for replicated payload",
                )
            })
    }
}

// A published name is the commit record. Width is bound to each generation.
#[derive(Clone, Copy)]
struct Generation {
    unit: ReplicationUnit,
    number: u64,
    policy: Replication,
}
impl Generation {
    fn name(self) -> String {
        let mut n = self.number;
        let mut digits = [0u8; 20];
        for digit in &mut digits {
            (n, *digit) = replica::generation_digit(n);
        }
        let mut name = String::with_capacity(28);
        name.push_str("gen-");
        name.extend(digits.into_iter().rev().map(char::from));
        name.push('-');
        name.push(match self.policy {
            Replication::Majority3 => '3',
            Replication::Majority5 => '5',
        });
        name.push_str(self.unit.suffix());
        name
    }
    fn parse(name: &str) -> io::Result<Self> {
        // These are byte offsets. The canonical comparison below also checks the prefix.
        let bytes = name.as_bytes();
        let digits = bytes.get(4..24).ok_or_else(invalid)?;
        let number =
            replica::generation_number(crate::folding::Input(digits.iter().copied()), digits.len())
                .ok_or_else(invalid)?;
        let tail = &bytes[24..];
        let policy = match tail.get(..2) {
            Some(b"-3") => Replication::Majority3,
            Some(b"-5") => Replication::Majority5,
            _ => return Err(invalid()),
        };
        let unit = match &tail[2..] {
            b"" => ReplicationUnit::Whole,
            b"-p" => ReplicationUnit::Page,
            b"-l" => ReplicationUnit::Log,
            b"-d" => ReplicationUnit::Differential,
            _ => return Err(invalid()),
        };
        let generation = Self {
            number,
            policy,
            unit,
        };
        if generation.name() != name {
            return Err(invalid());
        }
        Ok(generation)
    }
}

struct Crc32;
impl replica::PairChecksum for Crc32 {
    fn pair(&self, header: &[u8], body: &[u8]) -> u32 {
        let mut crc = crc32fast::Hasher::new();
        crc.update(header);
        crc.update(body);
        crc.finalize()
    }
}

// A whole generation's name may prefix a different layout at the same
// number. The namespace admits only one layout per generation number.
fn open_envelope<'a>(envelope: &'a [u8], generation: &Generation) -> io::Result<&'a [u8]> {
    let name = generation.name();
    replica::open_sealed(Crc32, envelope, name.as_bytes()).ok_or_else(invalid)
}

/// A scan selected a generation older than the trusted minimum.
/// Downcast the inner error of an InvalidData result from [ReplicatedBytes::open_at_least].
#[derive(Debug)]
pub struct StaleGeneration {
    pub minimum: u64,
    pub found: u64,
}

impl std::fmt::Display for StaleGeneration {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "replica generation {} is below minimum {}",
            self.found, self.minimum
        )
    }
}

impl std::error::Error for StaleGeneration {}

/// Exclusive, generation-based replication of an opaque byte string (e.g. metadata).
/// Use a dedicated existing directory. One write publishes one complete generation.
pub struct ReplicatedBytes {
    _lock: StoreLock,
    #[cfg(target_os = "linux")]
    directory: File,
    root: PathBuf,
    current: Generation,
    failed: bool,
    optimizer: Option<optimizer::Optimizer>,
}

type DirectoryEntry = replica::DirectoryRecord<ReplicationUnit>;

#[derive(Default)]
struct DirectoryPolicy {
    seen: std::collections::BTreeSet<u64>,
    policy: Option<bool>,
}

impl replica::SeenNumbers for DirectoryPolicy {
    fn insert_number(&mut self, number: u64) -> bool {
        self.seen.insert(number)
    }
}

impl DirectoryPolicy {
    fn classify(
        &mut self,
        file_name: &std::ffi::OsStr,
        is_directory: impl FnOnce() -> io::Result<bool>,
    ) -> io::Result<Option<DirectoryEntry>> {
        let name = file_name.to_str().ok_or_else(invalid)?;
        let lock = name == "replicas.lock";
        let stage = name.starts_with(".replica-");
        let directory = !lock && !stage && is_directory()?;
        let gen_info = if directory {
            Generation::parse(name).ok()
        } else {
            None
        };
        let parsed = gen_info.map(|g| (g.number, (g.policy == Replication::Majority5, g.unit)));
        let (policy, result) =
            replica::directory_step(self, self.policy, lock, stage, directory, parsed);
        self.policy = policy;
        result.ok_or_else(invalid)
    }
}

// A terminal error overrides any generation accumulated before it.
fn scan_generations(
    entries: impl Iterator<Item = io::Result<Option<DirectoryEntry>>>,
) -> io::Result<Option<Generation>> {
    replica::try_newest(crate::folding::Input(entries)).map(|latest| {
        latest.map(|(number, (five, unit))| Generation {
            number,
            policy: if five {
                Replication::Majority5
            } else {
                Replication::Majority3
            },
            unit,
        })
    })
}

#[cfg(target_os = "linux")]
fn verify_root(root: &Path, directory: &File, guard: &StoreLock) -> io::Result<()> {
    use rustix::fs::{AtFlags, fstat, lstat, statat};
    let held = fstat(directory)?;
    let named = lstat(root)?;
    let locked = fstat(guard)?;
    let entry = statat(directory, "replicas.lock", AtFlags::SYMLINK_NOFOLLOW)?;
    if !replica::same_object((held.st_dev, held.st_ino), (named.st_dev, named.st_ino))
        || !replica::same_object((locked.st_dev, locked.st_ino), (entry.st_dev, entry.st_ino))
    {
        return Err(invalid());
    }
    Ok(())
}

#[cfg(target_os = "linux")]
fn scan_pinned(directory: &File) -> io::Result<Option<Generation>> {
    use rustix::fs::{AtFlags, Dir, FileType, statat};
    use std::os::unix::ffi::OsStrExt;
    let mut classifier = DirectoryPolicy::default();
    let entries = Dir::read_from(directory)?.filter(
        |entry| !matches!(entry, Ok(item) if replica::navigation_entry(item.file_name().to_bytes())),
    );
    scan_generations(entries.map(|entry| {
        let entry = entry?;
        let name = entry.file_name();
        classifier.classify(std::ffi::OsStr::from_bytes(name.to_bytes()), || {
            let stat = statat(directory, name, AtFlags::SYMLINK_NOFOLLOW)?;
            Ok(FileType::from_raw_mode(stat.st_mode) == FileType::Directory)
        })
    }))
}

impl ReplicatedBytes {
    fn acquire(path: &Path) -> io::Result<(StoreLock, PathBuf, File, Option<Generation>)> {
        let root = fs::canonicalize(path)?;
        let guard = lock(&root.join("replicas"), false)?;
        #[cfg(target_os = "linux")]
        let directory = {
            use rustix::fs::{Mode, OFlags, open};
            File::from(open(
                &root,
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC | OFlags::NOFOLLOW,
                Mode::empty(),
            )?)
        };
        #[cfg(not(target_os = "linux"))]
        let directory = File::open(&root)?;
        #[cfg(target_os = "linux")]
        verify_root(&root, &directory, &guard)?;
        #[cfg(test)]
        if FAIL_PARENT.get() == Some("acquire") {
            FAIL_PARENT.set(None);
            return Err(io::Error::other("injected root sync failure"));
        }
        directory.sync_all()?;
        #[cfg(target_os = "linux")]
        let latest = {
            let latest = scan_pinned(&directory)?;
            verify_root(&root, &directory, &guard)?;
            latest
        };
        #[cfg(not(target_os = "linux"))]
        let latest = {
            let mut classifier = DirectoryPolicy::default();
            scan_generations(fs::read_dir(&root)?.map(|entry| {
                let entry = entry?;
                classifier.classify(&entry.file_name(), || Ok(entry.file_type()?.is_dir()))
            }))?
        };
        Ok((guard, root, directory, latest))
    }
    pub fn create(path: impl AsRef<Path>, policy: Replication, bytes: &[u8]) -> io::Result<Self> {
        Self::create_with_unit(path, policy, ReplicationUnit::Whole, bytes)
    }
    /// Choose the replication layout independently of the copy count.
    pub fn create_with_unit(
        path: impl AsRef<Path>,
        policy: Replication,
        unit: ReplicationUnit,
        bytes: &[u8],
    ) -> io::Result<Self> {
        let (guard, root, _directory, existing) = Self::acquire(path.as_ref())?;
        if existing.is_some() {
            return Err(io::ErrorKind::AlreadyExists.into());
        }
        let mut set = Self {
            _lock: guard,
            #[cfg(target_os = "linux")]
            directory: _directory,
            root,
            current: Generation {
                number: 0,
                policy,
                unit,
            },
            failed: false,
            optimizer: None,
        };
        set.write(bytes)?;
        Ok(set)
    }
    pub fn open(path: impl AsRef<Path>) -> io::Result<Self> {
        Self::open_with_bytes(path.as_ref()).map(|(store, _)| store)
    }
    /// Refuse generations below a positive minimum saved independently for this store.
    /// A stale minimum cannot detect rollback to a generation at or above it.
    /// Zero is invalid. See [StaleGeneration] for a selected but outdated generation.
    pub fn open_at_least(path: impl AsRef<Path>, minimum: u64) -> io::Result<Self> {
        Self::open_checked(path.as_ref(), minimum, u64::MAX).map(|(store, _)| store)
    }
    /// Reopen only at the highest generation consistent with trusted receipts.
    ///
    /// Start from an independently verified exact generation of this store.
    /// Supply one entry per publication attempt in order, including repairs and
    /// layout changes. Use Some(generation) for confirmed publication and None
    /// for an unconfirmed attempt, even if the process crashed before replying.
    /// Serialize receipt capture and reopening with every writer. The caller must
    /// durably retain the complete history. Plausibility checks cannot detect
    /// omitted attempts, forged receipts or a checkpoint from a different store.
    ///
    /// A failed attempt that did not advance the head can prevent reopening.
    /// Do not silently fall back to a weaker minimum after an error.
    pub fn open_with_receipts(
        path: impl AsRef<Path>,
        initial: u64,
        receipts: &[Option<u64>],
    ) -> io::Result<Self> {
        if initial == 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "zero checkpoint",
            ));
        }
        let mut window = (initial, initial);
        for &receipt in receipts {
            if receipt.is_some_and(|head| head <= window.0 || head > window.1.saturating_add(1)) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "inconsistent receipt",
                ));
            }
            window = replica::receipt_window(window, receipt);
        }
        Self::open_checked(path.as_ref(), window.1, window.1).map(|(store, _)| store)
    }
    /// Decode a bounded binary receipt history before accessing the store.
    /// The trust and serialization requirements of [Self::open_with_receipts] apply.
    /// Framing does not authenticate the bytes or bind them to a particular store.
    pub fn open_with_receipt_bytes(
        path: impl AsRef<Path>,
        initial: u64,
        bytes: &[u8],
        max_slots: usize,
    ) -> io::Result<Self> {
        let receipts = crate::receipt_codec::decode(bytes, max_slots)?;
        Self::open_with_receipts(path, initial, &receipts)
    }
    pub(crate) fn open_with_bytes(path: &Path) -> io::Result<(Self, Vec<u8>)> {
        Self::open_checked(path, 1, u64::MAX)
    }
    fn open_checked(path: &Path, minimum: u64, maximum: u64) -> io::Result<(Self, Vec<u8>)> {
        if minimum == 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "generation starts at one",
            ));
        }
        let (guard, root, _directory, current) = Self::acquire(path)?;
        let selected = current.map(|g| (g.number, (g.policy, g.unit)));
        let current = match replica::check_generation(minimum, selected) {
            replica::OpenDecision::Missing => return Err(invalid()),
            replica::OpenDecision::Stale(found) => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    StaleGeneration { minimum, found },
                ));
            }
            replica::OpenDecision::Accepted(number, (policy, unit)) => Generation {
                number,
                policy,
                unit,
            },
        };
        if current.number > maximum {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "generation exceeds receipt window",
            ));
        }
        let store = Self {
            _lock: guard,
            #[cfg(target_os = "linux")]
            directory: _directory,
            root,
            current,
            failed: false,
            optimizer: None,
        };
        let bytes = store.read()?;
        Ok((store, bytes))
    }
    pub fn generation(&self) -> u64 {
        self.current.number
    }
    pub fn policy(&self) -> Replication {
        self.current.policy
    }
    pub fn unit(&self) -> ReplicationUnit {
        self.current.unit
    }
    pub fn read(&self) -> io::Result<Vec<u8>> {
        units::read(self.current, self.envelope()?)
    }
    fn envelope(&self) -> io::Result<units::PinnedEnvelope> {
        if !replica::handle_open(self.failed) {
            return Err(io::Error::other("reopen after uncertain publication"));
        }
        #[cfg(target_os = "linux")]
        let pinned = {
            verify_root(&self.root, &self.directory, &self._lock)?;
            units::PartDirectory::pin_at(&self.directory, self.current.name().as_ref())?
        };
        #[cfg(not(target_os = "linux"))]
        let pinned = units::PartDirectory::pin(&self.root.join(self.current.name()))?;
        // Keep the handles used by the size vote until the bounded reads finish.
        let files: Vec<_> = (0..self.policy().width())
            .map(|i| pinned.manifest(i))
            .collect();
        let sizes: Vec<_> = files.iter().map(|f| f.as_ref().map(|(n, _)| *n)).collect();
        let size = replica::majority_size(&sizes, matches!(self.policy(), Replication::Majority5))
            .ok_or_else(invalid)?;
        let slots: Vec<_> = files
            .into_iter()
            .map(|entry| {
                let (n, file) = entry?;
                if n != size {
                    return None;
                }
                read_slot(file, size)
            })
            .collect();
        let envelope = self.policy().select(&slots)?;
        Ok(units::PinnedEnvelope(
            pinned,
            open_envelope(envelope, &self.current)?.to_vec(),
        ))
    }
    pub fn write(&mut self, bytes: &[u8]) -> io::Result<()> {
        let Some(mut optimizer) = self.optimizer.take() else {
            return self.publish(bytes, self.unit(), false);
        };
        let result = (|| {
            let sample = units::observe(self.current, self.envelope()?, bytes)?;
            let available = optimizer.available(&self.root)?;
            optimizer.install(sample, self.policy().width(), available, |unit| {
                self.publish(bytes, unit, false)
            })
        })();
        self.optimizer = Some(optimizer);
        result
    }
    /// Start a fresh, session-local observation stream on subsequent writes.
    pub fn enable_adaptive(&mut self, tuning: ReplicationTuning) {
        self.optimizer = Some(optimizer::Optimizer::new(self.unit(), tuning));
    }
    pub fn disable_adaptive(&mut self) {
        self.optimizer = None;
    }
    /// The last successfully published plan. Scores are estimates.
    pub fn replication_plan(&self) -> Option<&ReplicationPlan> {
        self.optimizer.as_ref()?.plan.as_ref()
    }
    /// Publish a fresh, independent generation. Reopen discovers its layout.
    pub fn set_unit(&mut self, unit: ReplicationUnit) -> io::Result<()> {
        self.publish(&self.read()?, unit, true)?;
        self.disable_adaptive();
        Ok(())
    }
    fn publish(&mut self, bytes: &[u8], unit: ReplicationUnit, fresh: bool) -> io::Result<()> {
        if !replica::handle_open(self.failed) {
            return Err(io::Error::other("reopen after uncertain publication"));
        }
        let next = Generation {
            number: self.generation().checked_add(1).ok_or_else(invalid)?,
            policy: self.policy(),
            unit,
        };
        #[cfg(target_os = "linux")]
        let parent = {
            verify_root(&self.root, &self.directory, &self._lock)?;
            self.directory.try_clone()?
        };
        #[cfg(not(target_os = "linux"))]
        let parent = File::open(&self.root)?;
        let staging = PublicationStage::create(&self.root, &parent)?;
        let five = matches!(next.policy, Replication::Majority5);
        // Pin before publishing. A failed pin only disables best-effort retirement.
        #[cfg(target_os = "linux")]
        let retiring = (self.generation() != 0)
            .then(|| units::PartDirectory::pin_at(&parent, self.current.name().as_ref()));
        let files = PublicationFiles {
            #[cfg(target_os = "linux")]
            retiring,
            pinned: &staging.pinned,
            db: self,
            next,
            fresh,
            staging: &staging.path,
            bytes,
            name: next.name(),
            manifest: None,
            trailer: [0; 4],
            parent,
            error: None,
        };
        let mut guarded = replica::Latched {
            inner: files,
            state: replica::Latch::Clear,
        };
        let outcome = replica::publish(&mut guarded, five);
        guarded.inner.db.failed = replica::finish_failed(guarded.inner.db.failed, guarded.state);
        let PublicationFiles { error, parent, .. } = guarded.inner;
        #[cfg(test)]
        if matches!(outcome, Outcome::Rejected) {
            cut("rejected");
        }
        staging.finish(&outcome, &parent);
        match outcome {
            Outcome::Published => Ok(()),
            Outcome::Uncertain | Outcome::Rejected => Err(error.unwrap_or_else(invalid)),
        }
    }
    /// Repair lost copies by publishing a fresh generation, never by patching live slots.
    pub fn repair(&mut self) -> io::Result<()> {
        self.publish(&self.read()?, self.unit(), true)
    }
}

struct Slot<'a> {
    dir: &'a units::PartDirectory,
    index: usize,
    file: Option<File>,
    error: Option<io::Error>,
    #[cfg(test)]
    header_left: usize,
}
impl replica::PrivateSlot for Slot<'_> {
    fn create(&mut self) -> bool {
        match self.dir.create_manifest(self.index) {
            Ok(f) => {
                self.file = Some(f);
                true
            }
            Err(e) => {
                self.error = Some(e);
                false
            }
        }
    }
}
impl persist_collections_proof_kernel::writing::Sink for Slot<'_> {
    fn attempt(&mut self, bytes: &[u8]) -> persist_collections_proof_kernel::writing::Attempt {
        let Some(file) = self.file.as_mut() else {
            return persist_collections_proof_kernel::writing::Attempt::Error;
        };
        let result = crate::byte_writer::attempt(file, bytes, &mut self.error);
        #[cfg(test)]
        if let persist_collections_proof_kernel::writing::Attempt::Written(n) = result
            && self.header_left > 0
        {
            self.header_left -= n;
            if self.header_left == 0 {
                cut("partial");
            }
        }
        result
    }
}
impl replica::SlotFile for Slot<'_> {
    fn sync(&mut self) -> bool {
        #[cfg(test)]
        if std::env::var("PC_FAIL_SLOT_SYNC")
            .ok()
            .and_then(|s| s.parse().ok())
            == Some(self.index)
        {
            self.error = Some(io::Error::other("injected slot sync failure"));
            return false;
        }
        match self
            .file
            .as_ref()
            .ok_or_else(invalid)
            .and_then(File::sync_all)
        {
            Ok(()) => true,
            Err(e) => {
                self.error = Some(e);
                false
            }
        }
    }
}

// A TempDir destructor could remove a replacement at the staging path on unwind.
// Leave unfinished stages private and only clean up an explicitly rejected attempt.
struct PublicationStage {
    path: PathBuf,
    pinned: units::PartDirectory,
}

impl PublicationStage {
    #[cfg(target_os = "linux")]
    fn create(_root: &Path, parent: &File) -> io::Result<Self> {
        Self::create_at(parent, || {
            use rustix::rand::{GetRandomFlags, getrandom};
            let mut bytes = [0u8; 16];
            if getrandom(&mut bytes[..], GetRandomFlags::empty())? != bytes.len() {
                return Err(io::Error::other("incomplete stage nonce"));
            }
            Ok(u128::from_le_bytes(bytes))
        })
    }

    #[cfg(target_os = "linux")]
    fn create_at(parent: &File, mut nonce: impl FnMut() -> io::Result<u128>) -> io::Result<Self> {
        use rustix::fs::{Mode, mkdirat};
        for _ in 0..32 {
            let name = format!(".replica-stage-{:032x}", nonce()?);
            match mkdirat(parent, name.as_str(), Mode::RWXU) {
                Err(rustix::io::Errno::EXIST) => continue,
                Err(e) => return Err(e.into()),
                Ok(()) => {
                    let pinned = units::PartDirectory::pin_at(parent, name.as_ref())?;
                    pinned.verify_empty_stage(parent, name.as_ref())?;
                    return Ok(Self {
                        path: name.into(),
                        pinned,
                    });
                }
            }
        }
        Err(io::ErrorKind::AlreadyExists.into())
    }

    #[cfg(not(target_os = "linux"))]
    fn create(root: &Path, _parent: &File) -> io::Result<Self> {
        let path = tempfile::Builder::new()
            .prefix(".replica-stage-")
            .tempdir_in(root)?
            .keep();
        let pinned = units::PartDirectory::pin(&path)?;
        Ok(Self { path, pinned })
    }

    fn finish(self, outcome: &Outcome, _parent: &File) {
        if !matches!(outcome, Outcome::Rejected) {
            return;
        }
        #[cfg(target_os = "linux")]
        if let Some(name) = self.path.file_name() {
            let _ = self.pinned.cleanup_at(_parent, name);
        }
        #[cfg(not(target_os = "linux"))]
        if self.pinned.matches_path(&self.path).unwrap_or(false) {
            let _ = fs::remove_dir_all(self.path);
        }
    }
}

struct PublicationFiles<'a> {
    #[cfg(target_os = "linux")]
    retiring: Option<io::Result<units::PartDirectory>>,
    db: &'a mut ReplicatedBytes,
    next: Generation,
    fresh: bool,
    staging: &'a Path,
    pinned: &'a units::PartDirectory,
    bytes: &'a [u8],
    name: String,
    manifest: Option<Vec<u8>>,
    trailer: [u8; 4],
    parent: File,
    error: Option<io::Error>,
}
use replica::{FailureSite, failure_at};
type BarrierError = replica::BarrierError<io::Error>;

impl replica::Perform for PublicationFiles<'_> {
    fn perform(&mut self, op: Barrier) -> replica::Reply {
        let (reply, error) = replica::decode_failure(self.perform_io(op).err());
        if error.is_some() {
            self.error = error;
        }
        reply
    }
}
#[cfg(test)]
thread_local! {
    static FAIL_PARENT: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
}

fn rename_barrier(run: impl FnOnce() -> io::Result<()>) -> Result<(), BarrierError> {
    #[cfg(test)]
    let run = || {
        if FAIL_PARENT.get() == Some("before-rename") {
            FAIL_PARENT.set(None);
            return Err(io::Error::other("injected rename error"));
        }
        run()?;
        if FAIL_PARENT.get() == Some("after-rename") {
            FAIL_PARENT.set(None);
            return Err(io::Error::other("lost rename acknowledgement"));
        }
        Ok(())
    };
    run().map_err(|e| {
        failure_at(
            FailureSite::Rename,
            io::Error::new(e.kind(), crate::SaveOutcomeUnknown::new(e)),
        )
    })
}

fn parent_barrier<T>(
    site: FailureSite,
    run: impl FnOnce() -> io::Result<T>,
) -> Result<T, BarrierError> {
    #[cfg(test)]
    let run = || {
        let point = match &site {
            FailureSite::VerifyParent => "verify",
            FailureSite::SyncParent => "sync",
            _ => unreachable!(),
        };
        if FAIL_PARENT.get() == Some(point) {
            FAIL_PARENT.set(None);
            return Err(io::Error::other("injected parent failure"));
        }
        run()
    };
    run().map_err(|e| failure_at(site, io::Error::other(crate::SaveOutcomeUnknown::new(e))))
}

impl PublicationFiles<'_> {
    fn perform_io(&mut self, op: Barrier) -> Result<(), BarrierError> {
        match op {
            Barrier::Stage => {
                if self.next.unit != ReplicationUnit::Whole {
                    let prior = if replica::use_prior(
                        self.fresh,
                        self.db.generation(),
                        self.db.unit() == self.next.unit,
                    ) {
                        Some((
                            self.db.current,
                            self.db
                                .envelope()
                                .map_err(|e| failure_at(FailureSite::Stage, e))?,
                        ))
                    } else {
                        None
                    };
                    self.manifest = Some(
                        units::stage(self.pinned, self.next, prior, self.bytes)
                            .map_err(|e| failure_at(FailureSite::Stage, e))?,
                    );
                }
                let body = self.manifest.as_deref().unwrap_or(self.bytes);
                if !replica::fits_envelope(self.name.len(), body.len(), isize::MAX as usize) {
                    return Err(failure_at(FailureSite::Stage, invalid()));
                }
                self.trailer = replica::seal_trailer(&Crc32, self.name.as_bytes(), body);
            }
            Barrier::Slot(i) => {
                let mut slot = Slot {
                    dir: self.pinned,
                    index: i,
                    file: None,
                    error: None,
                    #[cfg(test)]
                    header_left: self.name.len(),
                };
                if !replica::stage_slot(
                    &mut slot,
                    self.name.as_bytes(),
                    self.manifest.as_deref().unwrap_or(self.bytes),
                    &self.trailer,
                ) {
                    return Err(failure_at(
                        FailureSite::Slot,
                        slot.error
                            .unwrap_or_else(|| io::ErrorKind::WriteZero.into()),
                    ));
                }
            }
            Barrier::SyncStage => {
                self.pinned
                    .sync()
                    .map_err(|e| failure_at(FailureSite::SyncStage, e))?;
                #[cfg(test)]
                cut("staged");
            }
            Barrier::Rename => {
                #[cfg(test)]
                if FAIL_PARENT.get() == Some("preflight") {
                    FAIL_PARENT.set(None);
                    return Err(failure_at(FailureSite::Preflight, invalid()));
                }
                #[cfg(target_os = "linux")]
                self.pinned
                    .publish_new(&self.parent, self.staging, &self.name)?;
                #[cfg(not(target_os = "linux"))]
                {
                    let target = self.db.root.join(&self.name);
                    if target
                        .try_exists()
                        .map_err(|e| failure_at(FailureSite::Preflight, e))?
                        || !self
                            .pinned
                            .matches_path(self.staging)
                            .map_err(|e| failure_at(FailureSite::Preflight, e))?
                    {
                        return Err(failure_at(FailureSite::Preflight, invalid()));
                    }
                    rename_barrier(|| fs::rename(self.staging, target))?;
                }
                self.db.failed = true;
                #[cfg(test)]
                cut("renamed");
            }
            Barrier::SyncParent => {
                #[cfg(target_os = "linux")]
                parent_barrier(FailureSite::VerifyParent, || {
                    self.pinned.verify_at(&self.parent, self.name.as_ref())
                })?;
                parent_barrier(FailureSite::SyncParent, || self.parent.sync_all())?;
                #[cfg(test)]
                cut("synced");
            }
            Barrier::Retire => {
                self.db.failed = false;
                let old = std::mem::replace(&mut self.db.current, self.next);
                if old.number != 0 {
                    #[cfg(target_os = "linux")]
                    self.retiring
                        .take()
                        .unwrap_or_else(|| Err(invalid()))
                        .map_err(|e| failure_at(FailureSite::Retire, e))?
                        .retire_at(&self.parent, old.name().as_ref(), self.pinned)
                        .map_err(|e| failure_at(FailureSite::Retire, e))?;
                    #[cfg(not(target_os = "linux"))]
                    fs::remove_dir_all(self.db.root.join(old.name()))
                        .map_err(|e| failure_at(FailureSite::Retire, e))?;
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
fn cut(point: &str) {
    if std::env::var("PC_REPLICA_CUT").as_deref() == Ok(point) {
        std::process::exit(82)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;
    #[cfg(target_os = "linux")]
    #[test]
    fn incomplete_retirement_preserves_new_generation() -> io::Result<()> {
        let root = tempfile::tempdir()?;
        let mut db = ReplicatedBytes::create(root.path(), Replication::Majority3, b"old")?;
        let old = root.path().join(db.current.name());
        fs::create_dir(old.join("nested"))?;
        fs::write(old.join("nested/keep"), b"unrelated")?;
        db.write(b"new")?;
        assert_eq!(fs::read(old.join("nested/keep"))?, b"unrelated");
        assert_eq!(db.read()?, b"new");
        drop(db);
        assert_eq!(ReplicatedBytes::open(root.path())?.read()?, b"new");
        Ok(())
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn retirement_refuses_active_identity_and_replacement() -> io::Result<()> {
        let root = tempfile::tempdir()?;
        let parent = File::open(root.path())?;
        let path = root.path().join("old");
        fs::create_dir(&path)?;
        fs::write(path.join("marker"), b"old")?;
        let pin = |name: &str| units::PartDirectory::pin_at(&parent, name.as_ref());
        let held = pin("old")?;
        assert!(
            held.retire_at(&parent, "old".as_ref(), &pin("old")?)
                .is_err()
        );
        fs::rename(&path, root.path().join("moved"))?;
        fs::create_dir(&path)?;
        fs::write(path.join("marker"), b"other")?;
        assert!(
            held.retire_at(&parent, "old".as_ref(), &pin("old")?)
                .is_err()
        );
        assert_eq!(fs::read(path.join("marker"))?, b"other");
        assert_eq!(fs::read(root.path().join("moved/marker"))?, b"old");
        Ok(())
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn stage_creation_uses_held_root_and_never_adopts_collisions() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().join("root");
        let moved = tmp.path().join("moved");
        fs::create_dir(&root)?;
        let parent = File::open(&root)?;
        fs::rename(&root, &moved)?;
        fs::create_dir(&root)?;
        let old = moved.join(format!(".replica-stage-{:032x}", 1));
        fs::create_dir(&old)?;
        fs::write(old.join("marker"), b"old")?;
        let mut attempts = 0;
        let result = PublicationStage::create_at(&parent, || {
            attempts += 1;
            Ok(1)
        });
        assert!(matches!(result, Err(e) if e.kind() == io::ErrorKind::AlreadyExists));
        assert_eq!(attempts, 32);
        let mut ids = [1, 2].into_iter();
        let stage = PublicationStage::create_at(&parent, || Ok(ids.next().unwrap()))?;
        let created = moved.join(&stage.path);
        assert!(stage.pinned.matches_path(&created)?);
        assert!(fs::read_dir(root)?.next().is_none());
        stage.finish(&Outcome::Rejected, &parent);
        assert!(!created.try_exists()?);
        assert_eq!(fs::read(old.join("marker"))?, b"old");
        Ok(())
    }

    #[test]
    fn stage_cleanup_requires_rejection() -> io::Result<()> {
        let root = tempfile::tempdir()?;
        #[cfg(target_os = "linux")]
        let parent = File::open(root.path())?;
        #[cfg(not(target_os = "linux"))]
        let parent = tempfile::tempfile()?; // unused by the path-based fallback
        for outcome in [Outcome::Published, Outcome::Uncertain, Outcome::Rejected] {
            let stage = PublicationStage::create(root.path(), &parent)?;
            let path = root.path().join(&stage.path);
            stage.finish(&outcome, &parent);
            assert_eq!(path.try_exists()?, !matches!(outcome, Outcome::Rejected));
        }
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn replaced_stage_survives_rejection_and_unwind() -> io::Result<()> {
        let root = tempfile::tempdir()?;
        for unwind in [false, true] {
            let parent = File::open(root.path())?;
            let stage = PublicationStage::create(root.path(), &parent)?;
            let path = root.path().join(&stage.path);
            fs::rename(&path, root.path().join(unwind.to_string()))?;
            fs::create_dir(&path)?;
            fs::write(path.join("marker"), b"replacement")?;
            let result = std::panic::catch_unwind(move || {
                assert!(!unwind, "interrupted publication");
                stage.finish(&Outcome::Rejected, &parent);
            });
            assert_eq!(result.is_err(), unwind);
            assert_eq!(fs::read(path.join("marker"))?, b"replacement");
        }
        Ok(())
    }

    #[test]
    fn generation_format_compatibility() {
        let mut numbers = vec![0, u64::MAX - 1, u64::MAX];
        for power in 0..20 {
            let n = 10u64.pow(power);
            numbers.extend([n - 1, n, n + 1]);
        }
        for number in numbers {
            for policy in [Replication::Majority3, Replication::Majority5] {
                for unit in [
                    ReplicationUnit::Whole,
                    ReplicationUnit::Page,
                    ReplicationUnit::Log,
                    ReplicationUnit::Differential,
                ] {
                    let name = Generation {
                        number,
                        policy,
                        unit,
                    }
                    .name();
                    assert_eq!(
                        name,
                        format!("gen-{number:020}-{}{}", policy.width(), unit.suffix())
                    );
                    assert_eq!(
                        Generation::parse(&name).ok().map(|g| g.number),
                        (number != 0).then_some(number)
                    );
                }
            }
        }
    }

    #[cfg(unix)]
    const FIRST_LAYOUTS: [ReplicationUnit; 4] = [
        ReplicationUnit::Whole,
        ReplicationUnit::Page,
        ReplicationUnit::Log,
        ReplicationUnit::Differential,
    ];

    #[cfg(unix)]
    #[test]
    fn first_create_child() {
        let Some(root) = std::env::var_os("PC_FIRST_CREATE_PATH") else {
            return;
        };
        let index: usize = std::env::var("PC_FIRST_LAYOUT").unwrap().parse().unwrap();
        let policy = if index < 4 {
            Replication::Majority3
        } else {
            Replication::Majority5
        };
        let result =
            ReplicatedBytes::create_with_unit(root, policy, FIRST_LAYOUTS[index % 4], b"first");
        if std::env::var_os("PC_EXPECT_SYNC_ERROR").is_some() {
            assert_eq!(
                result.err().unwrap().to_string(),
                "injected slot sync failure"
            );
            std::process::exit(83);
        }
        result.unwrap();
        panic!("missed first-create cut");
    }

    #[cfg(unix)]
    #[test]
    fn sync_failure_before_cleanup_allows_fresh_retry() -> io::Result<()> {
        for (layout, unit) in FIRST_LAYOUTS.into_iter().cycle().take(8).enumerate() {
            let policy = if layout < 4 {
                Replication::Majority3
            } else {
                Replication::Majority5
            };
            for j in 0..policy.width() {
                let tmp = tempfile::tempdir()?;
                let root = tmp.path();
                let child = Command::new(std::env::current_exe()?)
                    .args(["--exact", "replication::tests::first_create_child"])
                    .env("PC_FIRST_CREATE_PATH", root)
                    .env("PC_FIRST_LAYOUT", layout.to_string())
                    .env("PC_REPLICA_CUT", "rejected")
                    .env("PC_FAIL_SLOT_SYNC", j.to_string())
                    .output()?;
                assert_eq!(
                    child.status.code(),
                    Some(82),
                    "layout {layout} slot {j}: {}",
                    String::from_utf8_lossy(&child.stderr)
                );
                let stage = fs::read_dir(root)?
                    .collect::<io::Result<Vec<_>>>()?
                    .into_iter()
                    .find(|e| {
                        e.file_name()
                            .to_string_lossy()
                            .starts_with(".replica-stage-")
                    })
                    .unwrap()
                    .path();
                let generation = Generation {
                    number: 1,
                    policy,
                    unit,
                };
                assert!(!root.join(generation.name()).exists());
                for i in 0..=j {
                    let bytes = fs::read(stage.join(i.to_string()))?;
                    assert!(open_envelope(&bytes, &generation).is_ok());
                }
                for i in j + 1..policy.width() {
                    assert!(!stage.join(i.to_string()).exists());
                }
                let clean = tempfile::tempdir()?;
                let returned = Command::new(std::env::current_exe()?)
                    .args(["--exact", "replication::tests::first_create_child"])
                    .env("PC_FIRST_CREATE_PATH", clean.path())
                    .env("PC_FIRST_LAYOUT", layout.to_string())
                    .env_remove("PC_REPLICA_CUT")
                    .env("PC_FAIL_SLOT_SYNC", j.to_string())
                    .env("PC_EXPECT_SYNC_ERROR", "1")
                    .output()?;
                assert_eq!(returned.status.code(), Some(83));
                assert!(!clean.path().join(generation.name()).exists());
                let previous = fs::read(stage.join(j.to_string()))?;
                drop(ReplicatedBytes::create_with_unit(
                    root, policy, unit, b"retry",
                )?);
                assert_eq!(fs::read(stage.join(j.to_string()))?, previous);
                assert_eq!(ReplicatedBytes::open(root)?.read()?, b"retry");
            }
        }
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn complete_private_generation_cannot_vote_on_retry() -> io::Result<()> {
        for policy in [Replication::Majority3, Replication::Majority5] {
            for unit in FIRST_LAYOUTS {
                let tmp = tempfile::tempdir()?;
                let root = tmp.path();
                let old = ReplicatedBytes::create_with_unit(root, policy, unit, b"old")?;
                let public = root.join(old.current.name());
                drop(old);
                // Model an abandoned but byte-complete stage with the same generation name.
                let stale = root.join(".replica-stage-abandoned");
                fs::rename(&public, &stale)?;
                let original = fs::read(stale.join("0"))?;
                drop(ReplicatedBytes::create_with_unit(
                    root, policy, unit, b"new",
                )?);
                assert_eq!(fs::read(stale.join("0"))?, original);
                for i in 0..policy.width() / 2 {
                    fs::remove_file(public.join(i.to_string()))?;
                }
                let reopened = ReplicatedBytes::open(root)?;
                assert_eq!(reopened.generation(), 1);
                assert_eq!(reopened.read()?, b"new");
            }
        }
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn first_create_crash_and_retry() -> io::Result<()> {
        for (index, unit) in FIRST_LAYOUTS.into_iter().cycle().take(8).enumerate() {
            let policy = if index < 4 {
                Replication::Majority3
            } else {
                Replication::Majority5
            };
            for point in ["partial", "staged", "renamed", "synced"] {
                let tmp = tempfile::tempdir()?;
                let root = tmp.path();
                let child = Command::new(std::env::current_exe()?)
                    .args(["--exact", "replication::tests::first_create_child"])
                    .env("PC_FIRST_CREATE_PATH", root)
                    .env("PC_FIRST_LAYOUT", index.to_string())
                    .env("PC_REPLICA_CUT", point)
                    .output()?;
                assert_eq!(
                    child.status.code(),
                    Some(82),
                    "{index} {point}: {}",
                    String::from_utf8_lossy(&child.stderr)
                );
                let visible = matches!(point, "renamed" | "synced");
                if !visible {
                    assert!(
                        matches!(ReplicatedBytes::open(root), Err(e) if e.kind() == io::ErrorKind::InvalidData)
                    );
                    drop(ReplicatedBytes::create_with_unit(
                        root, policy, unit, b"retry",
                    )?);
                }
                assert!(
                    matches!(ReplicatedBytes::create(root, policy, b"overwrite"), Err(e) if e.kind() == io::ErrorKind::AlreadyExists)
                );
                let db = ReplicatedBytes::open(root)?;
                assert_eq!(db.generation(), 1);
                assert_eq!(db.policy(), policy);
                assert_eq!(db.unit(), unit);
                assert_eq!(db.read()?, if visible { b"first" } else { b"retry" });
            }
        }
        Ok(())
    }

    #[test]
    fn child() {
        if let Some(root) = std::env::var_os("PC_REPLICA_PATH") {
            let mut db = ReplicatedBytes::open(root).unwrap();
            if std::env::var_os("PC_AUTO_REPLICA").is_some() {
                db.enable_adaptive(ReplicationTuning {
                    staging_limit: Some(18000),
                    ..Default::default()
                });
            }
            db.write(b"new").unwrap();
            panic!("missed crash");
        }
    }
    #[test]
    fn rename_preflight_rejection_allows_retry() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let mut db = ReplicatedBytes::create(tmp.path(), Replication::Majority3, b"old")?;
        FAIL_PARENT.set(Some("preflight"));
        let err = db.write(b"new").unwrap_err();
        assert!(
            !err.get_ref()
                .is_some_and(|e| e.is::<crate::SaveOutcomeUnknown>())
        );
        assert_eq!(db.read()?, b"old");
        for entry in fs::read_dir(tmp.path())? {
            assert!(
                !entry?
                    .file_name()
                    .to_string_lossy()
                    .starts_with(".replica-stage-")
            );
        }
        db.write(b"retry")?;
        assert_eq!(db.read()?, b"retry");
        Ok(())
    }
    #[test]
    fn rename_error_preserves_both_recovery_options() -> io::Result<()> {
        for (point, visible) in [("before-rename", false), ("after-rename", true)] {
            for policy in [Replication::Majority3, Replication::Majority5] {
                let tmp = tempfile::tempdir()?;
                let mut db = ReplicatedBytes::create(tmp.path(), policy, b"old")?;
                let prior = tmp.path().join(db.current.name());
                FAIL_PARENT.set(Some(point));
                let err = db.write(b"new").unwrap_err();
                assert!(err.get_ref().unwrap().is::<crate::SaveOutcomeUnknown>());
                assert!(db.read().is_err());
                assert!(db.write(b"retry").is_err());
                assert!(prior.is_dir());
                let mut stages = 0;
                for entry in fs::read_dir(tmp.path())? {
                    if entry?
                        .file_name()
                        .to_string_lossy()
                        .starts_with(".replica-stage-")
                    {
                        stages += 1;
                    }
                }
                assert_eq!(stages, usize::from(!visible));
                drop(db);
                let mut fresh = ReplicatedBytes::open(tmp.path())?;
                assert_eq!(fresh.generation(), if visible { 2 } else { 1 });
                assert_eq!(fresh.read()?, if visible { b"new" } else { b"old" });
                fresh.write(b"next")?;
                drop(fresh);
                assert_eq!(ReplicatedBytes::open(tmp.path())?.read()?, b"next");
            }
        }
        Ok(())
    }
    #[test]
    #[cfg(target_os = "linux")]
    fn live_handle_rejects_replaced_root_or_lock() -> io::Result<()> {
        for unit in FIRST_LAYOUTS {
            let tmp = tempfile::tempdir()?;
            let root = tmp.path().join("root");
            let moved = tmp.path().join("moved");
            fs::create_dir(&root)?;
            let create = |bytes: &[u8]| {
                ReplicatedBytes::create_with_unit(&root, Replication::Majority3, unit, bytes)
            };
            let mut db = create(b"old")?;
            fs::rename(&root, &moved)?;
            fs::create_dir(&root)?;
            let other = create(b"other")?;
            assert!(db.read().is_err());
            assert!(db.write(b"wrong").is_err());
            assert_eq!(other.read()?, b"other");
            drop(other);
            fs::rename(&root, tmp.path().join("other"))?;
            fs::rename(&moved, &root)?;
            assert_eq!(db.read()?, b"old");
            let lock = root.join("replicas.lock");
            fs::rename(&lock, tmp.path().join("old-lock"))?;
            fs::write(lock, b"")?;
            assert!(db.read().is_err());
            assert!(db.write(b"wrong").is_err());
            drop(db);
            assert_eq!(ReplicatedBytes::open(&root)?.read()?, b"old");
        }
        Ok(())
    }
    #[test]
    #[cfg(target_os = "linux")]
    fn pinned_scan_rejects_links_and_invalid_names() -> io::Result<()> {
        use std::os::unix::{ffi::OsStrExt, fs::symlink};
        let root = tempfile::tempdir()?;
        let dir = File::open(root.path())?;
        let link = root.path().join("gen-00000000000000000001-3");
        symlink(root.path(), &link)?;
        assert!(scan_pinned(&dir).is_err());
        fs::remove_file(link)?;
        for name in [b".hidden".as_slice(), &[0xff]] {
            let path = root.path().join(std::ffi::OsStr::from_bytes(name));
            fs::write(&path, b"")?;
            assert!(scan_pinned(&dir).is_err());
            fs::remove_file(path)?;
        }
        assert!(scan_pinned(&dir)?.is_none());
        Ok(())
    }
    #[test]
    #[cfg(target_os = "linux")]
    fn scan_stays_with_synced_directory_and_rejects_rebinding() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().join("root");
        let moved = tmp.path().join("moved");
        fs::create_dir(&root)?;
        let lock_file = root.join("replicas.lock");
        let guard = lock(&root.join("replicas"), false)?;
        let directory = File::open(&root)?;
        fs::create_dir(root.join("gen-00000000000000000007-3"))?;
        directory.sync_all()?;
        verify_root(&root, &directory, &guard)?;
        fs::rename(&root, &moved)?;
        fs::create_dir(&root)?;
        fs::create_dir(root.join("gen-00000000000000000009-3"))?;
        assert_eq!(scan_pinned(&directory)?.unwrap().number, 7);
        assert!(verify_root(&root, &directory, &guard).is_err());
        verify_root(&moved, &directory, &guard)?;
        fs::rename(moved.join("replicas.lock"), lock_file)?;
        fs::write(moved.join("replicas.lock"), b"replacement")?;
        assert!(verify_root(&moved, &directory, &guard).is_err());
        Ok(())
    }
    #[test]
    fn acquire_sync_and_scan_errors_release_lock_before_retry() -> io::Result<()> {
        for policy in [Replication::Majority3, Replication::Majority5] {
            let tmp = tempfile::tempdir()?;
            let mut db = ReplicatedBytes::create(tmp.path(), policy, b"old")?;
            FAIL_PARENT.set(Some("after-rename"));
            assert!(db.write(b"new").is_err());
            drop(db);
            let invalid_entry = tmp.path().join("unexpected");
            fs::write(&invalid_entry, b"invalid")?;
            for _ in 0..2 {
                FAIL_PARENT.set(Some("acquire"));
                let err = ReplicatedBytes::open(tmp.path()).err().unwrap();
                assert_eq!(err.to_string(), "injected root sync failure");
            }
            assert!(ReplicatedBytes::open(tmp.path()).is_err());
            fs::remove_file(invalid_entry)?;
            for _ in 0..3 {
                let fresh = ReplicatedBytes::open(tmp.path())?;
                assert_eq!(fresh.generation(), 2);
                assert_eq!(fresh.read()?, b"new");
            }
        }
        Ok(())
    }
    #[test]
    fn parent_error_requires_reopen() -> io::Result<()> {
        for point in [
            "sync",
            #[cfg(target_os = "linux")]
            "verify",
        ] {
            for policy in [Replication::Majority3, Replication::Majority5] {
                let tmp = tempfile::tempdir()?;
                let mut db = ReplicatedBytes::create(tmp.path(), policy, b"old")?;
                FAIL_PARENT.set(Some(point));
                let err = db.write(b"new").unwrap_err();
                assert!(err.get_ref().unwrap().is::<crate::SaveOutcomeUnknown>());
                assert!(db.failed);
                assert_eq!(db.generation(), 1);
                assert!(db.read().is_err());
                assert!(db.write(b"retry").is_err());
                assert!(db.repair().is_err());
                assert!(db.set_unit(db.unit()).is_err());
                assert_eq!(db.generation(), 1);
                drop(db);
                let fresh = ReplicatedBytes::open(tmp.path())?;
                assert_eq!(fresh.generation(), 2);
                assert_eq!(fresh.read()?, b"new");
            }
        }
        Ok(())
    }
    #[test]
    fn both_parent_images_after_rename() -> io::Result<()> {
        for policy in [Replication::Majority3, Replication::Majority5] {
            let tmp = tempfile::tempdir()?;
            let root = tmp.path().join("db");
            fs::create_dir(&root)?;
            drop(ReplicatedBytes::create(&root, policy, b"old")?);
            let child = Command::new(std::env::current_exe()?)
                .args(["--exact", "replication::tests::child"])
                .env("PC_REPLICA_PATH", &root)
                .env("PC_REPLICA_CUT", "renamed")
                .output()?;
            assert_eq!(child.status.code(), Some(82));
            let new = ReplicatedBytes::open(&root)?;
            assert_eq!(new.generation(), 2);
            assert_eq!(new.read()?, b"new");
            // Simulate the other parent image on this same staged data.
            let path = root.join(new.current.name());
            drop(new);
            fs::rename(path, tmp.path().join("not-visible"))?;
            let mut old = ReplicatedBytes::open(&root)?;
            assert_eq!(old.generation(), 1);
            assert_eq!(old.read()?, b"old");
            old.write(b"retry")?;
            drop(old);
            let retry = ReplicatedBytes::open(&root)?;
            assert_eq!(retry.generation(), 2);
            assert_eq!(retry.read()?, b"retry");
        }
        Ok(())
    }
    #[test]
    fn crash_during_automatic_switch() -> io::Result<()> {
        for (point, committed) in [
            ("partial", false),
            ("staged", false),
            ("renamed", true),
            ("synced", true),
        ] {
            let tmp = tempfile::tempdir()?;
            let root = tmp.path();
            drop(ReplicatedBytes::create_with_unit(
                root,
                Replication::Majority3,
                ReplicationUnit::Page,
                b"old",
            )?);
            let child = Command::new(std::env::current_exe()?)
                .args(["--exact", "replication::tests::child"])
                .env("PC_REPLICA_PATH", root)
                .env("PC_AUTO_REPLICA", "1")
                .env("PC_REPLICA_CUT", point)
                .output()?;
            assert_eq!(child.status.code(), Some(82));
            let db = ReplicatedBytes::open(root)?;
            assert_eq!(
                db.unit(),
                if committed {
                    ReplicationUnit::Whole
                } else {
                    ReplicationUnit::Page
                }
            );
            assert_eq!(db.read()?, if committed { b"new" } else { b"old" });
        }
        Ok(())
    }
    #[test]
    fn recovery_at_publication_barriers() -> io::Result<()> {
        for unit in [
            ReplicationUnit::Whole,
            ReplicationUnit::Page,
            ReplicationUnit::Log,
            ReplicationUnit::Differential,
        ] {
            for point in ["part", "partial", "staged", "renamed", "synced"] {
                if point == "part" && unit == ReplicationUnit::Whole {
                    continue;
                }
                for reverted in [false, true] {
                    if reverted && point != "renamed" {
                        continue;
                    }
                    let tmp = tempfile::tempdir()?;
                    let root = tmp.path();
                    drop(ReplicatedBytes::create_with_unit(
                        root,
                        Replication::Majority3,
                        unit,
                        b"old",
                    )?);
                    let status = Command::new(std::env::current_exe()?)
                        .args(["--exact", "replication::tests::child"])
                        .env("PC_REPLICA_PATH", root)
                        .env("PC_REPLICA_CUT", point)
                        .output()?;
                    assert_eq!(status.status.code(), Some(82));
                    let next = Generation {
                        number: 2,
                        unit,
                        policy: Replication::Majority3,
                    };
                    if reverted {
                        fs::rename(root.join(next.name()), root.join(".replica-stage-reverted"))?;
                    }
                    let published = matches!(point, "renamed" | "synced") && !reverted;
                    let head = Generation {
                        number: if published { 2 } else { 1 },
                        ..next
                    };
                    fs::remove_file(root.join(head.name()).join("1"))?;
                    let mut db = ReplicatedBytes::open(root)?;
                    assert_eq!(db.read()?, if published { b"new" } else { b"old" });
                    db.repair()?;
                    drop(db);
                    assert_eq!(ReplicatedBytes::open(root)?.generation(), head.number + 1);
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn reject_duplicate_older_generations() {
    for order in [[0, 1, 2], [2, 1, 0], [1, 2, 0]] {
        let root = tempfile::tempdir().unwrap();
        let names = [
            "gen-00000000000000000001-3",
            "gen-00000000000000000001-3-p",
            "gen-00000000000000000002-3",
        ];
        for i in order {
            fs::create_dir(root.path().join(names[i])).unwrap();
        }
        assert!(
            matches!(ReplicatedBytes::acquire(root.path()),Err(e) if e.kind()==io::ErrorKind::InvalidData)
        );
    }
}

#[cfg(test)]
#[test]
fn exact_slot_reads_exclude_short_and_failed_votes() {
    struct Failed;
    impl Read for Failed {
        fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
            Err(io::Error::other("injected failure"))
        }
    }
    assert_eq!(read_slot(&b""[..], 0), Some(vec![]));
    assert_eq!(read_slot(&b"abc"[..], 2), None);
    assert_eq!(read_slot(&b"abc"[..], u64::MAX), None);
    assert_eq!(read_slot((&b"ab"[..]).chain(Failed), 3), None);
    let short = read_slot(&b"ab"[..], 3);
    assert!(short.is_none());
    let good = read_slot(&b"abc"[..], 3);
    let policy = Replication::Majority3;
    assert!(
        policy
            .select(&[short.clone(), short.clone(), good.clone()])
            .is_err()
    );
    assert_eq!(policy.select(&[short, good.clone(), good]).unwrap(), b"abc");
}

#[cfg(test)]
#[test]
fn envelope_generation_boundaries() {
    use ReplicationUnit::{Differential, Log, Page, Whole};
    for number in [1, 9, 10, 999, 1000, u64::MAX] {
        for policy in [Replication::Majority3, Replication::Majority5] {
            for unit in [Whole, Page, Log, Differential] {
                let g = Generation {
                    number,
                    policy,
                    unit,
                };
                let other = Generation {
                    number: number.saturating_sub(1),
                    ..g
                };
                let width = Generation {
                    policy: if policy.width() == 3 {
                        Replication::Majority5
                    } else {
                        Replication::Majority3
                    },
                    ..g
                };
                for body in [&b""[..], b"-p", b"-l{}", b"-d\x00\xff"] {
                    let mut bytes = g.name().into_bytes();
                    bytes.extend_from_slice(body);
                    bytes.extend(crc32fast::hash(&bytes).to_le_bytes());
                    assert_eq!(open_envelope(&bytes, &g).unwrap(), body);
                    assert!(open_envelope(&bytes, &other).is_err());
                    assert!(open_envelope(&bytes, &width).is_err());
                    let whole = Generation { unit: Whole, ..g };
                    assert_eq!(
                        open_envelope(&bytes, &whole).unwrap(),
                        [unit.suffix().as_bytes(), body].concat()
                    );
                    bytes.pop();
                    assert!(open_envelope(&bytes, &g).is_err());
                }
            }
        }
    }
}

#[cfg(test)]
#[test]
fn streamed_envelope_matches_one_shot_checksum() {
    for len in [0, 1, 15, 16, 31, 32, 63, 64, 4095, 4096, 4097] {
        let body: Vec<_> = (0..len).map(|i| i as u8).collect();
        for unit in [ReplicationUnit::Whole, ReplicationUnit::Page] {
            let g = Generation {
                unit,
                number: u64::MAX,
                policy: Replication::Majority5,
            };
            let mut bytes = g.name().into_bytes();
            let mut state = crc32fast::Hasher::new();
            state.update(&bytes);
            state.update(&body);
            bytes.extend_from_slice(&body);
            let sum = state.finalize();
            assert_eq!(sum, crc32fast::hash(&bytes));
            bytes.extend(replica::trailer(sum));
            assert_eq!(open_envelope(&bytes, &g).unwrap(), body);
        }
    }
}

#[cfg(test)]
#[test]
fn legacy_whole_envelope_fixture() {
    // Fixed bytes for the original generation-one Majority3 wire format.
    // The four trailer bytes were calculated independently with zlib.
    let wire = b"gen-00000000000000000001-3legacy\x00\xff\x45\x07\x5c\xdf";
    let g = Generation {
        number: 1,
        policy: Replication::Majority3,
        unit: ReplicationUnit::Whole,
    };
    let body = b"legacy\x00\xff";
    assert_eq!(open_envelope(wire, &g).unwrap(), body);
    let header = g.name();
    let trailer = replica::seal_trailer(&Crc32, header.as_bytes(), body);
    assert_eq!(wire, &[header.as_bytes(), &body[..], &trailer].concat()[..]);
}

#[test]
fn generation_name_boundaries() {
    use ReplicationUnit::*;
    for number in [1, 9, 10, 10_000_000_000_000_000_000, u64::MAX] {
        for policy in [Replication::Majority3, Replication::Majority5] {
            for unit in [Whole, Page, Log, Differential] {
                let name = Generation {
                    number,
                    policy,
                    unit,
                }
                .name();
                let parsed = Generation::parse(&name).unwrap();
                assert_eq!(parsed.number, number);
                assert_eq!(parsed.policy, policy);
                assert_eq!(parsed.unit, unit);
            }
        }
    }
    for bad in [
        "gen-00000000000000000000-3",
        "bad-00000000000000000001-3",
        "gen-00000000000000000001-",
        "gen-0000000000000000000π-3",
        "gen-00000000000000000001-π",
        "gen-18446744073709551616-5",
        "gen-1-3",
        "gen-00000000000000000001-3-p-extra",
        "gen-00000000000000000001-4",
        "gen-00000000000000000001-3-π",
    ] {
        assert!(Generation::parse(bad).is_err());
    }
}

#[test]
fn metadata_error_after_candidate_aborts_scan() {
    let mut classifier = DirectoryPolicy::default();
    let entries = ["gen-00000000000000000001-3", "gen-00000000000000000002-3"]
        .into_iter()
        .enumerate()
        .map(|(i, name)| {
            classifier.classify(name.as_ref(), || {
                if i == 0 {
                    Ok(true)
                } else {
                    Err(io::ErrorKind::PermissionDenied.into())
                }
            })
        })
        .chain(std::iter::once_with(|| panic!("read past metadata error")));
    assert!(
        matches!(scan_generations(entries), Err(e) if e.kind() == io::ErrorKind::PermissionDenied)
    );
}

#[test]
fn scan_discards_winner_and_stops_at_first_error() {
    let admit = |number| Ok(Some((number, (false, ReplicationUnit::Page))));
    let entries = [
        admit(12),
        Ok(None),
        admit(3),
        Err(io::ErrorKind::PermissionDenied.into()),
    ]
    .into_iter()
    .chain(std::iter::once_with(|| panic!("read past directory error")));
    assert!(
        matches!(scan_generations(entries), Err(e) if e.kind() == io::ErrorKind::PermissionDenied)
    );
    let ok = [admit(12), Ok(None), admit(3), admit(18), Ok(None)];
    assert_eq!(
        scan_generations(ok.into_iter()).unwrap().unwrap().number,
        18
    );
    assert!(scan_generations([Ok(None)].into_iter()).unwrap().is_none());
}

#[test]
fn private_names_do_not_query_file_type() {
    let mut state = DirectoryPolicy::default();
    for name in ["replicas.lock", ".replica-stage-test", ".replica-"] {
        assert!(
            state
                .classify(name.as_ref(), || panic!("unexpected metadata read"))
                .unwrap()
                .is_none()
        );
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let bad = std::ffi::OsStr::from_bytes(b".replica-\xff");
        assert!(state.classify(bad, || panic!("invalid encoding")).is_err());
    }
    let name = "gen-00000000000000000001-3";
    let error = state
        .classify(
            name.as_ref(),
            || Err(io::ErrorKind::PermissionDenied.into()),
        )
        .unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::PermissionDenied);
    assert!(state.seen.is_empty());
    assert!(state.policy.is_none());
    assert!(
        state
            .classify(name.as_ref(), || Ok(true))
            .unwrap()
            .is_some()
    );
    assert!(state.classify(name.as_ref(), || Ok(true)).is_err());
}

#[test]
fn classifier_keeps_width_and_records_a_mismatched_number_before_rejection() {
    for policy in [Replication::Majority3, Replication::Majority5] {
        let mut state = DirectoryPolicy::default();
        let first = Generation {
            number: 8,
            policy,
            unit: ReplicationUnit::Log,
        };
        let other = Generation {
            number: 9,
            policy: match policy {
                Replication::Majority3 => Replication::Majority5,
                Replication::Majority5 => Replication::Majority3,
            },
            unit: ReplicationUnit::Page,
        };
        let accepted = state.classify(first.name().as_ref(), || Ok(true)).unwrap();
        let winner = scan_generations([Ok(accepted)].into_iter())
            .unwrap()
            .unwrap();
        assert_eq!(winner.name(), first.name());
        assert!(state.classify(other.name().as_ref(), || Ok(true)).is_err());
        assert_eq!(state.policy, Some(policy == Replication::Majority5));
        assert_eq!(state.seen.into_iter().collect::<Vec<_>>(), [8, 9]);
    }
}

#[test]
fn seen_numbers_match_first_occurrence_across_tree_splits() {
    use replica::SeenNumbers;
    let mut table = DirectoryPolicy::default();
    let mut reference = Vec::new();
    let keys = (0..1024u64).map(|i| (i * 503) % 1024);
    for n in keys
        .clone()
        .chain([u64::MAX, 1 << 63, u64::MAX])
        .chain(keys.rev())
    {
        let first = !reference.contains(&n);
        assert_eq!(table.insert_number(n), first);
        if first {
            reference.push(n);
        }
        assert_eq!(table.seen.len(), reference.len());
    }
    reference.sort_unstable();
    assert_eq!(table.seen.into_iter().collect::<Vec<_>>(), reference);
}

#[test]
fn silent_eof_can_hide_the_latest_generation() {
    for order in [[7, 8], [8, 7]] {
        for k in 0..=order.len() {
            let entries = order
                .into_iter()
                .take(k)
                .map(|n| Ok(Some((n, (false, ReplicationUnit::Page)))));
            let winner = scan_generations(entries).unwrap().map(|g| g.number);
            assert_eq!(winner, order[..k].iter().copied().max());
            assert_eq!(winner == Some(8), order[..k].contains(&8));
        }
    }
}

#[test]
fn checked_reopen_rejects_stale_generation_and_releases_lock() -> io::Result<()> {
    for policy in [Replication::Majority3, Replication::Majority5] {
        let tmp = tempfile::tempdir()?;
        let mut db = ReplicatedBytes::create(tmp.path(), policy, b"same")?;
        db.write(b"same")?;
        let floor = db.generation();
        drop(db);
        let open = |n| ReplicatedBytes::open_at_least(tmp.path(), n);
        assert_eq!(open(0).err().unwrap().kind(), io::ErrorKind::InvalidInput);
        for minimum in [floor + 1, u64::MAX] {
            let e = open(minimum).err().unwrap();
            assert_eq!(e.kind(), io::ErrorKind::InvalidData);
            let stale = e
                .get_ref()
                .unwrap()
                .downcast_ref::<StaleGeneration>()
                .unwrap();
            assert_eq!((stale.minimum, stale.found), (minimum, floor));
        }
        assert_eq!(open(floor)?.read()?, b"same");
        assert_eq!(open(1)?.generation(), floor);
    }
    Ok(())
}

#[test]
fn receipt_reopen_requires_exact_conservative_head() -> io::Result<()> {
    for policy in [Replication::Majority3, Replication::Majority5] {
        let tmp = tempfile::tempdir()?;
        let mut db = ReplicatedBytes::create(tmp.path(), policy, b"first")?;
        db.write(b"second")?;
        db.repair()?;
        drop(db);
        let open = |n, xs: &[Option<u64>]| ReplicatedBytes::open_with_receipts(tmp.path(), n, xs);
        for (n, xs) in [
            (0, vec![]),
            (1, vec![Some(3)]),
            (1, vec![Some(2), Some(2)]),
            (u64::MAX, vec![Some(u64::MAX)]),
        ] {
            assert_eq!(
                open(n, &xs).err().unwrap().kind(),
                io::ErrorKind::InvalidInput
            );
        }
        assert_eq!(
            open(1, &[]).err().unwrap().kind(),
            io::ErrorKind::InvalidData
        );
        assert_eq!(
            open(3, &[None]).err().unwrap().kind(),
            io::ErrorKind::InvalidData
        );
        assert_eq!(open(1, &[None, Some(3)])?.read()?, b"second");
        assert_eq!(open(1, &[None, None])?.generation(), 3);
        assert_eq!(open(3, &[])?.generation(), 3);
        // A crash can strand a reservation before the publication starts.
        assert_eq!(
            open(1, &[None, None, Some(2), None, Some(3)])?.generation(),
            3
        );
        assert!(open(1, &[Some(2), Some(3), None]).is_err());
        assert_eq!(open(1, &[None, Some(2), Some(3)])?.generation(), 3);
        // Losing either or both acknowledgements leaves the reservations intact.
        for first in [None, Some(2)] {
            for second in [None, Some(3)] {
                assert_eq!(open(1, &[first, second])?.read()?, b"second");
            }
        }
        assert_eq!(
            ReplicatedBytes::open_at_least(tmp.path(), 1)?.generation(),
            3
        );
    }
    Ok(())
}

#[test]
fn receipt_bytes_validate_before_access() -> io::Result<()> {
    struct Unreachable;
    impl AsRef<Path> for Unreachable {
        fn as_ref(&self) -> &Path {
            panic!("invalid receipts must not resolve the store path")
        }
    }
    let bytes = crate::receipt_codec::encode(&[Some(2), None]);
    let open = ReplicatedBytes::open_with_receipt_bytes;
    for end in 0..bytes.len() {
        assert!(open(Unreachable, 1, &bytes[..end], 2).is_err());
    }
    assert!(open(Unreachable, 1, &bytes, 1).is_err());
    let tmp = tempfile::tempdir()?;
    let mut db = ReplicatedBytes::create(tmp.path(), Replication::Majority3, b"first")?;
    db.write(b"second")?;
    db.write(b"third")?;
    drop(db);
    let db = ReplicatedBytes::open_with_receipt_bytes(tmp.path(), 1, &bytes, 2)?;
    assert_eq!(db.read()?, b"third");
    Ok(())
}
