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

mod group;
use crate::{Checked, FileSnapshot, JsonSnapshot, SaveOutcomeUnknown, SnapshotFormat};
use crate::{
    Collection, IdChange as Change, IdRecords as Records, Maintained, Maintenance,
    maintenance::Secondary,
};
pub use group::{WalInbox, WalInserts};
use serde::{Deserialize, Serialize};
use std::{
    fs::{File, OpenOptions},
    io::{self, BufReader, Read, Seek, SeekFrom},
    marker::PhantomData,
    path::{Path, PathBuf},
};

const FRAME_MAGIC: &[u8; 4] = b"PCW\x01";
const HEADER_LEN: usize = FRAME_MAGIC.len() + 2 * size_of::<u32>();
const SCRATCH_LIMIT: usize = 512 * 1024;
const MAX_PAYLOAD: usize = 16 * 1024 * 1024;
const LOG: &str = "changes.wal";
const CHECKPOINT: &str = "checkpoint";
const VERSION: u8 = 1;

#[derive(Serialize, Deserialize)]
struct Manifest<T> {
    strategy: T,
    version: u8,
    codec: T,
}

#[derive(Serialize, Deserialize)]
struct Checkpoint<T, C> {
    version: u8,
    codec: C,
    sequence: u64,
    records: T,
}

#[derive(Serialize, Deserialize)]
struct Entry<T> {
    sequence: u64,
    change: Change<T>,
}

/// Low-level CLI adapter. The sidecar lock covers replay and publication.
pub struct Wal<F> {
    _lock: crate::record_store::StoreLock,
    #[cfg(unix)]
    workers: Option<crate::sector::SyncWorkers>,
    directory: PathBuf,
    codec: String,
    initialized: bool,
    sequence: u64,
    log_bytes: u64,
    scratch: Vec<u8>,
    format: PhantomData<fn() -> F>,
}

impl<F: SnapshotFormat> Wal<F> {
    pub fn has_saved_state(&self) -> bool {
        self.sequence != 0 || self.directory.join(CHECKPOINT).is_file()
    }

    pub fn open(directory: &Path, codec: &str) -> io::Result<(Self, Records)> {
        Self::open_with(directory, codec, true, |_, _, rows| rows)
    }

    fn open_with<C: Collection<Change = Change<String>>>(
        directory: &Path,
        codec: &str,
        blocking: bool,
        base: impl FnOnce(&Path, u64, Records) -> C,
    ) -> io::Result<(Self, C)> {
        let directory = std::path::absolute(directory)?;
        let lock = crate::record_store::lock(&directory.join("store"), blocking)?;
        if directory.join("root").try_exists()? {
            return Err(invalid("directory belongs to a B+ tree store"));
        }
        let manifest = JsonSnapshot::new(directory.join("format"))?;
        let initialized = match manifest.read_value::<Manifest<String>>() {
            Ok(stored)
                if stored.strategy == "wal"
                    && stored.version == VERSION
                    && stored.codec == codec =>
            {
                true
            }
            Ok(_) => return Err(invalid("WAL store uses a different format or version")),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {
                if directory.join(CHECKPOINT).symlink_metadata().is_ok()
                    || directory.join(LOG).symlink_metadata().is_ok()
                {
                    return Err(invalid("WAL store is missing its format file"));
                }
                false
            }
            Err(error) => return Err(error),
        };

        #[cfg(unix)]
        crate::sector::recover(&directory, LOG)?;
        let checkpoint = FileSnapshot::<Checked<F>>::new(directory.join(CHECKPOINT))?;
        let (mut sequence, records) = match checkpoint.read_value::<Checkpoint<Records, String>>() {
            Ok(saved) if saved.version == VERSION && saved.codec == codec => {
                (saved.sequence, saved.records)
            }
            Ok(_) => return Err(invalid("WAL checkpoint uses a different format or version")),
            Err(error) if error.kind() == io::ErrorKind::NotFound => (0, Records::empty()),
            Err(error) => return Err(error),
        };

        let mut records = base(&directory, sequence, records);
        let log_bytes = match File::open(directory.join(LOG)) {
            Ok(file) => replay::<F>(BufReader::new(file), &mut sequence, &mut records)?,
            Err(error) if error.kind() == io::ErrorKind::NotFound => 0,
            Err(error) => return Err(error),
        };
        Ok((
            Self {
                _lock: lock,
                #[cfg(unix)]
                workers: None,
                directory,
                codec: codec.into(),
                initialized,
                sequence,
                log_bytes,
                scratch: Vec::new(),
                format: PhantomData,
            },
            records,
        ))
    }

    pub fn commit(mut self, change: Change<&str>) -> io::Result<()> {
        self.append(change)
    }

    fn append(&mut self, change: Change<&str>) -> io::Result<()> {
        let sequence = self
            .sequence
            .checked_add(1)
            .ok_or_else(|| io::Error::other("WAL sequence exhausted"))?;
        let mut frames = std::mem::take(&mut self.scratch);
        Self::push_frame(&mut frames, sequence, change)?;
        self.persist_frames(sequence, frames)
    }

    // Reserve the fixed header and encode directly into the unpublished
    // batch. On any preflight error the caller drops the entire buffer.
    fn push_frame(frames: &mut Vec<u8>, sequence: u64, change: Change<&str>) -> io::Result<()> {
        let start = frames.len();
        let body = start
            .checked_add(HEADER_LEN)
            .ok_or_else(|| io::Error::other("WAL buffer exhausted"))?;
        frames.resize(body, 0);
        Checked::<F>::append_buffered(frames, &Entry { sequence, change })?;
        let size = frames
            .len()
            .checked_sub(body)
            .ok_or_else(|| invalid("missing WAL frame header"))?;
        if size > MAX_PAYLOAD {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "WAL record exceeds 16 MiB",
            ));
        }
        let len = u32::try_from(size).map_err(|_| invalid("WAL frame length overflow"))?;
        let header = frames
            .get_mut(start..body)
            .ok_or_else(|| invalid("missing WAL frame header"))?;
        let (magic, lengths) = header.split_at_mut(FRAME_MAGIC.len());
        let (length, inverse) = lengths.split_at_mut(size_of::<u32>());
        magic.copy_from_slice(FRAME_MAGIC);
        length.copy_from_slice(&len.to_le_bytes());
        inverse.copy_from_slice(&(!len).to_le_bytes());
        Ok(())
    }

    fn persist_frames(&mut self, sequence: u64, mut frames: Vec<u8>) -> io::Result<()> {
        let end = self
            .log_bytes
            .checked_add(
                u64::try_from(frames.len())
                    .map_err(|_| io::Error::other("WAL offset exhausted"))?,
            )
            .ok_or_else(|| io::Error::other("WAL offset exhausted"))?;
        self.initialize()?;
        let mut file = OpenOptions::new()
            .read(cfg!(unix))
            .create(true)
            .write(true)
            .truncate(false)
            .open(self.directory.join(LOG))?;
        #[cfg(unix)]
        let physical = crate::sector::begin_using(
            &file,
            &self.directory,
            LOG,
            self.log_bytes,
            [],
            self.workers.as_mut(),
        )?;
        #[cfg(not(unix))]
        let physical = file.metadata()?.len();
        if physical != self.log_bytes {
            file.set_len(self.log_bytes)?;
            file.sync_all()?;
        }
        file.seek(SeekFrom::Start(self.log_bytes))?;
        let result = (|| {
            crate::byte_writer::exact(&mut file, &frames)?;
            file.sync_all()?;
            // On Unix begin_using already synced the log name and published
            // undo. Only file contents changed since then. Retirement still
            // syncs the directory after its rename, before acknowledgement.
            #[cfg(unix)]
            crate::sector::finish(&self.directory, LOG)?;
            Ok::<_, io::Error>(())
        })();
        result.map_err(|error| io::Error::other(SaveOutcomeUnknown::new(error)))?;
        self.sequence = sequence;
        self.log_bytes = end;
        if frames.capacity() <= SCRATCH_LIMIT {
            frames.clear();
            self.scratch = frames;
        }
        Ok(())
    }

    pub fn checkpoint(mut self, records: &Records) -> io::Result<()> {
        self.publish(records)
    }

    fn publish(&mut self, records: &Records) -> io::Result<()> {
        self.initialize()?;
        FileSnapshot::<Checked<F>>::new(self.directory.join(CHECKPOINT))?.save_value(
            &Checkpoint {
                version: VERSION,
                codec: self.codec.as_str(),
                sequence: self.sequence,
                records,
            },
        )?;

        // Recovery can safely ignore an old log after this checkpoint is published.
        // Retain the log on platforms where the file backend cannot sync the directory.
        #[cfg(unix)]
        match OpenOptions::new()
            .write(true)
            .open(self.directory.join(LOG))
        {
            Ok(file) => {
                file.set_len(0)?;
                file.sync_all()?;
                self.log_bytes = 0;
            }
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(error),
        }
        Ok(())
    }

    fn initialize(&mut self) -> io::Result<()> {
        if !self.initialized {
            JsonSnapshot::new(self.directory.join("format"))?.create_value(&Manifest {
                strategy: "wal",
                version: VERSION,
                codec: self.codec.as_str(),
            })?;
            self.initialized = true;
        }
        Ok(())
    }
}

fn replay<F: SnapshotFormat>(
    mut reader: impl Read,
    sequence: &mut u64,
    records: &mut impl Collection<Change = Change<String>>,
) -> io::Result<u64> {
    let mut previous = None::<u64>;
    let mut bytes = 0u64;
    let mut header = [0; HEADER_LEN];
    while read_complete(&mut reader, &mut header)? {
        let (magic, lengths) = header.split_at(FRAME_MAGIC.len());
        let (length, inverse) = lengths.split_at(size_of::<u32>());
        let malformed = || invalid("invalid WAL frame header");
        let len = u32::from_le_bytes(length.try_into().map_err(|_| malformed())?);
        let inverse = u32::from_le_bytes(inverse.try_into().map_err(|_| malformed())?);
        let size = usize::try_from(len).map_err(|_| malformed())?;
        if magic != FRAME_MAGIC || len != !inverse || len == 0 || size > MAX_PAYLOAD {
            return Err(malformed());
        }
        let mut payload = vec![0; size];
        if !read_complete(&mut reader, &mut payload)? {
            break;
        }
        let entry: Entry<String> = Checked::<F>::decode(payload.as_slice())?;
        if entry.sequence == 0
            || previous.is_some_and(|prior| prior.checked_add(1) != Some(entry.sequence))
        {
            return Err(invalid("invalid WAL sequence"));
        }
        bytes = bytes
            .checked_add(HEADER_LEN as u64)
            .and_then(|n| n.checked_add(u64::from(len)))
            .ok_or_else(|| invalid("WAL offset exhausted"))?;
        if entry.sequence > *sequence {
            if sequence.checked_add(1) != Some(entry.sequence) {
                return Err(invalid("WAL sequence gap after checkpoint"));
            }
            records
                .apply(entry.change)
                .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
            *sequence = entry.sequence;
        }
        previous = Some(entry.sequence);
    }
    Ok(bytes)
}

fn read_complete(reader: &mut impl Read, data: &mut [u8]) -> io::Result<bool> {
    match reader.read_exact(data) {
        Ok(()) => Ok(true),
        Err(error) if error.kind() == io::ErrorKind::UnexpectedEof => Ok(false),
        Err(error) => Err(error),
    }
}

fn invalid(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

pub use persist_collections_proof_kernel::planner::IndexRecovery;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecoveryReport {
    pub loaded_index: bool,
    pub index_deltas: u64,
    pub sequence: u64,
}

pub trait WalFormat: SnapshotFormat {
    const CODEC: &'static str;
}
macro_rules! codec {
    ($ty:ty,$name:literal) => {
        impl WalFormat for $ty {
            const CODEC: &'static str = $name;
        }
        impl WalFormat for Checked<$ty> {
            const CODEC: &'static str = concat!($name, "-crc32");
        }
    };
}
codec!(crate::Json, "json");
#[cfg(feature = "msgpack")]
codec!(crate::MessagePack, "msgpack");
#[cfg(feature = "postcard")]
codec!(crate::Postcard, "postcard");

#[derive(Serialize, Deserialize)]
struct Image<I> {
    version: u8,
    sequence: u64,
    index: I,
}

const INDEX_VERSION: u8 = 1;
const SAVED: &str = "secondary.saved";
const BASE: &str = "secondary.base";

pub(crate) fn restore<F: SnapshotFormat>(
    path: PathBuf,
    sequence: u64,
    records: Records,
    loaded: &mut bool,
) -> Maintained<Records> {
    let image = FileSnapshot::<Checked<F>>::new(path)
        .and_then(|file| file.read_value::<Image<Secondary>>());
    let rows = match image {
        Ok(image) if image.version == INDEX_VERSION && image.sequence == sequence => {
            match Maintained::restore_index(records, image.index) {
                Ok(m) => {
                    *loaded = true;
                    return m;
                }
                Err(rows) => rows,
            }
        }
        _ => records,
    };
    Maintained::new(rows, Maintenance::Immediate)
}

pub(crate) fn save_index<F: SnapshotFormat>(
    path: PathBuf,
    sequence: u64,
    rows: &mut Maintained<Records>,
) -> io::Result<()> {
    rows.flush();
    FileSnapshot::<Checked<F>>::new(path)?.save_value(&Image {
        version: INDEX_VERSION,
        sequence,
        index: rows.secondary(),
    })
}

/// Exclusive WAL session on an existing directory. Drop before reopening.
/// After a primary write error reopen to resolve any uncertain outcome.
pub struct IndexedWal<F: WalFormat = crate::Json> {
    wal: Wal<F>,
    rows: Maintained<Records>,
    policy: IndexRecovery,
    report: RecoveryReport,
    failed: bool,
    index_error: Option<io::Error>,
}

impl<F: WalFormat> IndexedWal<F> {
    pub fn open(directory: impl AsRef<Path>, policy: IndexRecovery) -> io::Result<Self> {
        Self::open_mode(directory.as_ref(), policy, true)
    }

    pub(crate) fn open_mode(
        directory: &Path,
        policy: IndexRecovery,
        blocking: bool,
    ) -> io::Result<Self> {
        let mut loaded = false;
        let mut base = 0;
        let (wal, rows) = match policy {
            IndexRecovery::WalDelta => {
                Wal::<F>::open_with(directory, F::CODEC, blocking, |dir, seq, records| {
                    base = seq;
                    restore::<F>(dir.join(BASE), seq, records, &mut loaded)
                })?
            }
            _ => {
                let (wal, records) =
                    Wal::<F>::open_with(directory, F::CODEC, blocking, |_, _, rows| rows)?;
                base = wal.sequence;
                let rows = if policy == IndexRecovery::Saved {
                    restore::<F>(wal.directory.join(SAVED), base, records, &mut loaded)
                } else {
                    Maintained::new(records, Maintenance::Immediate)
                };
                (wal, rows)
            }
        };
        let report = RecoveryReport {
            loaded_index: loaded,
            index_deltas: wal
                .sequence
                .checked_sub(base)
                .ok_or_else(|| invalid("WAL sequence precedes index base"))?,
            sequence: wal.sequence,
        };
        Ok(Self {
            wal,
            rows,
            policy,
            report,
            failed: false,
            index_error: None,
        })
    }

    /// Opt into reusing up to four local undo sync threads per writer.
    /// Disabling joins them. All replicas still sync before publication.
    #[cfg(unix)]
    pub fn reuse_sync_workers(&mut self, enabled: bool) {
        if enabled {
            self.wal.workers.get_or_insert_default();
        } else {
            self.wal.workers = None;
        }
    }

    /// Report for the initial open, unaffected by subsequent writes.
    pub fn recovery(&self) -> RecoveryReport {
        self.report
    }

    /// A failed optional cache publication never changes a successful commit.
    pub fn index_save_error(&self) -> Option<&io::Error> {
        self.index_error.as_ref()
    }

    pub fn records(&self) -> io::Result<&Maintained<Records>> {
        if self.failed {
            return Err(io::Error::other("reopen after WAL write failure"));
        }
        Ok(&self.rows)
    }

    /// Select maintenance for subsequent writes in this session. Switching
    /// policies flushes pending IDs. Recovery always starts with a clean index.
    pub fn set_maintenance(&mut self, policy: Maintenance) -> io::Result<()> {
        self.records()?;
        self.rows.set_policy(policy);
        Ok(())
    }

    /// Refresh only the in-memory index. No WAL or checkpoint writes.
    pub fn flush_index(&mut self) -> io::Result<()> {
        self.records()?;
        self.rows.flush();
        Ok(())
    }

    fn cache(&mut self, name: &str) {
        // A persisted image never includes an outstanding maintenance queue.
        self.index_error = save_index::<F>(
            self.wal.directory.join(name),
            self.wal.sequence,
            &mut self.rows,
        )
        .err();
    }

    fn commit(&mut self, op: Change<String>) -> io::Result<()> {
        self.records()?;
        let borrowed = match &op {
            Change::Insert { id, text, next_id } => Change::Insert {
                id: *id,
                text: text.as_str(),
                next_id: *next_id,
            },
            Change::Delete { id } => Change::Delete { id: *id },
        };
        self.failed = true;
        self.wal.append(borrowed)?;
        self.rows.apply(op)?;
        self.failed = false;
        if self.policy == IndexRecovery::Saved {
            self.cache(SAVED);
        }
        Ok(())
    }

    pub fn insert(&mut self, text: String) -> io::Result<u64> {
        let op = self.records()?.source().prepare_insert(text)?;
        let Change::Insert { id, .. } = op else {
            return Err(invalid("expected an insertion from prepare_insert"));
        };
        self.commit(op)?;
        Ok(id)
    }

    /// Group independent inserts behind one local WAL durability barrier.
    /// IDs follow input order. The caller collects requests and controls the
    /// wait time. No replication acknowledgement or atomic batch is implied.
    /// After a write failure reopen and reconcile before retrying. A prefix
    /// may have persisted. The group is limited to 16 MiB including headers.
    pub fn insert_group(
        &mut self,
        texts: impl IntoIterator<Item = String>,
    ) -> io::Result<Vec<u64>> {
        self.insert_group_with(texts, std::convert::identity, Iterator::collect)
    }

    // Borrow for encoding and take ownership only after persistence.
    // Both callers transfer exactly the string inspected in preflight.
    fn insert_group_with<T: AsRef<str>, R>(
        &mut self,
        texts: impl IntoIterator<Item = T>,
        take: impl Fn(T) -> String,
        replies: impl FnOnce(std::ops::Range<u64>) -> R,
    ) -> io::Result<R> {
        let mut id = self.records()?.source().next_id();
        let mut sequence = self.wal.sequence;
        let mut frames = std::mem::take(&mut self.wal.scratch);
        let first = id;
        let texts = texts.into_iter();
        // Bound speculative reservation even for an unbounded input.
        let hint = texts.size_hint().0.min(4096);
        let mut pending = Vec::with_capacity(hint);
        for text in texts {
            let next_id = id
                .checked_add(1)
                .ok_or_else(|| io::Error::other("record IDs exhausted"))?;
            sequence = sequence
                .checked_add(1)
                .ok_or_else(|| io::Error::other("WAL sequence exhausted"))?;
            Wal::<F>::push_frame(
                &mut frames,
                sequence,
                Change::Insert {
                    id,
                    text: text.as_ref(),
                    next_id,
                },
            )?;
            if frames.len() > MAX_PAYLOAD {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "WAL group exceeds 16 MiB",
                ));
            }
            // Estimate from the first encoded frame, allowing small ID growth.
            // Reserve only within the retention budget. Uneven records and
            // failed hints fall back to normal Vec growth and size checks.
            if pending.is_empty() && hint > 1 {
                let target = frames
                    .len()
                    .saturating_add(8)
                    .saturating_mul(hint)
                    .min(SCRATCH_LIMIT);
                if frames.capacity() < target {
                    let _ = frames.try_reserve_exact(target.saturating_sub(frames.len()));
                }
            }
            pending.push(text);
            id = next_id;
        }
        // Materialize public IDs before I/O. Queue callers keep the range.
        let ids = replies(first..id);
        if pending.is_empty() {
            self.wal.scratch = frames;
            return Ok(ids);
        }
        self.failed = true;
        self.wal.persist_frames(sequence, frames)?;
        // Preflight checked every successor, including the last one.
        for (id, text) in (first..id).zip(pending) {
            #[expect(
                clippy::arithmetic_side_effects,
                reason = "the exclusive range end is the checked successor of the final ID"
            )]
            let next_id = id + 1;
            self.rows
                .apply(Change::Insert {
                    id,
                    text: take(text),
                    next_id,
                })
                .map_err(|e| io::Error::other(SaveOutcomeUnknown::new(e)))?;
        }
        self.failed = false;
        if self.policy == IndexRecovery::Saved {
            self.cache(SAVED);
        }
        Ok(ids)
    }

    pub fn delete(&mut self, id: u64) -> io::Result<bool> {
        if self.records()?.at(id).is_none() {
            return Ok(false);
        }
        self.commit(Change::Delete { id })?;
        Ok(true)
    }

    pub fn checkpoint(&mut self) -> io::Result<()> {
        self.records()?;
        self.failed = true;
        self.wal.publish(self.rows.source())?;
        self.failed = false;
        match self.policy {
            IndexRecovery::Rebuild => {}
            IndexRecovery::Saved => self.cache(SAVED),
            IndexRecovery::WalDelta => self.cache(BASE),
        }
        Ok(())
    }
}

#[test]
#[ignore = "release CPU measurement without file I/O"]
fn wal_body_latency() -> io::Result<()> {
    for len in [32, 16384] {
        let text = "x".repeat(len);
        let entry = Entry {
            sequence: 7,
            change: Change::Insert {
                id: 7,
                text: text.as_str(),
                next_id: 8,
            },
        };
        let count = if len == 32 { 65536 } else { 2048 };
        let mut reference = Vec::new();
        Checked::<crate::Json>::encode(&mut reference, &entry)?;
        let mut batch = Vec::with_capacity(reference.len() * 16);
        for round in 0..7 {
            for buffered in [round % 2 == 1, round % 2 == 0] {
                let start = std::time::Instant::now();
                for _ in 0..count / 16 {
                    batch.clear();
                    for _ in 0..16 {
                        if buffered {
                            Checked::<crate::Json>::append_buffered(&mut batch, &entry)?;
                        } else {
                            Checked::<crate::Json>::encode(&mut batch, &entry)?;
                        }
                    }
                    std::hint::black_box(&batch);
                }
                let ms = start.elapsed().as_secs_f64() * 1000.;
                assert_eq!(batch, reference.repeat(16));
                println!(
                    "body,{},{len},{count},{ms:.3},{:.0}",
                    if buffered { "new" } else { "old" },
                    f64::from(count) * 1000. / ms
                );
            }
        }
    }
    Ok(())
}

#[test]
fn group_reuses_medium_frame_buffer() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let mut db = IndexedWal::<crate::Json>::open(dir.path(), IndexRecovery::Rebuild)?;
    let text = "x".repeat(16384);
    for _ in 0..2 {
        db.insert_group((0..16).map(|_| text.clone()))?;
        assert!(db.wal.scratch.is_empty());
        assert!((16 * text.len()..=SCRATCH_LIMIT).contains(&db.wal.scratch.capacity()));
    }
    db.insert_group(["a".into(), "b".repeat(SCRATCH_LIMIT)])?;
    assert_eq!(db.wal.scratch.capacity(), 0);
    Ok(())
}
