//! Publish and retire whole sets. Individual copies are never deleted
//! while their directory can still be selected by recovery.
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

use super::{Checked, File, FileSnapshot, Json, Path, Undo, fs, invalid, io};
#[cfg(test)]
use crate::SnapshotFormat;

use std::io::{Read, Write};

/// Compatibility name for the undo journal policy.
pub type UndoStrategy = crate::Replication;

impl UndoStrategy {
    /// Select the undo journal policy for future updates. Close the store first.
    /// An active recovery always uses the width published with its journal.
    pub fn configure(self, directory: impl AsRef<Path>) -> io::Result<()> {
        let dir = directory.as_ref();
        let _guard = crate::record_store::lock(&dir.join("store"), false)?;
        FileSnapshot::<Checked<Json>>::new(dir.join("store.undo-policy"))?.save_value(&self)
    }

    fn load(dir: &Path) -> io::Result<Self> {
        let path = dir.join("store.undo-policy");
        match fs::symlink_metadata(&path) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(Self::default()),
            Ok(m) if m.is_file() => FileSnapshot::<Checked<Json>>::new(path)?.read_value(),
            Err(e) => Err(e),
            _ => Err(invalid()),
        }
    }
}

use std::sync::mpsc::{Sender, channel};

type Job = (File, Sender<io::Result<()>>);

struct Worker {
    jobs: Option<Sender<Job>>,
    thread: Option<std::thread::JoinHandle<()>>,
}

impl Worker {
    fn start(sync: fn(&File) -> io::Result<()>) -> io::Result<Self> {
        let (jobs, incoming) = channel::<Job>();
        let thread = std::thread::Builder::new().spawn(move || {
            for (file, done) in incoming {
                let result = sync(&file);
                drop(file);
                let _ = done.send(result);
            }
        })?;
        Ok(Self {
            jobs: Some(jobs),
            thread: Some(thread),
        })
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        self.jobs.take();
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

#[derive(Default)]
pub(crate) struct SyncWorkers(Vec<Worker>);

impl SyncWorkers {
    // A fresh response channel isolates each submission. Even on failure,
    // wait until every submitted descriptor has been released.
    fn flush(&mut self, files: Vec<File>, sync: fn(&File) -> io::Result<()>) -> io::Result<()> {
        let mut files = files.into_iter();
        let first = files.next().ok_or_else(invalid)?;
        let (done, replies) = channel();
        let mut sent = Some(0usize);
        let mut result = Ok(());
        for (i, file) in files.enumerate() {
            if i == self.0.len()
                && let Ok(worker) = Worker::start(sync)
            {
                self.0.push(worker);
            }
            let Some(jobs) = self.0.get(i).and_then(|w| w.jobs.as_ref()) else {
                result = result.and(sync(&file));
                continue;
            };
            if let Err(e) = jobs.send((file, done.clone())) {
                result = result.and(sync(&e.0.0));
            } else {
                sent = sent.and_then(|n| n.checked_add(1));
            }
        }
        drop(done);
        result = result.and(sync(&first));
        for reply in replies {
            sent = sent.and_then(|n| n.checked_sub(1));
            result = result.and(reply);
        }
        if sent != Some(0) {
            // A panicking thread can drop its reply before dropping the job
            // receiver. Join the pool so no future flush can enqueue work
            // into that dying receiver. Never retry the uncertain batch.
            self.0.clear();
            return Err(io::Error::other("missing undo sync response"));
        }
        result
    }
}

pub(super) fn publish(
    dir: &Path,
    active: &Path,
    undo: &Undo,
    workers: Option<&mut SyncWorkers>,
) -> io::Result<()> {
    publish_with(dir, active, undo, |pending| match workers {
        Some(pool) => pool.flush(pending, File::sync_all),
        None => scoped_flush(pending, File::sync_all),
    })
}

fn scoped_flush(
    pending: Vec<File>,
    sync: impl Fn(&File) -> io::Result<()> + Sync,
) -> io::Result<()> {
    let sync = &sync;
    std::thread::scope(|scope| -> io::Result<()> {
        let mut workers = Vec::new();
        let (first, rest) = pending.split_first().ok_or_else(invalid)?;
        for file in rest {
            match std::thread::Builder::new().spawn_scoped(scope, move || sync(file)) {
                Ok(worker) => workers.push(worker),
                Err(_) => sync(file)?,
            }
        }
        sync(first)?;
        for worker in workers {
            worker
                .join()
                .map_err(|_| io::Error::other("undo sync worker failed"))??;
        }
        Ok(())
    })?;
    Ok(())
}

fn encode_undo(undo: &Undo) -> io::Result<Vec<u8>> {
    // At most four JSON bytes per sector byte, with room for metadata.
    let hint = undo.sectors.first().map_or(128, |(_, b)| {
        b.len().min(4096).saturating_mul(4).saturating_add(256)
    });
    Checked::<Json>::encode_buffered(undo, hint)
}

fn publish_with(
    dir: &Path,
    active: &Path,
    undo: &Undo,
    flush: impl FnOnce(Vec<File>) -> io::Result<()>,
) -> io::Result<()> {
    match fs::symlink_metadata(active) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => (),
        Err(e) => return Err(e),
        Ok(_) => return Err(invalid()),
    }
    let n = UndoStrategy::load(dir)?.width();
    let staging = tempfile::Builder::new()
        .prefix(".undo-stage-")
        .tempdir_in(dir)?;
    let group = staging.path().join(n.to_string());
    fs::create_dir(&group)?;
    let bytes = encode_undo(undo)?;
    // Queue the entire private set before waiting for durability. Keep
    // every descriptor through its own sync; publish only after all succeed.
    let mut pending = Vec::with_capacity(n);
    for slot in 0..n {
        let mut file = File::create_new(group.join(slot.to_string()))?;
        file.write_all(&bytes)?;
        pending.push(file);
    }
    flush(pending)?;
    File::open(&group)?.sync_all()?;
    File::open(staging.path())?.sync_all()?;
    fs::rename(staging.path(), active)?;
    File::open(dir)?.sync_all()
}

// The encoded size of the legacy 4096-gap maximum is below 140 MiB.
// Do not allocate based on an untrusted replica length.
fn read_slot(path: &Path) -> io::Result<Vec<u8>> {
    const LIMIT: u64 = 144 * 1024 * 1024;
    let meta = fs::symlink_metadata(path)?;
    if !meta.is_file() || meta.len() > LIMIT {
        return Err(invalid());
    }
    let mut bytes = Vec::new();
    File::open(path)?.take(LIMIT + 1).read_to_end(&mut bytes)?;
    if u64::try_from(bytes.len()).map_err(|_| invalid())? > LIMIT {
        return Err(invalid());
    }
    Ok(bytes)
}

pub(super) fn read(active: &Path) -> io::Result<Undo> {
    let mut entries = fs::read_dir(active)?;
    let group = entries.next().ok_or_else(invalid)??;
    if entries.next().is_some() || !group.file_type()?.is_dir() {
        return Err(invalid());
    }
    let strategy = match group.file_name().to_str() {
        Some("3") => UndoStrategy::Majority3,
        Some("5") => UndoStrategy::Majority5,
        _ => return Err(invalid()),
    };
    let slots: Vec<_> = (0..strategy.width())
        .map(|i| read_slot(&group.path().join(i.to_string())).ok())
        .collect();
    let bytes = strategy.select(&slots)?;
    crate::decode_complete::<Checked<Json>, Undo>(bytes)
}

pub(super) fn retire(dir: &Path, active: &Path) -> io::Result<()> {
    // Same-parent rename onto an empty unique directory. Never run a
    // TempDir destructor on the retired set if directory sync fails.
    let retired = tempfile::Builder::new()
        .prefix(".undo-retired-")
        .tempdir_in(dir)?
        .keep();
    fs::rename(active, &retired)?;
    File::open(dir)?.sync_all()?;
    let _ = fs::remove_dir_all(retired);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exhaustive_fault_patterns() {
        for strategy in [UndoStrategy::Majority3, UndoStrategy::Majority5] {
            let n = strategy.width();
            for mut pattern in 0..4usize.pow(n as u32) {
                let slots: Vec<_> = (0..n)
                    .map(|_| {
                        let fault = pattern % 4;
                        pattern /= 4;
                        (fault != 3).then(|| vec![fault as u8])
                    })
                    .collect();
                let expected = (0..3u8)
                    .find(|b| slots.iter().flatten().filter(|x| x[0] == *b).count() > n / 2);
                assert_eq!(strategy.select(&slots).ok().map(|x| x[0]), expected);
            }
        }
    }
}

#[test]
fn failed_private_sync_never_publishes_or_leaves_workers() -> io::Result<()> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    for policy in [UndoStrategy::Majority3, UndoStrategy::Majority5] {
        let dir = tempfile::tempdir()?;
        policy.configure(dir.path())?;
        let active = dir.path().join("test.sector-undo");
        let undo = Undo {
            version: 1,
            target: "test".into(),
            inode: 1,
            len: 0,
            sectors: Vec::new(),
        };
        for fail in 0..policy.width() {
            let calls = AtomicUsize::new(0);
            let err = publish_with(dir.path(), &active, &undo, |files| {
                scoped_flush(files, |file| {
                    if calls.fetch_add(1, Ordering::SeqCst) == fail {
                        return Err(io::Error::other("sync fault"));
                    }
                    file.sync_all()
                })
            })
            .unwrap_err();
            assert_eq!(err.to_string(), "sync fault");
            assert!(!active.try_exists()?);
        }
    }
    Ok(())
}

#[test]
fn pooled_failure_drains_all_replies_before_retry() -> io::Result<()> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static CALLS: AtomicUsize = AtomicUsize::new(0);
    fn inject(file: &File) -> io::Result<()> {
        CALLS.fetch_add(1, Ordering::SeqCst);
        if file.metadata()?.len() == 1 {
            return Err(io::Error::other("worker fault"));
        }
        file.sync_all()
    }
    let mut pool = SyncWorkers::default();
    for fail in 0..=5 {
        let files = (0..5)
            .map(|i| {
                let file = tempfile::tempfile()?;
                if i == fail {
                    file.set_len(1)?;
                }
                Ok(file)
            })
            .collect::<io::Result<Vec<_>>>()?;
        let result = pool.flush(files, inject);
        assert_eq!(result.is_err(), fail < 5);
        assert_eq!(CALLS.swap(0, Ordering::SeqCst), 5);
    }
    Ok(())
}

#[test]
fn missing_worker_reply_fails_closed_and_retires_pool() -> io::Result<()> {
    fn fault(file: &File) -> io::Result<()> {
        assert_eq!(file.metadata()?.len(), 0);
        file.sync_all()
    }
    let mut pool = SyncWorkers::default();
    assert!(pool.flush(Vec::new(), fault).is_err());
    let bad = tempfile::tempfile()?;
    bad.set_len(1)?;
    let result = pool.flush(vec![tempfile::tempfile()?, bad], fault);
    assert!(pool.0.is_empty());
    assert!(result.is_err());
    pool.flush(vec![tempfile::tempfile()?, tempfile::tempfile()?], fault)
}

#[cfg(test)]
fn journal_sample(n: usize) -> Undo {
    Undo {
        version: 1,
        target: "changes.wal".into(),
        inode: u64::MAX,
        len: n as u64,
        sectors: if n == 0 {
            Vec::new()
        } else {
            (0..n)
                .step_by(4096)
                .map(|i| (i as u64, (i..n.min(i + 4096)).map(|j| j as u8).collect()))
                .collect()
        },
    }
}

#[test]
fn buffered_journal_matches_streaming_and_discards_failure() -> io::Result<()> {
    for n in [0, 1, 255, 4095, 4096, 4097, 65537] {
        let undo = journal_sample(n);
        let mut expected = Vec::new();
        Checked::<Json>::encode(&mut expected, &undo)?;
        assert_eq!(encode_undo(&undo)?, expected);
        assert_eq!(
            Checked::<Json>::encode_buffered(&undo, usize::MAX)?,
            expected
        );
    }
    let invalid = std::collections::BTreeMap::from([((1, 2), 3)]);
    assert!(Checked::<Json>::encode_buffered(&invalid, 0).is_err());
    assert!(Checked::<Json>::encode(Vec::new(), &invalid).is_err());
    Ok(())
}

#[test]
#[ignore = "release: private undo encoding without disk sync"]
fn undo_encode_latency() -> io::Result<()> {
    use std::hint::black_box;
    for n in [512, 4095] {
        let undo = journal_sample(n);
        for round in 0..7 {
            for buffered in [round % 2 != 0, round % 2 == 0] {
                let mut times = Vec::new();
                for _ in 0..32 {
                    let start = std::time::Instant::now();
                    for _ in 0..32 {
                        let bytes = if buffered {
                            encode_undo(black_box(&undo))?
                        } else {
                            let mut out = Vec::new();
                            Checked::<Json>::encode(&mut out, black_box(&undo))?;
                            out
                        };
                        black_box(bytes);
                    }
                    times.push(start.elapsed().as_nanos() as u64);
                }
                times.sort_unstable();
                let total = times.iter().sum::<u64>() as f64;
                let mode = if buffered { "new" } else { "old" };
                println!(
                    "{mode},{n},1024,{:.3},{:.1},{},{}",
                    total / 1e6,
                    1024e9 / total,
                    times[15] / 32,
                    times[31] / 32
                );
            }
        }
    }
    Ok(())
}
