//! Publish and retire whole sets. Individual copies are never deleted
//! while their directory can still be selected by recovery.
use super::{Checked, File, FileSnapshot, Json, Path, Undo, fs, invalid, io};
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

pub(super) fn publish(dir: &Path, active: &Path, undo: &Undo) -> io::Result<()> {
    publish_with(dir, active, undo, File::sync_all)
}

fn publish_with(
    dir: &Path,
    active: &Path,
    undo: &Undo,
    sync: impl Fn(&File) -> io::Result<()> + Sync,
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
    let mut bytes = Vec::new();
    Checked::<Json>::encode(&mut bytes, undo)?;
    // Queue the entire private set before waiting for durability. Keep
    // every descriptor through its own sync; publish only after all succeed.
    let mut pending = Vec::with_capacity(n);
    for slot in 0..n {
        let mut file = File::create_new(group.join(slot.to_string()))?;
        file.write_all(&bytes)?;
        pending.push(file);
    }
    // Majority3 and Majority5 require two or four helpers respectively.
    // The scope joins all of them even on error.
    let sync = &sync;
    std::thread::scope(|scope| -> io::Result<()> {
        let mut workers = Vec::new();
        for file in &pending[1..] {
            match std::thread::Builder::new().spawn_scoped(scope, move || sync(file)) {
                Ok(worker) => workers.push(worker),
                Err(_) => sync(file)?,
            }
        }
        sync(&pending[0])?;
        for worker in workers {
            worker
                .join()
                .map_err(|_| io::Error::other("undo sync worker failed"))??;
        }
        Ok(())
    })?;
    drop(pending);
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
    if bytes.len() as u64 > LIMIT {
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
            let err = publish_with(dir.path(), &active, &undo, |file| {
                if calls.fetch_add(1, Ordering::SeqCst) == fail {
                    return Err(io::Error::other("sync fault"));
                }
                file.sync_all()
            })
            .unwrap_err();
            assert_eq!(err.to_string(), "sync fault");
            assert!(!active.try_exists()?);
        }
    }
    Ok(())
}
