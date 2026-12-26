//! Publish and retire whole sets. Individual copies are never deleted
//! while their directory can still be selected by recovery.
use super::{Checked, File, FileSnapshot, Json, Path, Undo, fs, invalid, io};
use crate::SnapshotFormat;
use serde::{Deserialize, Serialize};
use std::io::{Read, Write};

/// Persistent undo policy for a physical Unix WAL or COW store directory.
#[derive(Clone, Copy, Default, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub enum UndoStrategy {
    /// Two identical copies out of three. Tolerates one faulty slot.
    #[default]
    Majority3,
    /// Three identical copies out of five. Tolerates two faulty slots.
    Majority5,
}

impl UndoStrategy {
    /// Select the policy for future updates. Close the store first.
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
    fn width(self) -> usize {
        match self {
            Self::Majority3 => 3,
            Self::Majority5 => 5,
        }
    }

    fn select(self, slots: &[Option<Vec<u8>>]) -> io::Result<&[u8]> {
        if slots.len() != self.width() {
            return Err(invalid());
        }
        slots
            .iter()
            .flatten()
            .find(|candidate| {
                slots
                    .iter()
                    .flatten()
                    .filter(|other| other == candidate)
                    .count()
                    > self.width() / 2
            })
            .map(Vec::as_slice)
            .ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "no identical majority for active sector undo",
                )
            })
    }
}

pub(super) fn publish(dir: &Path, active: &Path, undo: &Undo) -> io::Result<()> {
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
    for slot in 0..n {
        let mut file = File::create_new(group.join(slot.to_string()))?;
        file.write_all(&bytes)?;
        file.sync_all()?;
    }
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
