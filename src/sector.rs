//! Boundary-sector undo for exclusive Unix writers. The old image remains
//! authoritative until the new bytes are synced and unlink is durable.
use crate::{Checked, FileSnapshot, Json};
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeSet,
    fs::{self, File},
    io::{self, Seek, SeekFrom},
    os::unix::fs::{FileExt, MetadataExt},
    path::Path,
};

mod replicas;
pub(crate) use replicas::SyncWorkers;
pub use replicas::UndoStrategy;

const SIZE: u64 = 4096;
#[derive(Serialize, Deserialize)]
struct Undo {
    version: u8,
    target: String,
    inode: u64,
    len: u64,
    sectors: Vec<(u64, Vec<u8>)>,
}
fn invalid() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidData,
        "invalid sector undo or wrong target",
    )
}
fn name(target: &str) -> String {
    format!("{target}.sector-undo")
}

pub(super) fn begin(
    dir: &Path,
    target: &str,
    len: u64,
    boundaries: impl IntoIterator<Item = u64>,
) -> io::Result<()> {
    let file = File::open(dir.join(target))?;
    begin_with(&file, dir, target, len, boundaries).map(|_| ())
}

// The caller holds the exclusive store lock and has opened target.
// Return the observed length for tail repair on this same descriptor.
pub(super) fn begin_with(
    file: &File,
    dir: &Path,
    target: &str,
    len: u64,
    boundaries: impl IntoIterator<Item = u64>,
) -> io::Result<u64> {
    begin_using(file, dir, target, len, boundaries, None)
}

pub(super) fn begin_using(
    file: &File,
    dir: &Path,
    target: &str,
    len: u64,
    boundaries: impl IntoIterator<Item = u64>,
    workers: Option<&mut SyncWorkers>,
) -> io::Result<u64> {
    // Pin the selected generation and even a newly created empty file
    // before any crash can expose a journal naming its inode.
    File::open(dir)?.sync_all()?;
    let meta = file.metadata()?;
    if meta.len() < len {
        return Err(invalid());
    }
    let mut offsets = BTreeSet::new();
    for b in boundaries.into_iter().chain([len]) {
        if b > len {
            return Err(invalid());
        }
        if b % SIZE != 0 {
            offsets.insert(b - b % SIZE);
        }
    }
    let mut undo = Undo {
        version: 1,
        target: target.into(),
        inode: meta.ino(),
        len,
        sectors: vec![],
    };
    for start in offsets {
        let mut bytes = vec![0; SIZE.min(len - start) as usize];
        file.read_exact_at(&mut bytes, start)?;
        undo.sectors.push((start, bytes));
    }
    replicas::publish(dir, &dir.join(name(target)), &undo, workers)?;
    Ok(meta.len())
}

pub(super) fn finish(dir: &Path, target: &str) -> io::Result<()> {
    let active = dir.join(name(target));
    if fs::symlink_metadata(&active)?.is_dir() {
        return replicas::retire(dir, &active);
    }
    // Backward-compatible retirement of a pre-replication journal.
    fs::remove_file(active)?;
    File::open(dir)?.sync_all()
}

pub(super) fn recover(dir: &Path, target: &str) -> io::Result<()> {
    let path = dir.join(name(target));
    let undo: Undo = match fs::symlink_metadata(&path) {
        Ok(m) if m.is_dir() => replicas::read(&path)?,
        Ok(m) if m.is_file() => FileSnapshot::<Checked<Json>>::new(path)?.read_value()?,
        Ok(_) => return Err(invalid()),
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    let mut file = File::options().write(true).open(dir.join(target))?;
    let meta = file.metadata()?;
    if undo.version != 1
        || undo.target != target
        || undo.inode != meta.ino()
        || meta.len() < undo.len
        || undo.sectors.iter().any(|(start, bytes)| {
            *start >= undo.len
                || start % SIZE != 0
                || bytes.len() as u64 != SIZE.min(undo.len - start)
        })
    {
        return Err(invalid());
    }
    // Keep the journal through every write and barrier, including on retry.
    // A process death may have left the name visible before directory sync.
    File::open(dir)?.sync_all()?;
    file.set_len(undo.len)?;
    for (start, bytes) in undo.sectors {
        file.seek(SeekFrom::Start(start))?;
        crate::byte_writer::exact(&mut file, &bytes)?;
    }
    file.sync_all()?;
    finish(dir, target)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Collection, IndexRecovery, IndexedWal};
    #[test]
    fn shared_capture_preserves_cursor_and_excludes_torn_tail() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let target = "changes.wal";
        let path = dir.path().join(target);
        fs::write(&path, vec![7; 4100])?;
        let mut file = File::options().read(true).write(true).open(&path)?;
        file.seek(SeekFrom::Start(11))?;
        assert!(begin_with(&file, dir.path(), target, 4101, []).is_err());
        assert!(!dir.path().join(name(target)).try_exists()?);
        assert_eq!(begin_with(&file, dir.path(), target, 4098, [])?, 4100);
        assert_eq!(file.stream_position()?, 11);
        let undo = replicas::read(&dir.path().join(name(target)))?;
        assert_eq!(undo.sectors, [(4096, vec![7, 7])]);
        fs::write(&path, [vec![7; 4096], vec![0; 4]].concat())?;
        recover(dir.path(), target)?;
        assert_eq!(fs::read(path)?, vec![7; 4098]);
        Ok(())
    }

    #[test]
    fn synced_wal_before_retirement_restores_old_version() -> io::Result<()> {
        use std::io::Write;
        let dir = tempfile::tempdir()?;
        let path = dir.path();
        let open = || IndexedWal::<Json>::open(path, IndexRecovery::Rebuild);
        let target = "changes.wal";
        let log = path.join(target);
        // Capture a valid second frame, then reconstruct the cut just
        // after data sync with the published undo still active.
        let mut db = open()?;
        db.insert("first".into())?;
        let prior = fs::read(&log)?;
        db.insert("pending".into())?;
        drop(db);
        let complete = fs::read(&log)?;
        let suffix = complete.strip_prefix(prior.as_slice()).unwrap();
        assert!(!suffix.is_empty());
        let mut file = fs::OpenOptions::new().read(true).write(true).open(&log)?;
        let len = prior.len() as u64;
        file.set_len(len)?;
        file.sync_all()?;
        begin_with(&file, path, target, len, [])?;
        file.seek(SeekFrom::Start(len))?;
        file.write_all(suffix)?;
        file.sync_all()?;
        drop(file);
        let mut recovered = open()?;
        assert_eq!(fs::read(&log)?, prior);
        assert_eq!(recovered.recovery().sequence, 1);
        assert_eq!(recovered.insert("retry".into())?, 2);
        drop(recovered);
        assert_eq!(open()?.records()?.at(2).unwrap().text(), "retry");
        Ok(())
    }

    #[test]
    fn wal_sector_recovery() -> io::Result<()> {
        for mode in 0..3 {
            let dir = tempfile::tempdir()?;
            let path = dir.path();
            let open = || IndexedWal::<Json>::open(path, IndexRecovery::Rebuild);
            let mut db = open()?;
            db.insert("a".repeat(6000))?;
            drop(db);
            let target = "changes.wal";
            let file = path.join(target);
            let old = fs::read(&file)?;
            let first = old.len() / 4096 * 4096;
            begin(path, target, old.len() as u64, [])?;
            let copies = path.join(name(target)).join("3");
            match mode {
                0 => fs::remove_file(copies.join("0"))?,
                1 => fs::write(copies.join("1"), [0; 4096])?,
                _ => fs::write(copies.join("2"), b"truncated")?,
            }
            let mut broken = old.clone();
            broken.resize(old.len() + 9000, 0);
            match mode {
                0 => broken[first..].fill(0),
                1 => broken[first..].fill(0xab),
                _ => broken[first..].rotate_right(4096),
            }
            fs::write(&file, broken)?;
            let mut db = open()?;
            assert_eq!(fs::read(&file)?, old);
            assert_eq!(db.records()?.at(1).unwrap().text(), "a".repeat(6000));
            assert_eq!(db.insert("retry".into())?, 2);
            drop(db);
            assert_eq!(open()?.recovery().sequence, 2);
        }
        Ok(())
    }

    #[test]
    fn lost_majority_never_touches_primary() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path();
        let data = path.join("pages");
        fs::write(&data, b"old")?;
        begin(path, "pages", 3, [])?;
        let group = path.join(name("pages")).join("3");
        fs::write(&data, b"damaged")?;
        fs::remove_file(group.join("0"))?;
        fs::write(group.join("1"), b"bad")?;
        assert_eq!(
            recover(path, "pages").unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
        assert_eq!(fs::read(&data)?, b"damaged");
        assert!(group.join("2").exists());
        fs::remove_file(group.join("1"))?;
        fs::remove_file(group.join("2"))?;
        assert!(recover(path, "pages").is_err());
        assert_eq!(fs::read(&data)?, b"damaged");
        Ok(())
    }

    #[test]
    fn legacy_file_and_retired_directory() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path();
        let data = path.join("pages");
        fs::write(&data, b"old")?;
        begin(path, "pages", 3, [])?;
        let active = path.join(name("pages"));
        let retired = path.join(".undo-retired-test");
        fs::rename(&active, &retired)?;
        fs::write(&data, b"new")?;
        recover(path, "pages")?;
        assert_eq!(fs::read(&data)?, b"new");
        fs::copy(retired.join("3/1"), &active)?;
        recover(path, "pages")?;
        assert_eq!(fs::read(&data)?, b"old");
        assert!(!active.exists());
        Ok(())
    }

    #[test]
    fn never_apply_undo_to_a_replaced_file() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path();
        fs::write(path.join("pages"), b"old")?;
        begin(path, "pages", 3, [])?;
        fs::rename(path.join("pages"), path.join("previous"))?;
        fs::write(path.join("pages"), b"newer")?;
        assert_eq!(
            recover(path, "pages").unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
        assert_eq!(fs::read(path.join("pages"))?, b"newer");
        Ok(())
    }

    #[test]
    fn interrupted_repair_can_repeat() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path();
        let data = path.join("pages");
        let old = vec![7; 13000];
        fs::write(&data, &old)?;
        UndoStrategy::Majority5.configure(path)?;
        begin(path, "pages", 13000, [110, 8500])?;
        UndoStrategy::Majority3.configure(path)?;
        let group = path.join(name("pages")).join("5");
        fs::remove_file(group.join("0"))?;
        let mut wrong: Undo = FileSnapshot::<Checked<Json>>::new(group.join("1"))?.read_value()?;
        wrong.sectors[0].1.fill(123);
        FileSnapshot::<Checked<Json>>::new(group.join("1"))?.save_value(&wrong)?;
        let mut dirty = vec![0; 16000];
        // First restoration reached one sector, then failed halfway through another.
        dirty[..4096].fill(7);
        dirty[8192..9200].fill(7);
        fs::write(&data, dirty)?;
        recover(path, "pages")?;
        recover(path, "pages")?;
        let repaired = fs::read(&data)?;
        assert_eq!(repaired.len(), old.len());
        assert_eq!(&repaired[..110], &old[..110]);
        assert_eq!(&repaired[8500..], &old[8500..]);
        Ok(())
    }
}
