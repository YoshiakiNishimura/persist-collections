//! Boundary-sector undo for exclusive Unix writers. The old image remains
//! authoritative until the new bytes are synced and unlink is durable.
use crate::{Checked, FileSnapshot, Json, SnapshotFormat};
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeSet,
    fs::{self, File},
    io::{self, Read, Seek, SeekFrom, Write},
    os::unix::fs::MetadataExt,
    path::Path,
};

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
    // Pin the selected generation and even a newly created empty file
    // before any crash can expose a journal naming its inode.
    File::open(dir)?.sync_all()?;
    let mut file = File::open(dir.join(target))?;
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
        file.seek(SeekFrom::Start(start))?;
        file.read_exact(&mut bytes)?;
        undo.sectors.push((start, bytes));
    }
    let mut temp = tempfile::NamedTempFile::new_in(dir)?;
    {
        let mut out = io::BufWriter::new(temp.as_file_mut());
        Checked::<Json>::encode(&mut out, &undo)?;
        out.flush()?;
    }
    temp.as_file().sync_all()?;
    temp.persist_noclobber(dir.join(name(target)))
        .map_err(|e| e.error)?;
    File::open(dir)?.sync_all()
}

pub(super) fn finish(dir: &Path, target: &str) -> io::Result<()> {
    fs::remove_file(dir.join(name(target)))?;
    File::open(dir)?.sync_all()
}

pub(super) fn recover(dir: &Path, target: &str) -> io::Result<()> {
    let path = dir.join(name(target));
    match fs::symlink_metadata(&path) {
        Ok(m) if m.is_file() => {}
        Ok(_) => return Err(invalid()),
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    }
    let undo: Undo = FileSnapshot::<Checked<Json>>::new(path)?.read_value()?;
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
        begin(path, "pages", 13000, [110, 8500])?;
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
