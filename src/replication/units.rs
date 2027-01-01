//! Each committed directory contains all its own names. Reuse is limited
//! to immutable files in the same slot at the same logical position.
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

use super::{Generation, invalid};
use crate::folding::Input;
use persist_collections_proof_kernel::{folding, replica};
use serde::{Deserialize, Serialize};
#[cfg(any(test, not(unix)))]
use std::fs;
use std::{fs::File, io, path::Path};

pub(super) const PAGE: usize = 4096;
pub(super) const MAX_EDITS: usize = 32;

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub enum ReplicationUnit {
    /// Original single-envelope format.
    #[default]
    Whole,
    /// Fixed 4096-byte pages of the encoded image.
    Page,
    /// An immutable base and at most 32 ordered byte edits.
    Log,
    /// One replacement relative to a fixed base.
    Differential,
}
impl ReplicationUnit {
    pub(super) fn suffix(self) -> &'static str {
        match self {
            Self::Whole => "",
            Self::Page => "-p",
            Self::Log => "-l",
            Self::Differential => "-d",
        }
    }
}

#[derive(Serialize, Deserialize)]
struct Entry {
    origin: u64,
    length: usize,
    crc: u32,
    left: usize,
    right: usize,
}
#[derive(Serialize, Deserialize)]
struct Manifest {
    length: usize,
    crc: u32,
    parts: Vec<Entry>,
}
struct Image {
    plan: Manifest,
    blocks: Vec<Vec<u8>>,
    bytes: Vec<u8>,
}

fn part_name(i: usize, slot: usize) -> String {
    format!("part-{i}-{slot}")
}
#[cfg(any(test, not(unix)))]
fn path(dir: &Path, i: usize, slot: usize) -> std::path::PathBuf {
    dir.join(part_name(i, slot))
}
fn frame(origin: u64, i: usize, data: &[u8]) -> io::Result<Vec<u8>> {
    let tag = replica::frame_tag(origin, i);
    let mut buf = Vec::new();
    buf.try_reserve_exact(tag.len().checked_add(data.len()).ok_or_else(invalid)?)
        .map_err(io::Error::other)?;
    buf.extend(tag);
    buf.extend(data);
    Ok(buf)
}
#[cfg(any(test, not(unix)))]
fn open_part(path: &Path) -> Option<File> {
    // Avoid opening known special files. Only the handle supplies the read length.
    if !fs::symlink_metadata(path).ok()?.is_file() {
        return None;
    }
    #[cfg(unix)]
    {
        use rustix::fs::{Mode, OFlags, open};
        let flags =
            OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::NOCTTY;
        open(path, flags, Mode::empty()).ok().map(File::from)
    }
    #[cfg(not(unix))]
    File::open(path).ok()
}

fn load_part(file: File, len: usize) -> Option<Vec<u8>> {
    let meta = file.metadata().ok()?;
    if !meta.is_file() || meta.len() != u64::try_from(len).ok()? {
        return None;
    }
    super::read_slot(file, meta.len())
}

#[cfg(test)]
fn load(path: &Path, len: usize) -> Option<Vec<u8>> {
    load_part(open_part(path)?, len)
}

#[cfg(all(test, unix))]
#[test]
fn part_handle_survives_path_replacement() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let part = dir.path().join("part");
    let moved = dir.path().join("moved");
    fs::write(&part, b"old")?;
    let file = open_part(&part).unwrap();
    fs::rename(&part, &moved)?;
    fs::write(&part, b"newer")?;
    assert_eq!(load_part(file, 3), Some(b"old".to_vec()));
    assert_eq!(load(&part, 3), None);
    assert_eq!(load(&part, 5), Some(b"newer".to_vec()));
    fs::remove_file(&part)?;
    std::os::unix::fs::symlink(&moved, &part)?;
    assert_eq!(load(&part, 3), None);
    assert_eq!(load(dir.path(), 0), None);
    Ok(())
}

/// Edits apply only to the private image. The final checksum gates publication.
struct ReplayImage(Vec<u8>);
impl replica::ReplayBuffer<&[u8]> for ReplayImage {
    fn size(&self) -> usize {
        self.0.len()
    }

    fn replace(&mut self, left: usize, end: usize, body: &[u8]) -> bool {
        if left > end || end > self.0.len() {
            return false;
        }
        let growth = body.len().saturating_sub(end.saturating_sub(left));
        if self.0.try_reserve(growth).is_err() {
            return false;
        }
        self.0.splice(left..end, body.iter().copied());
        true
    }
}

#[cfg(unix)]
pub(super) struct PartDirectory(File);

#[cfg(unix)]
impl PartDirectory {
    #[cfg(any(test, not(target_os = "linux")))]
    pub(super) fn pin(dir: &Path) -> io::Result<Self> {
        use rustix::fs::{Mode, OFlags, open};
        let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        Ok(Self(open(dir, flags, Mode::empty())?.into()))
    }

    fn open_name(&self, name: &str) -> Option<File> {
        use rustix::fs::{AtFlags, FileType, Mode, OFlags, openat, statat};
        let stat = statat(&self.0, name, AtFlags::SYMLINK_NOFOLLOW).ok()?;
        if FileType::from_raw_mode(stat.st_mode) != FileType::RegularFile {
            return None;
        }
        let flags =
            OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::NOCTTY;
        let file = openat(&self.0, name, flags, Mode::empty()).ok()?;
        Some(file.into())
    }
}

#[cfg(not(unix))]
pub(super) struct PartDirectory(std::path::PathBuf);

#[cfg(not(unix))]
impl PartDirectory {
    pub(super) fn pin(dir: &Path) -> io::Result<Self> {
        Ok(Self(dir.to_owned()))
    }
    fn open_name(&self, name: &str) -> Option<File> {
        open_part(&self.0.join(name))
    }
}

pub(super) struct PinnedEnvelope(pub(super) PartDirectory, pub(super) Vec<u8>);

impl PartDirectory {
    fn link_to(&self, dir: &Self, i: usize, slot: usize) -> io::Result<()> {
        let name = part_name(i, slot);
        #[cfg(unix)]
        {
            use rustix::fs::{AtFlags, linkat};
            linkat(
                &self.0,
                name.as_str(),
                &dir.0,
                name.as_str(),
                AtFlags::empty(),
            )?;
            Ok(())
        }
        #[cfg(not(unix))]
        fs::hard_link(self.0.join(&name), dir.0.join(name))
    }

    fn create(&self, name: &str) -> io::Result<File> {
        #[cfg(unix)]
        {
            use rustix::fs::{Mode, OFlags, openat};
            let flags = OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::CLOEXEC;
            Ok(openat(&self.0, name, flags, Mode::from_raw_mode(0o666))?.into())
        }
        #[cfg(not(unix))]
        File::create_new(self.0.join(name))
    }

    pub(super) fn create_manifest(&self, i: usize) -> io::Result<File> {
        self.create(&i.to_string())
    }

    fn remove(&self, i: usize, slot: usize) -> io::Result<()> {
        let name = part_name(i, slot);
        #[cfg(unix)]
        {
            rustix::fs::unlinkat(&self.0, name, rustix::fs::AtFlags::empty())?;
            Ok(())
        }
        #[cfg(not(unix))]
        fs::remove_file(self.0.join(name))
    }

    pub(super) fn sync(&self) -> io::Result<()> {
        #[cfg(unix)]
        return self.0.sync_all();
        #[cfg(not(unix))]
        File::open(&self.0)?.sync_all()
    }

    #[cfg(target_os = "linux")]
    pub(super) fn verify_at(&self, parent: &File, name: &std::ffi::OsStr) -> io::Result<()> {
        use rustix::fs::{AtFlags, fstat, statat};
        let held = fstat(&self.0)?;
        let entry = statat(parent, name, AtFlags::SYMLINK_NOFOLLOW)?;
        if !replica::same_object((held.st_dev, held.st_ino), (entry.st_dev, entry.st_ino)) {
            return Err(invalid());
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    pub(super) fn verify_empty_stage(
        &self,
        parent: &File,
        name: &std::ffi::OsStr,
    ) -> io::Result<()> {
        use rustix::fs::{AtFlags, Dir, fstat, statat};
        let stat = fstat(&self.0)?;
        if !replica::stage_permissions(
            stat.st_dev,
            fstat(parent)?.st_dev,
            stat.st_uid,
            rustix::process::geteuid().as_raw(),
            stat.st_mode,
        ) {
            return Err(invalid());
        }
        for entry in Dir::read_from(&self.0)? {
            if !replica::navigation_entry(entry?.file_name().to_bytes()) {
                return Err(invalid());
            }
        }
        let after = fstat(&self.0)?;
        if !replica::stable_permissions(stat.st_uid, stat.st_mode, after.st_uid, after.st_mode) {
            return Err(invalid());
        }
        let entry = statat(parent, name, AtFlags::SYMLINK_NOFOLLOW)?;
        if !replica::same_object((stat.st_dev, stat.st_ino), (entry.st_dev, entry.st_ino)) {
            return Err(invalid());
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    pub(super) fn publish_new(
        &self,
        parent: &File,
        staging: &Path,
        name: &str,
    ) -> Result<(), super::BarrierError> {
        use rustix::fs::{RenameFlags, renameat_with};
        let source = staging
            .file_name()
            .ok_or_else(|| super::failure_at(super::FailureSite::Preflight, invalid()))?;
        self.verify_at(parent, source)
            .map_err(|e| super::failure_at(super::FailureSite::Preflight, e))?;
        super::rename_barrier(|| {
            renameat_with(parent, source, parent, name, RenameFlags::NOREPLACE)?;
            Ok(())
        })
    }

    #[cfg(target_os = "linux")]
    pub(super) fn pin_at(parent: &File, name: &std::ffi::OsStr) -> io::Result<Self> {
        use rustix::fs::{Mode, OFlags, openat};
        let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        Ok(Self(openat(parent, name, flags, Mode::empty())?.into()))
    }

    #[cfg(target_os = "linux")]
    pub(super) fn retire_at(
        &self,
        parent: &File,
        name: &std::ffi::OsStr,
        published: &Self,
    ) -> io::Result<()> {
        use rustix::fs::fstat;
        let old = fstat(&self.0)?;
        let new = fstat(&published.0)?;
        if replica::same_object((old.st_dev, old.st_ino), (new.st_dev, new.st_ino)) {
            return Err(invalid());
        }
        self.cleanup_at(parent, name)
    }

    // Published and staging directories are flat. Never recurse through a parent lookup.
    #[cfg(target_os = "linux")]
    fn unlink_children(&self) -> io::Result<()> {
        use rustix::fs::{AtFlags, unlinkat};
        self.sweep_children(|child| {
            unlinkat(&self.0, child, AtFlags::empty())?;
            Ok(())
        })
    }

    #[cfg(target_os = "linux")]
    fn sweep_children(
        &self,
        mut unlink: impl FnMut(&std::ffi::CStr) -> io::Result<()>,
    ) -> io::Result<()> {
        for entry in rustix::fs::Dir::read_from(&self.0)? {
            let entry = entry?;
            let child = entry.file_name();
            if !replica::navigation_entry(child.to_bytes()) {
                unlink(child)?;
            }
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    pub(super) fn cleanup_at(&self, parent: &File, name: &std::ffi::OsStr) -> io::Result<()> {
        use rustix::fs::{AtFlags, unlinkat};
        self.verify_at(parent, name)?;
        self.unlink_children()?;
        self.verify_at(parent, name)?;
        unlinkat(parent, name, AtFlags::REMOVEDIR)?;
        Ok(())
    }

    #[cfg(any(test, not(target_os = "linux")))]
    pub(super) fn matches_path(&self, path: &Path) -> io::Result<bool> {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            let held = self.0.metadata()?;
            let named = std::fs::symlink_metadata(path)?;
            Ok((held.dev(), held.ino()) == (named.dev(), named.ino()))
        }
        #[cfg(not(unix))]
        Ok(self.0 == path)
    }

    pub(super) fn manifest(&self, slot: usize) -> Option<(u64, File)> {
        let file = self.open_name(&slot.to_string())?;
        let stat = file.metadata().ok()?;
        stat.is_file().then_some((stat.len(), file))
    }

    fn read(&self, i: usize, slot: usize, len: usize) -> Option<Vec<u8>> {
        load_part(self.open_name(&part_name(i, slot))?, len)
    }
}

#[cfg(all(test, unix))]
#[test]
fn pinned_parts_ignore_replaced_parent() -> io::Result<()> {
    let root = tempfile::tempdir()?;
    let dir = root.path().join("generation");
    let moved = root.path().join("old");
    fs::create_dir(&dir)?;
    fs::write(path(&dir, 0, 0), b"abc")?;
    fs::write(dir.join("0"), b"old")?;
    let pinned = PartDirectory::pin(&dir)?;
    let (size, handle) = pinned.manifest(0).unwrap();
    fs::rename(&dir, &moved)?;
    fs::create_dir(&dir)?;
    fs::write(path(&dir, 0, 0), b"xyz")?;
    fs::write(dir.join("0"), b"new")?;
    fs::rename(moved.join("0"), moved.join("retired"))?;
    fs::write(moved.join("0"), b"alt")?;
    assert_eq!(super::read_slot(handle, size), Some(b"old".to_vec()));
    let staging = tempfile::tempdir_in(root.path())?;
    let dest = PartDirectory::pin(staging.path())?;
    pinned.link_to(&dest, 0, 0)?;
    assert_eq!(fs::read(path(staging.path(), 0, 0))?, b"abc");
    assert!(pinned.link_to(&dest, 0, 0).is_err());
    assert_eq!(pinned.read(0, 0, 3), Some(b"abc".to_vec()));
    assert_eq!(
        PartDirectory::pin(&dir)?.read(0, 0, 3),
        Some(b"xyz".to_vec())
    );
    std::os::unix::fs::symlink(path(&dir, 0, 0), path(&moved, 0, 1))?;
    assert_eq!(pinned.read(0, 1, 3), None);
    let alias = root.path().join("alias");
    std::os::unix::fs::symlink(&dir, &alias)?;
    assert!(PartDirectory::pin(&alias).is_err());
    Ok(())
}

#[cfg(test)]
fn decode(dir: &Path, g: Generation, manifest: &[u8]) -> io::Result<Image> {
    decode_pinned(&PartDirectory::pin(dir)?, g, manifest)
}

fn decode_pinned(parts: &PartDirectory, g: Generation, manifest: &[u8]) -> io::Result<Image> {
    use ReplicationUnit::*;
    let plan: Manifest = serde_json::from_slice(manifest)?;
    let n = plan.parts.len();
    match g.unit {
        Page if replica::valid_page_count(plan.length, n) => (),
        Log | Differential if replica::replay_count(n, g.unit == Differential) => (),
        _ => return Err(invalid()),
    }
    let mut blocks = Vec::new();
    let mut bytes = Vec::new();
    for (i, e) in plan.parts.iter().enumerate() {
        if !replica::valid_origin(e.origin, g.number) {
            return Err(invalid());
        }
        let len = replica::frame_len(e.length).ok_or_else(invalid)?;
        let slots: Vec<_> = (0..g.policy.width())
            .map(|s| parts.read(i, s, len))
            .collect();
        let block = replica::strip_frame(
            g.policy.select(&slots)?,
            &replica::frame_tag(e.origin, i),
            e.length,
        )
        .ok_or_else(invalid)?;
        if crc32fast::hash(block) != e.crc {
            return Err(invalid());
        }
        if g.unit == Page || i == 0 {
            if !replica::valid_base(e.left, e.right)
                || (g.unit == Page && !replica::valid_page_len(plan.length, i, block.len()))
            {
                return Err(invalid());
            }
            bytes.extend_from_slice(block);
        }
        blocks.push(block.to_vec());
    }
    if g.unit != Page {
        let mut image = ReplayImage(bytes);
        // The manifest count and one accepted block per entry make both
        // tails equally long. Entry zero is the already-validated base.
        let (base, remaining) = plan.parts.split_first().ok_or_else(invalid)?;
        let (_, payloads) = blocks.split_first().ok_or_else(invalid)?;
        let edits = remaining
            .iter()
            .zip(payloads)
            .map(|(e, b)| (e.left, e.right, e.origin, b.as_slice()));
        if !replica::replay_edits(Input(edits), &mut image, base.origin, g.number) {
            return Err(invalid());
        }
        bytes = image.0;
    }
    if !replica::final_len(bytes.len(), plan.length) || crc32fast::hash(&bytes) != plan.crc {
        return Err(invalid());
    }
    Ok(Image {
        plan,
        blocks,
        bytes,
    })
}

pub(super) fn read(
    g: Generation,
    PinnedEnvelope(dir, envelope): PinnedEnvelope,
) -> io::Result<Vec<u8>> {
    if g.unit == ReplicationUnit::Whole {
        Ok(envelope)
    } else {
        Ok(decode_pinned(&dir, g, &envelope)?.bytes)
    }
}

pub(super) fn edit<'a>(old: &[u8], new: &'a [u8]) -> io::Result<(usize, usize, &'a [u8])> {
    let (left, right) = replica::edges(old, new);
    let (start, end) = replica::bounds(old.len(), new.len(), left, right).ok_or_else(invalid)?;
    Ok((start, right, new.get(start..end).ok_or_else(invalid)?))
}

struct UnitFiles<'a> {
    dir: &'a PartDirectory,
    base: Option<&'a PartDirectory>,
    index: usize,
    expected: &'a [u8],
}

impl replica::UnitSink<io::Error> for UnitFiles<'_> {
    fn link(&mut self, slot: usize) -> bool {
        self.base
            .is_some_and(|base| base.link_to(self.dir, self.index, slot).is_ok())
    }

    fn matches(&mut self, slot: usize) -> bool {
        self.dir
            .read(self.index, slot, self.expected.len())
            .as_deref()
            == Some(self.expected)
    }

    fn remove(&mut self, slot: usize) -> io::Result<()> {
        self.dir.remove(self.index, slot)
    }

    fn write_sync(&mut self, slot: usize) -> io::Result<()> {
        let mut file = self.dir.create(&part_name(self.index, slot))?;
        crate::byte_writer::exact(&mut file, self.expected)?;
        #[cfg(test)]
        super::cut("part");
        file.sync_all()
    }
}

struct PartEmitter<F>(F);

impl<F: FnMut(usize, usize, &[u8]) -> io::Result<()>> replica::PageSink<io::Error>
    for PartEmitter<F>
{
    fn emit(&mut self, block: &[u8]) -> io::Result<()> {
        (self.0)(0, 0, block)
    }
}

impl<'a, F: FnMut(usize, usize, &'a [u8]) -> io::Result<()>> replica::EditSink<&'a [u8], io::Error>
    for PartEmitter<F>
{
    fn emit(&mut self, left: usize, right: usize, block: &'a [u8]) -> io::Result<()> {
        (self.0)(left, right, block)
    }
}

pub(super) fn stage(
    dir: &PartDirectory,
    next: Generation,
    prior: Option<(Generation, PinnedEnvelope)>,
    bytes: &[u8],
) -> io::Result<Vec<u8>> {
    use ReplicationUnit::*;
    let previous = prior
        .map(|(g, PinnedEnvelope(dir, m))| decode_pinned(&dir, g, &m).map(|image| (dir, image)))
        .transpose()?;
    // Validate before any file creation or indexed reuse of a prior header.
    if let Some((_, image)) = &previous
        && (image.plan.parts.len() != image.blocks.len()
            || (next.unit != Page && image.blocks.is_empty()))
    {
        return Err(invalid());
    }
    let mut plan = Manifest {
        length: bytes.len(),
        crc: crc32fast::hash(bytes),
        parts: vec![],
    };
    let mut emit = |left: usize, right: usize, block: &[u8]| -> io::Result<()> {
        let i = plan.parts.len();
        let reuse = previous.as_ref().filter(|(_, img)| {
            let prior = img.blocks.get(i).zip(img.plan.parts.get(i));
            replica::reuse_edit(
                prior.map(|(b, p)| (b.as_slice(), p.left, p.right)),
                block,
                left,
                right,
            )
        });
        let origin = match reuse {
            Some((_, img)) => img.plan.parts.get(i).ok_or_else(invalid)?.origin,
            None => next.number,
        };
        let expected = frame(origin, i, block)?;
        let mut sink = UnitFiles {
            dir,
            base: reuse.map(|(base, _)| base),
            index: i,
            expected: &expected,
        };
        replica::emit_slots(&mut sink, next.policy == super::Replication::Majority5)?;
        plan.parts.push(Entry {
            origin,
            length: block.len(),
            crc: crc32fast::hash(block),
            left,
            right,
        });
        Ok(())
    };
    let mut sink = PartEmitter(&mut emit);
    match (next.unit, &previous) {
        (Page, _) => replica::emit_pages(&mut sink, bytes)?,
        (Log, Some((_, image))) if image.blocks.len() <= MAX_EDITS => {
            let retained = image
                .plan
                .parts
                .iter()
                .zip(&image.blocks)
                .map(|(entry, block)| (entry.left, entry.right, block.as_slice()));
            let delta = std::iter::once(edit(&image.bytes, bytes)?);
            replica::emit_edits(Input(retained.chain(delta)), &mut sink)?;
        }
        (Differential, Some((_, image))) if image.blocks.first().is_some_and(|b| !b.is_empty()) => {
            let base = image.blocks.first().ok_or_else(invalid)?.as_slice();
            let delta = std::iter::once(edit(base, bytes)?);
            replica::emit_edits(Input(std::iter::once((0, 0, base)).chain(delta)), &mut sink)?;
        }
        _ => replica::emit_edits(Input(std::iter::once((0, 0, bytes))), &mut sink)?,
    }
    Ok(serde_json::to_vec(&plan)?)
}

/// Measure the actual contiguous edit, touched pages, and retained base/log.
pub(super) fn observe(
    g: Generation,
    PinnedEnvelope(dir, envelope): PinnedEnvelope,
    next: &[u8],
) -> io::Result<super::optimizer::Sample> {
    let (old, delta, history, depth) = match g.unit {
        ReplicationUnit::Whole => (envelope, None, 0, 0),
        unit => {
            let image = decode_pinned(&dir, g, &envelope)?;
            let delta = if unit == ReplicationUnit::Differential {
                replica::base_delta(image.blocks.first().ok_or_else(invalid)?, next)
            } else {
                None
            };
            let history = folding::sum(Input(image.blocks.iter().map(|b| b.len() as u64)))
                .and_then(|n| usize::try_from(n).ok())
                .ok_or_else(invalid)?;
            (image.bytes, delta, history, image.blocks.len())
        }
    };
    let (start, _, body) = edit(&old, next)?;
    let touched = usize::try_from(replica::changed_pages(&old, next)).map_err(|_| invalid())?;
    Ok(super::optimizer::Sample {
        size: next.len(),
        start,
        span: body.len(),
        touched,
        delta,
        history,
        depth,
    })
}

#[cfg(test)]
#[test]
fn reconstruct_all_short_binary_edits() {
    let images: Vec<Vec<u8>> = (1u32..128)
        .map(|v| (0..v.ilog2()).map(|i| ((v >> i) & 1) as u8).collect())
        .collect();
    for a in &images {
        for b in &images {
            let (l, r, body) = edit(a, b).unwrap();
            assert_eq!([&a[..l], body, &a[a.len() - r..]].concat(), *b);
            assert_eq!(l, a.iter().zip(b).take_while(|(x, y)| x == y).count());
            assert_eq!(
                r,
                a[l..]
                    .iter()
                    .rev()
                    .zip(b[l..].iter().rev())
                    .take_while(|(x, y)| x == y)
                    .count()
            );
        }
    }
}

#[cfg(test)]
#[test]
fn replay_buffer_matches_retained_ends() {
    for size in 0..=12 {
        let original: Vec<u8> = (0..size as u8).collect();
        for left in 0..=size {
            for right in 0..=size - left {
                for added in 0..=12 {
                    let body = vec![255; added];
                    let mut buf = ReplayImage(original.clone());
                    let edits = [(left, right, 2, body.as_slice())];
                    assert!(replica::replay_edits(
                        Input(edits.into_iter()),
                        &mut buf,
                        1,
                        2
                    ));
                    assert_eq!(
                        buf.0,
                        [&original[..left], &body[..], &original[size - right..]].concat()
                    );
                }
            }
        }
    }
    let mut image = ReplayImage(b"abc".to_vec());
    let edits = [
        (1, 1, 2, &b"long"[..]),
        (4, 2, 3, &b""[..]),
        (0, 0, 3, &b"bad"[..]),
    ];
    assert!(!replica::replay_edits(
        Input(edits.into_iter()),
        &mut image,
        1,
        3
    ));
    assert_eq!(image.0, b"alongc");
}

#[cfg(test)]
#[test]
fn replay_count_matches_writer_limit() {
    assert!(replica::replay_count(MAX_EDITS + 1, false));
    assert!(!replica::replay_count(MAX_EDITS + 2, false));
}

#[cfg(test)]
#[test]
fn frame_majority_binds_origin_index_and_payload() {
    use super::Replication::{Majority3, Majority5};
    let body = b"abc";
    let origin = 0x0807060504030201;
    let crc = crc32fast::hash(body);
    let manifest = serde_json::to_vec(&Manifest {
        length: body.len(),
        crc,
        parts: vec![Entry {
            origin,
            length: body.len(),
            crc,
            left: 0,
            right: 0,
        }],
    })
    .unwrap();
    let good = frame(origin, 0, body).unwrap();
    assert_eq!(&good[..8], &[1, 2, 3, 4, 5, 6, 7, 8]);
    for policy in [Majority3, Majority5] {
        let dir = tempfile::tempdir().unwrap();
        let g = Generation {
            unit: ReplicationUnit::Log,
            number: origin,
            policy,
        };
        for bad in [
            frame(origin - 1, 0, body).unwrap(),
            frame(origin, 1, body).unwrap(),
            frame(origin, 0, b"abd").unwrap(),
            frame(origin, 0, b"ab").unwrap(),
        ] {
            for count in 0..=policy.width() {
                for slot in 0..policy.width() {
                    fs::write(
                        path(dir.path(), 0, slot),
                        if slot < count { &good } else { &bad },
                    )
                    .unwrap();
                }
                let result = decode(dir.path(), g, &manifest);
                if count > policy.width() / 2 {
                    assert_eq!(result.unwrap().bytes, body);
                } else {
                    assert!(result.is_err());
                }
            }
        }
    }
}

#[cfg(test)]
#[test]
fn reject_noncanonical_base_even_with_valid_payload() {
    use ReplicationUnit::{Differential, Log, Page};
    for unit in [Log, Differential, Page] {
        let dir = tempfile::tempdir().unwrap();
        let g = Generation {
            unit,
            number: 1,
            policy: super::Replication::Majority3,
        };
        let envelope = stage(&PartDirectory::pin(dir.path()).unwrap(), g, None, b"abc").unwrap();
        assert_eq!(decode(dir.path(), g, &envelope).unwrap().bytes, b"abc");
        let mut plan: Manifest = serde_json::from_slice(&envelope).unwrap();
        for (left, right) in [(0, 1), (1, 0), (usize::MAX, usize::MAX)] {
            plan.parts[0].left = left;
            plan.parts[0].right = right;
            assert!(decode(dir.path(), g, &serde_json::to_vec(&plan).unwrap()).is_err());
        }
    }
}

#[cfg(test)]
#[test]
fn final_image_checks_reject_invalid_manifest_with_intact_slots() {
    use ReplicationUnit::{Differential, Log, Page};
    for unit in [Page, Log, Differential] {
        for len in [0, PAGE, PAGE + 1] {
            let dir = tempfile::tempdir().unwrap();
            let g = Generation {
                unit,
                number: 1,
                policy: super::Replication::Majority3,
            };
            let data = vec![42; len];
            let envelope = stage(&PartDirectory::pin(dir.path()).unwrap(), g, None, &data).unwrap();
            assert_eq!(decode(dir.path(), g, &envelope).unwrap().bytes, data);
            let mut plan: Manifest = serde_json::from_slice(&envelope).unwrap();
            plan.crc ^= 1;
            assert!(decode(dir.path(), g, &serde_json::to_vec(&plan).unwrap()).is_err());
            plan.crc ^= 1;
            plan.length += 1;
            assert!(decode(dir.path(), g, &serde_json::to_vec(&plan).unwrap()).is_err());
        }
    }
}

#[cfg(all(test, unix))]
#[test]
fn staging_writes_stay_with_open_directory() -> io::Result<()> {
    use std::io::Write;
    let root = tempfile::tempdir()?;
    let name = root.path().join("stage");
    let moved = root.path().join("moved");
    fs::create_dir(&name)?;
    let held = PartDirectory::pin(&name)?;
    assert!(held.matches_path(&name)?);
    fs::rename(&name, &moved)?;
    fs::create_dir(&name)?;
    assert!(!held.matches_path(&name)?);
    held.create_manifest(0)?.write_all(b"m")?;
    assert!(held.create_manifest(0).is_err());
    held.create(&part_name(0, 0))?.write_all(b"x")?;
    fs::write(path(&name, 0, 0), b"y")?;
    assert_eq!(held.read(0, 0, 1), Some(vec![b'x']));
    held.remove(0, 0)?;
    held.sync()?;
    assert_eq!(fs::read(moved.join("0"))?, b"m");
    assert!(!name.join("0").exists());
    assert!(!path(&moved, 0, 0).exists());
    assert_eq!(fs::read(path(&name, 0, 0))?, b"y");
    Ok(())
}

#[cfg(all(test, target_os = "linux"))]
#[test]
fn publish_never_replaces_an_existing_directory() -> io::Result<()> {
    let tmp = tempfile::tempdir()?;
    let parent = File::open(tmp.path())?;
    let stage = tmp.path().join("stage");
    let target = tmp.path().join("published");
    fs::create_dir(&stage)?;
    fs::create_dir(&target)?;
    let held = PartDirectory::pin(&stage)?;
    let err = held.publish_new(&parent, &stage, "published").unwrap_err();
    let super::BarrierError::Lost(error) = err else {
        panic!("rename failure must be uncertain")
    };
    assert_eq!(error.kind(), io::ErrorKind::AlreadyExists);
    assert!(held.matches_path(&stage)?);
    fs::remove_dir(&target)?;
    held.publish_new(&parent, &stage, "published").unwrap();
    held.verify_at(&parent, "published".as_ref())?;
    fs::rename(&target, &stage)?;
    fs::create_dir(&target)?;
    assert!(held.verify_at(&parent, "published".as_ref()).is_err());
    assert!(matches!(
        held.publish_new(&parent, &target, "new"),
        Err(super::BarrierError::Ordinary(_))
    ));
    Ok(())
}

#[cfg(all(test, target_os = "linux"))]
#[test]
fn cleanup_stays_pinned_after_lookup() -> io::Result<()> {
    let root = tempfile::tempdir()?;
    let parent = File::open(root.path())?;
    let stage = root.path().join("stage");
    let moved = root.path().join("moved");
    fs::create_dir(&stage)?;
    let live = root.path().join("live");
    fs::write(&live, b"live")?;
    fs::hard_link(&live, stage.join("part-0-0"))?;
    std::os::unix::fs::symlink(&live, stage.join("link"))?;
    let held = PartDirectory::pin(&stage)?;
    held.verify_at(&parent, "stage".as_ref())?;
    fs::rename(&stage, &moved)?;
    fs::create_dir(&stage)?;
    fs::write(stage.join("part-0-0"), b"replacement")?;
    held.unlink_children()?;
    assert!(held.verify_at(&parent, "stage".as_ref()).is_err());
    assert!(fs::read_dir(moved)?.next().is_none());
    assert_eq!(fs::read(live)?, b"live");
    assert_eq!(fs::read(stage.join("part-0-0"))?, b"replacement");
    Ok(())
}

#[cfg(all(test, target_os = "linux"))]
#[test]
fn cleanup_never_recurses() -> io::Result<()> {
    let root = tempfile::tempdir()?;
    let parent = File::open(root.path())?;
    let stage = root.path().join("stage");
    fs::create_dir_all(stage.join("nested"))?;
    fs::write(stage.join("nested/data"), b"data")?;
    let held = PartDirectory::pin(&stage)?;
    assert!(held.cleanup_at(&parent, "stage".as_ref()).is_err());
    assert_eq!(fs::read(stage.join("nested/data"))?, b"data");
    Ok(())
}

#[cfg(all(test, unix))]
#[test]
fn delayed_manifest_write_after_name_reuse() -> io::Result<()> {
    use std::io::Write;
    let root = tempfile::tempdir()?;
    let pinned = PartDirectory::pin(root.path())?;
    let mut old = pinned.create_manifest(0)?;
    let path = root.path().join("0");
    fs::remove_file(&path)?;
    let mut new = pinned.create_manifest(0)?;
    new.write_all(b"fresh")?;
    new.sync_all()?;
    old.write_all(b"abandoned")?;
    old.sync_all()?;
    assert_eq!(fs::read(path)?, b"fresh");
    Ok(())
}

#[test]
fn stage_permissions_require_owner_device_and_private_access() {
    for mode in 0..=0o777 {
        let allowed = |parent, owner| replica::stage_permissions(1, parent, 10, owner, mode);
        assert_eq!(allowed(1, 10), mode == 0o700);
        assert!(!allowed(2, 10));
        assert!(!allowed(1, 11));
    }
}

#[cfg(all(test, target_os = "linux"))]
#[test]
fn stage_gate_rejects_nonempty_public_and_replaced_directories() -> io::Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let tmp = tempfile::tempdir()?;
    let root = File::open(tmp.path())?;
    let path = tmp.path().join("stage");
    fs::create_dir(&path)?;
    let stage = PartDirectory::pin_at(&root, "stage".as_ref())?;
    // With host I/O enabled, Miri can report a virtual effective uid while
    // fstat returns the real owner of the directory this test just created.
    // Do not weaken the production ownership check or accept this as a pass.
    #[cfg(miri)]
    if rustix::fs::fstat(&stage.0)?.st_uid != rustix::process::geteuid().as_raw() {
        return Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "unsupported operation: Miri effective uid differs from the new directory owner",
        ));
    }
    let check = || stage.verify_empty_stage(&root, "stage".as_ref());
    fs::set_permissions(&path, fs::Permissions::from_mode(0o755))?;
    assert!(check().is_err());
    fs::set_permissions(&path, fs::Permissions::from_mode(0o700))?;
    check()?;
    fs::write(path.join("marker"), b"keep")?;
    assert!(check().is_err());
    assert_eq!(fs::read(path.join("marker"))?, b"keep");
    fs::remove_file(path.join("marker"))?;
    fs::rename(&path, tmp.path().join("moved"))?;
    fs::create_dir(&path)?;
    assert!(check().is_err());
    Ok(())
}

#[cfg(all(test, target_os = "linux"))]
#[test]
fn sweep_stops_on_unlink_error_with_or_without_effect() -> io::Result<()> {
    use rustix::fs::{AtFlags, unlinkat};
    for applied in [false, true] {
        let tmp = tempfile::tempdir()?;
        let old = tmp.path().join("old");
        let active = tmp.path().join("active");
        fs::create_dir(&old)?;
        fs::create_dir(&active)?;
        for i in ["0", "1", "2"] {
            fs::write(active.join(i), i)?;
            fs::hard_link(active.join(i), old.join(i))?;
        }
        let pinned = PartDirectory::pin(&old)?;
        let mut calls = 0;
        let result = pinned.sweep_children(|child| {
            calls += 1;
            assert!(calls <= 2);
            if calls == 1 || applied {
                unlinkat(&pinned.0, child, AtFlags::empty())?;
            }
            if calls == 2 {
                return Err(io::Error::other("injected unlink error"));
            }
            Ok(())
        });
        assert_eq!(result.unwrap_err().to_string(), "injected unlink error");
        assert_eq!(calls, 2);
        assert_eq!(fs::read_dir(&old)?.count(), if applied { 1 } else { 2 });
        for i in ["0", "1", "2"] {
            assert_eq!(fs::read(active.join(i))?, i.as_bytes());
        }
        pinned.unlink_children()?;
        assert!(fs::read_dir(&old)?.next().is_none());
    }
    Ok(())
}

#[test]
fn reopen_after_each_persistent_slot_fault() -> io::Result<()> {
    use super::{ReplicatedBytes, Replication};
    for policy in [Replication::Majority3, Replication::Majority5] {
        for unit in [
            ReplicationUnit::Page,
            ReplicationUnit::Log,
            ReplicationUnit::Differential,
        ] {
            let tmp = tempfile::tempdir()?;
            let bytes = vec![42; PAGE + 7];
            let db = ReplicatedBytes::create_with_unit(tmp.path(), policy, unit, &bytes)?;
            let dir = tmp.path().join(db.current.name());
            let minimum = db.generation();
            drop(db);
            for slot in 0..policy.width() / 2 {
                for file in [path(&dir, 0, slot), dir.join(slot.to_string())] {
                    let mut content = fs::read(&file)?;
                    content[0] ^= 1;
                    fs::write(&file, content)?;
                    let check = || -> io::Result<()> {
                        let db = ReplicatedBytes::open_at_least(tmp.path(), minimum)?;
                        assert_eq!(db.generation(), minimum);
                        assert_eq!(db.read()?, bytes);
                        Ok(())
                    };
                    check()?;
                    fs::write(&file, [])?;
                    check()?;
                    fs::remove_file(file)?;
                    check()?;
                }
            }
        }
    }
    Ok(())
}

#[test]
fn update_after_damage_replaces_bad_link_candidates() -> io::Result<()> {
    use super::{ReplicatedBytes, Replication};
    for policy in [Replication::Majority3, Replication::Majority5] {
        for unit in [
            ReplicationUnit::Page,
            ReplicationUnit::Log,
            ReplicationUnit::Differential,
        ] {
            let tmp = tempfile::tempdir()?;
            let mut bytes = vec![42; PAGE + 7];
            let db = ReplicatedBytes::create_with_unit(tmp.path(), policy, unit, &bytes)?;
            let dir = tmp.path().join(db.current.name());
            let old = db.generation();
            drop(db);
            let expected = fs::read(path(&dir, 0, 0))?;
            let mut corrupt = expected.clone();
            corrupt[0] ^= 1;
            fs::write(path(&dir, 0, 0), corrupt)?;
            fs::remove_file(dir.join("0"))?;
            if policy.width() == 5 {
                fs::remove_file(path(&dir, 0, 1))?;
                fs::write(dir.join("1"), [])?;
            }
            let mut db = ReplicatedBytes::open_at_least(tmp.path(), old)?;
            bytes[PAGE] ^= 1;
            db.write(&bytes)?;
            assert_eq!(db.generation(), old + 1);
            let next = tmp.path().join(db.current.name());
            for slot in 0..policy.width() {
                assert_eq!(fs::read(path(&next, 0, slot))?, expected);
            }
            drop(db);
            assert_eq!(
                ReplicatedBytes::open_at_least(tmp.path(), old + 1)?.read()?,
                bytes
            );
        }
    }
    Ok(())
}

#[test]
fn repair_discards_prior_history_and_rebuilds_all_copies() -> io::Result<()> {
    use super::{ReplicatedBytes, Replication};
    for policy in [Replication::Majority3, Replication::Majority5] {
        for unit in [ReplicationUnit::Log, ReplicationUnit::Differential] {
            let tmp = tempfile::tempdir()?;
            let mut db = ReplicatedBytes::create_with_unit(tmp.path(), policy, unit, b"base")?;
            db.write(b"best")?;
            let old = db.generation();
            let dir = tmp.path().join(db.current.name());
            let PinnedEnvelope(parts, manifest) = db.envelope()?;
            assert!(decode_pinned(&parts, db.current, &manifest)?.blocks.len() > 1);
            drop(parts);
            drop(db);
            for slot in 0..policy.width() / 2 {
                fs::remove_file(dir.join(slot.to_string()))?;
                fs::remove_file(path(&dir, 0, slot))?;
            }
            let mut db = ReplicatedBytes::open_at_least(tmp.path(), old)?;
            db.repair()?;
            assert_eq!(db.generation(), old + 1);
            assert_eq!(db.unit(), unit);
            let PinnedEnvelope(parts, manifest) = db.envelope()?;
            let image = decode_pinned(&parts, db.current, &manifest)?;
            assert_eq!(image.blocks, [b"best".to_vec()]);
            assert_eq!(image.plan.parts[0].origin, old + 1);
            let next = tmp.path().join(db.current.name());
            let frame = fs::read(path(&next, 0, 0))?;
            for slot in 0..policy.width() {
                assert_eq!(fs::read(path(&next, 0, slot))?, frame);
                assert!(next.join(slot.to_string()).is_file());
            }
            drop(parts);
            drop(db);
            assert_eq!(
                ReplicatedBytes::open_at_least(tmp.path(), old + 1)?.read()?,
                b"best"
            );
        }
    }
    Ok(())
}

#[test]
fn uncertain_update_then_damage_and_repair() -> io::Result<()> {
    use super::{FAIL_PARENT, ReplicatedBytes, Replication};
    for unit in [ReplicationUnit::Log, ReplicationUnit::Differential] {
        for policy in [Replication::Majority3, Replication::Majority5] {
            let tmp = tempfile::tempdir()?;
            let mut db = ReplicatedBytes::create_with_unit(tmp.path(), policy, unit, b"old")?;
            FAIL_PARENT.set(Some("sync"));
            let err = db.write(b"new").unwrap_err();
            assert!(err.get_ref().unwrap().is::<crate::SaveOutcomeUnknown>());
            assert!(db.repair().is_err());
            drop(db);
            let mut db = ReplicatedBytes::open(tmp.path())?;
            assert_eq!(db.generation(), 2);
            let dir = tmp.path().join(db.current.name());
            for i in 0..policy.width() / 2 {
                fs::remove_file(path(&dir, 1, i))?;
            }
            assert_eq!(db.read()?, b"new");
            db.repair()?;
            assert_eq!(db.generation(), 3);
            let fresh = tmp.path().join(db.current.name());
            drop(db);
            for i in 0..policy.width() / 2 {
                fs::remove_file(path(&fresh, 0, policy.width() - 1 - i))?;
            }
            let mut db = ReplicatedBytes::open_at_least(tmp.path(), 3)?;
            assert_eq!(db.read()?, b"new");
            db.write(b"")?;
            drop(db);
            assert_eq!(ReplicatedBytes::open_at_least(tmp.path(), 4)?.read()?, b"");
        }
    }
    Ok(())
}
