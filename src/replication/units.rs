//! Each committed directory contains all its own names. Reuse is limited
//! to immutable files in the same slot at the same logical position.
use super::{Generation, invalid};
use crate::folding::Input;
use persist_collections_proof_kernel::replica;
use serde::{Deserialize, Serialize};
use std::{
    fs,
    fs::File,
    io::{self, Read},
    path::Path,
};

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

fn path(dir: &Path, i: usize, slot: usize) -> std::path::PathBuf {
    dir.join(format!("part-{i}-{slot}"))
}
fn frame(origin: u64, i: usize, data: &[u8]) -> Vec<u8> {
    let mut buf = Vec::with_capacity(16 + data.len());
    buf.extend(origin.to_le_bytes());
    buf.extend((i as u64).to_le_bytes());
    buf.extend(data);
    buf
}
fn load(path: &Path, len: usize) -> Option<Vec<u8>> {
    let meta = fs::symlink_metadata(path).ok()?;
    if !meta.is_file() || meta.len() != len as u64 {
        return None;
    }
    let mut bytes = Vec::new();
    File::open(path)
        .ok()?
        .take(len as u64)
        .read_to_end(&mut bytes)
        .ok()?;
    (bytes.len() == len).then_some(bytes)
}

fn decode(dir: &Path, g: Generation, manifest: &[u8]) -> io::Result<Image> {
    use ReplicationUnit::*;
    let plan: Manifest = serde_json::from_slice(manifest)?;
    let n = plan.parts.len();
    match g.unit {
        Page if n == plan.length.div_ceil(PAGE) => (),
        Log if (1..=MAX_EDITS + 1).contains(&n) => (),
        Differential if (1..=2).contains(&n) => (),
        _ => return Err(invalid()),
    }
    let mut blocks = Vec::new();
    let mut bytes = Vec::new();
    for (i, e) in plan.parts.iter().enumerate() {
        if e.origin == 0 || e.origin > g.number {
            return Err(invalid());
        }
        let len = e.length.checked_add(16).ok_or_else(invalid)?;
        let slots: Vec<_> = (0..g.policy.width())
            .map(|s| load(&path(dir, i, s), len))
            .collect();
        let block = g
            .policy
            .select(&slots)?
            .strip_prefix(frame(e.origin, i, &[]).as_slice())
            .ok_or_else(invalid)?;
        if crc32fast::hash(block) != e.crc {
            return Err(invalid());
        }
        if g.unit == Page || i == 0 {
            if e.left != 0
                || e.right != 0
                || (g.unit == Page && block.len() != PAGE.min(plan.length - i * PAGE))
            {
                return Err(invalid());
            }
            bytes.extend_from_slice(block);
        } else {
            let end = bytes.len().checked_sub(e.right).ok_or_else(invalid)?;
            if e.left > end || e.origin <= plan.parts[i - 1].origin {
                return Err(invalid());
            }
            bytes.splice(e.left..end, block.iter().copied());
        }
        blocks.push(block.to_vec());
    }
    if bytes.len() != plan.length || crc32fast::hash(&bytes) != plan.crc {
        return Err(invalid());
    }
    Ok(Image {
        plan,
        blocks,
        bytes,
    })
}

pub(super) fn read(dir: &Path, g: Generation, envelope: Vec<u8>) -> io::Result<Vec<u8>> {
    if g.unit == ReplicationUnit::Whole {
        Ok(envelope)
    } else {
        Ok(decode(dir, g, &envelope)?.bytes)
    }
}

pub(super) fn edit<'a>(old: &[u8], new: &'a [u8]) -> (usize, usize, &'a [u8]) {
    let left = replica::matched(Input(old.iter().copied().zip(new.iter().copied())));
    let right = replica::matched(Input(
        old[left..]
            .iter()
            .rev()
            .copied()
            .zip(new[left..].iter().rev().copied()),
    ));
    let (start, end) =
        replica::bounds(old.len(), new.len(), left, right).expect("disjoint matched slices");
    (start, right, &new[start..end])
}

pub(super) fn stage(
    dir: &Path,
    next: Generation,
    prior: Option<(&Path, Generation, Vec<u8>)>,
    bytes: &[u8],
) -> io::Result<Vec<u8>> {
    use ReplicationUnit::*;
    let previous = prior
        .map(|(p, g, m)| decode(p, g, &m).map(|image| (p, image)))
        .transpose()?;
    let mut plan = Manifest {
        length: bytes.len(),
        crc: crc32fast::hash(bytes),
        parts: vec![],
    };
    let mut emit = |left: usize, right: usize, block: &[u8]| -> io::Result<()> {
        let i = plan.parts.len();
        let reuse = previous.as_ref().filter(|(_, img)| {
            img.blocks.get(i).is_some_and(|b| b == block)
                && img.plan.parts[i].left == left
                && img.plan.parts[i].right == right
        });
        let origin = reuse.map_or(next.number, |(_, img)| img.plan.parts[i].origin);
        let expected = frame(origin, i, block);
        for slot in 0..next.policy.width() {
            let dest = path(dir, i, slot);
            if let Some((base, _)) = reuse
                && fs::hard_link(path(base, i, slot), &dest).is_ok()
            {
                if load(&dest, expected.len()).as_ref() == Some(&expected) {
                    continue;
                }
                fs::remove_file(&dest)?;
            }
            let mut file = File::create_new(dest)?;
            crate::byte_writer::exact(&mut file, &expected)?;
            #[cfg(test)]
            super::cut("part");
            file.sync_all()?;
        }
        plan.parts.push(Entry {
            origin,
            length: block.len(),
            crc: crc32fast::hash(block),
            left,
            right,
        });
        Ok(())
    };
    match (next.unit, &previous) {
        (Page, _) => {
            for chunk in bytes.chunks(PAGE) {
                emit(0, 0, chunk)?
            }
        }
        (Log, Some((_, image))) if image.blocks.len() <= MAX_EDITS => {
            for (entry, block) in image.plan.parts.iter().zip(&image.blocks) {
                emit(entry.left, entry.right, block)?
            }
            let (l, r, b) = edit(&image.bytes, bytes);
            emit(l, r, b)?;
        }
        (Differential, Some((_, image))) if !image.blocks[0].is_empty() => {
            let base = &image.blocks[0];
            emit(0, 0, base)?;
            let (l, r, b) = edit(base, bytes);
            emit(l, r, b)?;
        }
        _ => emit(0, 0, bytes)?,
    }
    Ok(serde_json::to_vec(&plan)?)
}

/// Measure the actual contiguous edit, touched pages, and retained base/log.
pub(super) fn observe(
    dir: &Path,
    g: Generation,
    envelope: Vec<u8>,
    next: &[u8],
) -> io::Result<super::optimizer::Sample> {
    let (old, delta, history, depth) = match g.unit {
        ReplicationUnit::Whole => (envelope, None, 0, 0),
        unit => {
            let image = decode(dir, g, &envelope)?;
            let delta = (unit == ReplicationUnit::Differential && !image.blocks[0].is_empty())
                .then(|| (image.blocks[0].len(), edit(&image.blocks[0], next).2.len()));
            let history = image.blocks.iter().map(Vec::len).sum();
            (image.bytes, delta, history, image.blocks.len())
        }
    };
    let (start, _, body) = edit(&old, next);
    let comparisons = next.chunks(PAGE).enumerate().map(|(i, page)| {
        let pos = i * PAGE;
        old.get(pos..)
            .and_then(|tail| tail.chunks(PAGE).next())
            .is_some_and(|before| {
                let matched =
                    replica::matched(Input(before.iter().copied().zip(page.iter().copied())));
                replica::equal_len(before.len(), page.len(), matched)
            })
    });
    let touched = replica::touched(Input(comparisons)) as usize;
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
            let (l, r, body) = edit(a, b);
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
