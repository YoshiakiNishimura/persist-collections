//! Ephemeral demand, durable data. A live transaction pins its starting arena
//! and signals writers to append a delta before each ordinary manifest.
//! A compacted root bridges to the pinned arena with an empty delta.
use super::*;
use std::collections::{BTreeMap, BTreeSet};

const MAGIC: &[u8; 8] = b"PCDELTA1";
const FOOTER: usize = 40;

pub(super) fn subscribe(dir: &Path) -> io::Result<File> {
    let f = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(dir.join("history.lock"))?;
    f.lock_shared()?;
    Ok(f)
}

pub(super) struct Journal(Option<Vec<u8>>);
impl Journal {
    pub fn start<K>(dir: &Path, base: &State<K>) -> io::Result<Self> {
        let f = match OpenOptions::new()
            .read(true)
            .write(true)
            .open(dir.join("history.lock"))
        {
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Self(None)),
            x => x?,
        };
        match f.try_lock() {
            Ok(()) => Ok(Self(None)),
            Err(fs::TryLockError::Error(e)) => Err(e),
            Err(fs::TryLockError::WouldBlock) => {
                let mut b = Vec::new();
                b.extend(base.generation.to_le_bytes());
                b.extend(base.arena.to_le_bytes());
                b.extend(base.manifest.to_le_bytes());
                Ok(Self(Some(b)))
            }
        }
    }
    pub fn record<K: Serialize, V: Serialize, F: SnapshotFormat>(
        &mut self,
        key: &K,
        old: Option<&V>,
        new: Option<&V>,
    ) -> io::Result<()> {
        if let Some(b) = &mut self.0 {
            let at = b.len();
            b.extend([0; 8]);
            F::encode(&mut *b, &(key, old, new))?;
            let n = (b.len() - at - 8) as u64;
            b[at..at + 8].copy_from_slice(&n.to_le_bytes());
        }
        Ok(())
    }
    pub fn lookup<K, V, F>(
        &mut self,
        pages: &PageWriter<F>,
        root: &Option<Link<K>>,
        key: &K,
        new: Option<&V>,
    ) -> io::Result<()>
    where
        K: Clone + Ord + Serialize + DeserializeOwned,
        V: Serialize + DeserializeOwned,
        F: SnapshotFormat,
    {
        if self.0.is_some() {
            let old: Option<V> = tree_get(&mut pages.reader()?, root.clone(), key)?;
            self.record::<K, V, F>(key, old.as_ref(), new)?;
        }
        Ok(())
    }
    pub fn finish<F>(self, pages: &mut PageWriter<F>) -> io::Result<()> {
        if let Some(mut b) = self.0 {
            let size = b.len() as u64 + 20;
            b.extend(size.to_le_bytes());
            b.extend(crc32(&b).to_le_bytes());
            b.extend(MAGIC);
            pages.file.seek(SeekFrom::Start(pages.tail))?;
            pages.file.write_all(&b)?;
            pages.tail = pages
                .tail
                .checked_add(size)
                .ok_or_else(|| invalid("history offset overflow"))?;
        }
        Ok(())
    }
}

fn read_delta(file: &mut File, end: u64) -> io::Result<Vec<u8>> {
    let err = || invalid("missing or corrupt change history");
    file.seek(SeekFrom::Start(end.checked_sub(20).ok_or_else(err)?))?;
    let mut trailer = [0; 20];
    file.read_exact(&mut trailer)?;
    let size = read_u64(&trailer[..8]);
    if &trailer[12..] != MAGIC || size < FOOTER as u64 || size > end {
        return Err(err());
    }
    file.seek(SeekFrom::Start(end - size))?;
    let mut bytes = Vec::new();
    file.take(size - 12).read_to_end(&mut bytes)?;
    if bytes.len() as u64 != size - 12 || crc32(&bytes) != read_u32(&trailer[8..12]) {
        return Err(err());
    }
    bytes.truncate(bytes.len() - 8);
    Ok(bytes)
}

pub(super) fn validate<K, V, F>(
    tree: &DurableBPlusTree<K, V, F>,
    base: &State<K>,
    points: &BTreeSet<K>,
    ranges: &[(K, K)],
) -> io::Result<()>
where
    K: Ord + DeserializeOwned,
    V: Eq + DeserializeOwned,
    F: SnapshotFormat,
{
    // Union overlapping scan intervals once. Membership then needs one
    // predecessor lookup even for a transaction with many range reads.
    let mut sorted: Vec<_> = ranges.iter().collect();
    sorted.sort_unstable();
    let mut intervals: Vec<(&K, &K)> = Vec::new();
    for (lo, hi) in sorted {
        if let Some((_, last)) = intervals.last_mut()
            && lo <= *last
        {
            *last = (*last).max(hi);
        } else {
            intervals.push((lo, hi));
        }
    }
    let mut net = BTreeMap::<K, (Option<V>, Option<V>)>::new();
    let mut arena = tree.state.arena;
    let mut end = tree.state.manifest;
    let mut generation = tree.state.generation;
    let mut file = File::open(page_path(&tree.directory, arena))?;
    while generation > base.generation {
        let bytes = read_delta(&mut file, end)?;
        let prev = read_u64(&bytes[..8]);
        let source = read_u32(&bytes[8..12]);
        let address = read_u64(&bytes[12..20]);
        let bridge = source != arena;
        if source > 1
            || prev < base.generation
            || generation.checked_sub(prev) != Some(1)
                && !(bridge && generation.checked_sub(prev) == Some(2))
            || (!bridge && address >= end)
            || (bridge && bytes.len() != 20)
        {
            return Err(invalid("invalid history link"));
        }
        let mut data = &bytes[20..];
        // Traverse generations backwards but replay repeated writes within
        // each generation forwards to retain the first before and last after.
        let mut batch = BTreeMap::<K, (Option<V>, Option<V>)>::new();
        while !data.is_empty() {
            let bad = || invalid("invalid delta length");
            let n = usize::try_from(read_u64(data.get(..8).ok_or_else(bad)?)).map_err(|_| bad())?;
            let (record, rest) = data[8..].split_at_checked(n).ok_or_else(bad)?;
            data = rest;
            let (k, old, new): (K, Option<V>, Option<V>) = F::decode(record)?;
            let n = intervals.partition_point(|(lo, _)| *lo <= &k);
            if points.contains(&k) || n > 0 && &k <= intervals[n - 1].1 {
                batch.entry(k).or_insert((old, None)).1 = new;
            }
        }
        for (key, (old, new)) in batch {
            net.entry(key).or_insert((None, new)).0 = old;
        }
        generation = prev;
        arena = source;
        end = address;
        if bridge && generation > base.generation {
            file = File::open(page_path(&tree.directory, arena))?;
        }
    }
    if arena != base.arena || end != base.manifest {
        return Err(invalid("history does not reach snapshot"));
    }
    if net.values().any(|(a, b)| a != b) {
        return Err(io::Error::new(
            io::ErrorKind::WouldBlock,
            "history conflict",
        ));
    }
    Ok(())
}
