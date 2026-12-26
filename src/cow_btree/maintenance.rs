use super::*;
use persist_collections_proof_kernel::{
    Frame, Frontier, GapCursor, WalkStorage, allocate, compact_target, live_frame, reclaim_gap,
    relocate_link, valid_row, walk_pages,
};
use std::{collections::BTreeMap, fs};

const MAX_GAPS: usize = 4096;

#[cfg(all(test, unix))]
thread_local! {
    static RESERVATIONS: std::cell::RefCell<Option<Vec<(u64,u64)>>> = const { std::cell::RefCell::new(None) };
}

#[derive(Clone, Serialize, Deserialize)]
pub(super) struct Extent {
    pub(super) start: u64,
    pub(super) end: u64,
}

impl Root {
    pub(super) fn page_name(&self) -> &'static str {
        if self.alternate { ALTERNATE } else { PAGES }
    }
    pub(super) fn validate_space(&self) -> io::Result<()> {
        if (self.version == VERSION && (self.alternate || !self.free.is_empty()))
            || self.free.len() > MAX_GAPS
        {
            return Err(invalid("invalid allocation metadata"));
        }
        let mut prev = 0;
        for g in &self.free {
            if g.start < prev || g.start >= g.end || g.end > self.end {
                return Err(invalid("invalid free extent"));
            }
            prev = g.end;
        }
        Ok(())
    }
}

impl<F> Pages<F> {
    // Retired pages cannot be reused until a later reclaim publishes their gaps.
    pub(super) fn allocate(&mut self, lower: u64, size: u64) -> io::Result<u64> {
        let mut cursor = Cursor {
            free: &mut self.free,
            index: 0,
        };
        let (offset, tail) = allocate(&mut cursor, self.tail, lower, size)
            .ok_or_else(|| invalid("page offset overflow"))?;
        #[cfg(all(test, unix))]
        RESERVATIONS.with_borrow_mut(|log| {
            if let Some(entries) = log {
                entries.push((offset, offset + size));
            }
        });
        self.tail = tail;
        Ok(offset)
    }
}

struct Cursor<'a> {
    free: &'a mut Vec<Extent>,
    index: usize,
}

impl GapCursor for Cursor<'_> {
    fn advance(&mut self) -> Option<(u64, u64)> {
        let gap = self.free.get(self.index)?;
        self.index += 1;
        Some((gap.start, gap.end))
    }

    fn consume(&mut self, remaining_start: Option<u64>) {
        let i = self.index - 1;
        if let Some(start) = remaining_start {
            self.free[i].start = start;
        } else {
            self.free.remove(i);
        }
    }
}

pub(super) fn sync_directory(dir: &Path) -> io::Result<()> {
    #[cfg(unix)]
    {
        File::open(dir)?.sync_all()
    }
    #[cfg(not(unix))]
    {
        let _ = dir;
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "maintenance requires directory sync",
        ))
    }
}

pub(super) fn checkpoint(_stage: &str) {
    #[cfg(test)]
    if std::env::var("COW_CRASH_STAGE").as_deref() == Ok(_stage) {
        std::process::exit(86);
    }
}

// Only the standard-library primitives and checked file read stay outside
// extraction. Frontier owns duplicate detection and child scheduling.
struct LiveSource<'a, F> {
    src: &'a mut Pages<F>,
    last: u64,
    next_id: u64,
}

impl<F: SnapshotFormat> WalkStorage for LiveSource<'_, F> {
    type Link = Link<u64, u64>;
    type Map = BTreeMap<u64, u64>;
    type Error = io::Error;

    fn pop(stack: &mut Vec<Self::Link>) -> Option<Self::Link> {
        stack.pop()
    }

    fn insert(map: &mut Self::Map, start: u64, end: u64) -> Option<u64> {
        map.insert(start, end)
    }

    fn duplicate() -> Self::Error {
        invalid("duplicate live page")
    }

    fn read(&mut self, link: Self::Link) -> io::Result<Frame<Self::Link>> {
        let (page, frame_end) = self.src.read_at(link.address)?;
        crate::bptree::validate_page(&page, link.first)?;
        let (start, end) = live_frame(link.address, frame_end, self.src.end)
            .ok_or_else(|| invalid("invalid live frame bounds"))?;
        let children = match page {
            Page::Branch(children) => Some(children),
            Page::Leaf(rows) => {
                for (id, _) in rows {
                    if !valid_row(self.last, id, self.next_id) {
                        return Err(invalid("invalid record order"));
                    }
                    self.last = id;
                }
                None
            }
        };
        Ok(Frame {
            start,
            end,
            children,
        })
    }
}

impl<F: SnapshotFormat> Tree<'_, F> {
    pub(super) fn save_root(&self) -> io::Result<()> {
        checkpoint("before-root");
        FileSnapshot::<Checked<Json>>::new(self.directory.join("root"))?.save_value(&self.root)?;
        checkpoint("after-root");
        Ok(())
    }

    // Pin the visible root under the store lock before discarding older candidates.
    fn prepare(&mut self) -> io::Result<()> {
        sync_directory(self.directory)?;
        if self.root.version == VERSION {
            match fs::symlink_metadata(self.directory.join(ALTERNATE)) {
                Err(e) if e.kind() == io::ErrorKind::NotFound => (),
                Err(e) => return Err(e),
                Ok(_) => return Err(invalid("alternate file already exists")),
            }
            self.root.version = MAINTAINED;
            self.save_root()?;
        }
        Ok(())
    }

    // Unreachable bytes can contain torn frames. Never parse them.
    fn live(&self, src: &mut Pages<F>) -> io::Result<BTreeMap<u64, u64>> {
        let mut walk = Frontier {
            source: LiveSource {
                src,
                last: 0,
                next_id: self.root.next_id,
            },
            stack: Vec::from_iter(self.root.tree),
            live: BTreeMap::new(),
        };
        walk_pages(&mut walk)?;
        let live = walk.live;
        let mut cursor = 0;
        for (&start, &end) in &live {
            if start < cursor {
                return Err(invalid("overlapping pages"));
            }
            cursor = end;
        }
        Ok(live)
    }

    pub fn reclaim(mut self) -> io::Result<u64> {
        if !self.initialized {
            return Ok(0);
        }
        self.prepare()?;
        let mut src = self.writer()?;
        let mut cursor = 0;
        src.free.clear();
        for (start, end) in self
            .live(&mut src)?
            .into_iter()
            .chain([(src.tail, src.tail)])
        {
            if let Some((start, end)) = reclaim_gap(cursor, start, src.free.len() as u64) {
                src.free.push(Extent { start, end });
            }
            cursor = end;
        }
        let total = src.free.iter().map(|g| g.end - g.start).sum();
        let root = self.root.tree;
        self.publish(src, root)?;
        Ok(total)
    }

    pub fn compact(mut self) -> io::Result<u64> {
        if !self.initialized {
            return Ok(0);
        }
        self.prepare()?;
        let mut src = self.writer()?;
        let old = self.directory.join(self.root.page_name());
        let target = compact_target(self.root.alternate);
        let new = self.directory.join(if target { ALTERNATE } else { PAGES });
        // v2 reserves both names. The inactive one may contain an interrupted copy.
        match fs::remove_file(&new) {
            Err(e) if e.kind() != io::ErrorKind::NotFound => return Err(e),
            _ => (),
        }
        let file = OpenOptions::new().write(true).create_new(true).open(new)?;
        let mut dest = Pages::<F> {
            guarded: false,
            file,
            end: 0,
            tail: 0,
            free: Vec::new(),
            format: PhantomData,
        };
        let mut moved = BTreeMap::new();
        // Backward references make ascending physical order a child-first traversal.
        for address in self.live(&mut src)?.into_keys() {
            let mut page = src.read_page(address)?;
            if let Page::Branch(children) = &mut page {
                for child in children {
                    (child.first, child.address) =
                        relocate_link(child.first, moved.get(&child.address).copied(), dest.tail)
                            .ok_or_else(|| invalid("missing or non-backward relocation"))?;
                }
            }
            moved.insert(address, dest.write_page(None, page)?);
        }
        let mut root = self.root.tree;
        if let Some(link) = &mut root {
            (link.first, link.address) =
                relocate_link(link.first, moved.get(&link.address).copied(), dest.tail)
                    .ok_or_else(|| invalid("missing or non-backward relocation"))?;
        }
        let saved = src.tail.saturating_sub(dest.tail);
        drop(src);
        dest.file.sync_all()?;
        sync_directory(self.directory)?;
        checkpoint("copy-synced");
        self.root.alternate = target;
        let directory = self.directory;
        self.publish(dest, root)?;
        // Publication succeeded. Retry any failed cleanup on the next compaction.
        if fs::remove_file(old).is_ok() {
            let _ = sync_directory(directory);
        }
        checkpoint("cleanup");
        Ok(saved)
    }
}

#[cfg(test)]
mod collection_tests {
    use super::*;
    use persist_collections_proof_kernel::queue_children;

    #[test]
    fn stack_matches_top_first_model_for_all_fanouts() {
        for count in 0..=16 {
            let mut stack = vec![Link {
                first: 90,
                address: u64::MAX,
            }];
            let children: Vec<_> = (0..count)
                .map(|i| Link {
                    first: i + 1,
                    address: 100 - i,
                })
                .collect();
            queue_children(&mut stack, &children, children.len());
            for expected in children {
                let link = LiveSource::<Json>::pop(&mut stack).unwrap();
                assert_eq!(
                    (link.first, link.address),
                    (expected.first, expected.address)
                );
            }
            assert_eq!(
                LiveSource::<Json>::pop(&mut stack).unwrap().address,
                u64::MAX
            );
            assert!(LiveSource::<Json>::pop(&mut stack).is_none());
        }
    }

    #[test]
    fn map_matches_sorted_pairs_through_splits_and_replacements() {
        let mut map = BTreeMap::new();
        let mut model = Vec::<(u64, u64)>::new();
        for (i, k) in [u64::MAX, 0, 1 << 63]
            .into_iter()
            .chain((0..1024).map(|i| i * 73 % 509))
            .enumerate()
        {
            let v = i as u64 + 1;
            let old = match model.binary_search_by_key(&k, |p| p.0) {
                Ok(at) => Some(std::mem::replace(&mut model[at].1, v)),
                Err(at) => {
                    model.insert(at, (k, v));
                    None
                }
            };
            assert_eq!(LiveSource::<Json>::insert(&mut map, k, v), old);
            assert!(map.iter().map(|(&k, &v)| (k, v)).eq(model.iter().copied()));
        }
    }

    #[test]
    fn duplicate_stops_before_remaining_work() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        Tree::<Json>::open(dir.path(), "json")?.insert("live".into())?;
        let tree = Tree::<Json>::open(dir.path(), "json")?;
        let mut src = tree.reader()?;
        let root = tree.root.tree.unwrap();
        let mut walk = Frontier {
            source: LiveSource {
                src: &mut src,
                last: 0,
                next_id: tree.root.next_id,
            },
            stack: vec![root, root],
            live: BTreeMap::from([(root.address, 0)]),
        };
        let error = walk_pages(&mut walk).unwrap_err();
        assert_eq!(error.to_string(), "duplicate live page");
        assert_eq!(walk.stack.len(), 1);
        assert_eq!(walk.live[&root.address], tree.root.end);
        Ok(())
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::process::Command;

    fn open(dir: &Path) -> Tree<'_, Json> {
        Tree::open(dir, "json").unwrap()
    }
    fn rows(dir: &Path) -> (u64, Vec<(u64, String)>) {
        let tree = open(dir);
        let mut rows = Vec::new();
        tree.visit(1, u64::MAX, |id, text| {
            rows.push((id, text.to_owned()));
            Ok(())
        })
        .unwrap();
        (tree.root.next_id, rows)
    }

    #[test]
    fn reachable_frames_are_shared_or_reserved_by_this_edit() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path();
        let mut old = BTreeMap::new();
        let mut split = false;
        let mut promoted = false;
        let mut reused = false;
        let mut shared = false;
        for step in 0..=320 {
            if step > 0 && step % 40 == 0 {
                open(path).reclaim()?;
            }
            let tree = open(path);
            let end = tree.root.end;
            RESERVATIONS.set(Some(Vec::new()));
            match step {
                0..160 => assert_eq!(tree.insert(format!("row {step}"))?, step + 1),
                160 => assert!(!tree.delete(999)?),
                _ => assert!(tree.delete(step - 160)?),
            }
            let allocated = RESERVATIONS.take().unwrap();
            if step == 160 {
                assert!(allocated.is_empty());
            }
            // Two leaves, two branches and a new root.
            split |= allocated.len() == 5;
            for &(a, b) in &allocated {
                reused |= a < end;
                assert!(old.iter().all(|(&x, &y)| y <= a || b <= x));
            }
            let current = open(path);
            let live = current.live(&mut current.reader()?)?;
            for (&a, &b) in &live {
                let inherited = old.get(&a) == Some(&b);
                assert_ne!(inherited, allocated.contains(&(a, b)));
                shared |= inherited && !allocated.is_empty();
            }
            if let Some(root) = current.root.tree {
                promoted |= step > 160 && old.contains_key(&root.address);
            }
            old = live;
        }
        assert!(old.is_empty());
        assert!(split && promoted && reused && shared);
        Ok(())
    }

    #[test]
    fn repeated_publications_preserve_previous_root_frames() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path();
        let mut expected = BTreeMap::new();
        for id in 1..=36 {
            let value = format!("seed {id}");
            assert_eq!(open(path).insert(value.clone())?, id);
            expected.insert(id, value);
        }
        let mut reused = 0;
        for step in 0..48 {
            if step % 4 == 0 {
                open(path).reclaim()?;
            }
            let prior = open(path);
            let mut reader = prior.reader()?;
            let live = prior.live(&mut reader)?;
            let pages = path.join(prior.root.page_name());
            let before = fs::read(&pages)?;
            if step % 3 == 0 {
                let key = expected.pop_first().unwrap().0;
                assert!(open(path).delete(key)?);
            } else {
                let value = format!("update {step}");
                let id = open(path).insert(value.clone())?;
                expected.insert(id, value);
            }
            let after = fs::read(&pages)?;
            for (start, end) in live {
                let span = start as usize..end as usize;
                assert_eq!(&before[span.clone()], &after[span]);
            }
            if before != after[..before.len()] {
                reused += 1;
            }
            let current = open(path);
            let live = current.live(&mut current.reader()?)?;
            for gap in &current.root.free {
                assert!(live.iter().all(|(&a, &b)| b <= gap.start || gap.end <= a));
            }
            assert_eq!(
                rows(path).1,
                expected.clone().into_iter().collect::<Vec<_>>()
            );
        }
        assert!(reused >= 2);
        Ok(())
    }

    #[test]
    fn live_walk_keeps_only_reachable_frames_in_offset_order() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut tree = open(dir.path());
        let mut file = tree.writer()?;
        assert!(tree.live(&mut file)?.is_empty());
        let mut expected = BTreeMap::new();
        // Physical order disagrees with traversal order. A retired frame
        // sits between siblings, and an interrupted append follows the root.
        let mut write = |first, page, kept| -> io::Result<Link<u64, u64>> {
            let address = file.write_page(None, page)?;
            if kept {
                expected.insert(address, file.tail);
            }
            Ok(Link { first, address })
        };
        let right = write(3, Page::Leaf(vec![(3, "right".into())]), true)?;
        write(1, Page::Leaf(vec![(1, "old".into())]), false)?;
        let left = write(1, Page::Leaf(vec![(1, "left".into())]), true)?;
        let a = write(1, Page::Branch(vec![left]), true)?;
        let b = write(3, Page::Branch(vec![right]), true)?;
        let root = write(1, Page::Branch(vec![a, b]), true)?;
        tree.root.next_id = 4;
        tree.publish(file, Some(root))?;
        OpenOptions::new()
            .append(true)
            .open(dir.path().join(PAGES))?
            .write_all(&[0xff; 3])?;
        let tree = open(dir.path());
        let actual = tree.live(&mut tree.reader()?)?;
        assert_eq!(actual, expected);
        assert_eq!(
            tree.reclaim()?,
            fs::metadata(dir.path().join(PAGES))?.len()
                - expected.iter().map(|(a, b)| b - a).sum::<u64>()
        );
        Ok(())
    }

    #[test]
    fn damaged_live_child_aborts_before_reclaim_publication() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path();
        for i in 1..=24 {
            open(path).insert(i.to_string())?;
        }
        open(path).reclaim()?;
        let tree = open(path);
        let original = fs::read(path.join("root"))?;
        let Page::Branch(children) = tree.reader()?.read_page(tree.root.tree.unwrap().address)?
        else {
            panic!("expected split root");
        };
        // Fail after at least one child has already been recorded.
        let mut file = OpenOptions::new()
            .write(true)
            .open(path.join(tree.root.page_name()))?;
        file.seek(SeekFrom::Start(children.last().unwrap().address))?;
        file.write_all(&0u32.to_le_bytes())?;
        drop(file);
        assert_eq!(
            tree.reclaim().unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
        assert_eq!(fs::read(path.join("root"))?, original);
        Ok(())
    }

    #[test]
    fn crash_child() {
        let Some(path) = std::env::var_os("COW_TEST_STORE") else {
            return;
        };
        let tree = open(Path::new(&path));
        match std::env::var("COW_OPERATION").unwrap().as_str() {
            "insert" => {
                tree.insert("new".into()).unwrap();
            }
            "delete" => {
                assert!(tree.delete(1).unwrap());
            }
            "compact" => {
                tree.compact().unwrap();
            }
            "reclaim" => {
                tree.reclaim().unwrap();
            }
            _ => panic!(),
        }
    }

    #[test]
    fn restart_at_each_barrier() -> io::Result<()> {
        let template = tempfile::tempdir()?;
        let base = template.path();
        for id in 1..=42 {
            open(base).insert(format!("row {id}"))?;
        }
        assert!(open(base).delete(12)?);
        assert!(open(base).reclaim()? > 0);
        let before = rows(base);
        let original = fs::read(base.join(PAGES))?;
        for op in ["insert", "delete", "compact", "reclaim"] {
            let mut expected = before.clone();
            if op == "insert" {
                expected.1.push((expected.0, "new".into()));
                expected.0 += 1;
            }
            if op == "delete" {
                expected.1.remove(0);
            }
            let mut stages = Vec::new();
            if op != "reclaim" {
                stages.extend(["frame-header", "frame-partial", "branch-partial"]);
            }
            if op == "compact" {
                stages.push("copy-synced");
            }
            stages.extend(["pages-synced", "before-root", "after-root"]);
            if op == "compact" {
                stages.push("cleanup");
            }
            let mut cuts = Vec::new();
            let mut bounds = Vec::new();
            for stage in stages {
                let tmp = tempfile::tempdir()?;
                let dir = tmp.path();
                for name in [PAGES, "root"] {
                    fs::copy(base.join(name), dir.join(name))?;
                }
                let status = Command::new(std::env::current_exe()?)
                    .args(["--exact", "cow_btree::maintenance::tests::crash_child"])
                    .env("COW_TEST_STORE", dir)
                    .env("COW_OPERATION", op)
                    .env("COW_CRASH_STAGE", stage)
                    .output()?;
                assert_eq!(status.status.code(), Some(86), "{op}/{stage}: {status:?}");
                let published = matches!(stage, "after-root" | "cleanup");
                if matches!(op, "insert" | "delete") && stage == "frame-partial" {
                    let bytes = fs::read(dir.join(PAGES))?;
                    assert_eq!(bytes.len(), original.len());
                    assert_ne!(bytes, original);
                    // Simulate non-prefix persistence of the in-place write.
                    let torn: Vec<_> = bytes
                        .iter()
                        .zip(&original)
                        .enumerate()
                        .map(|(i, (a, b))| if i % 2 == 0 { *a } else { *b })
                        .collect();
                    fs::write(dir.join(PAGES), torn)?;
                    // Damage the whole first touched sector, including live neighbors,
                    // before open has a chance to replay the undo record.
                    let changed = bytes
                        .iter()
                        .zip(&original)
                        .position(|(x, y)| x != y)
                        .unwrap();
                    let start = changed / 4096 * 4096;
                    let mut damaged = fs::read(dir.join(PAGES))?;
                    let end = damaged.len().min(start + 4096);
                    damaged[start..end].fill(0);
                    fs::write(dir.join(PAGES), damaged)?;
                    let replicas = dir.join("pages.sector-undo/3");
                    if op == "insert" {
                        fs::remove_file(replicas.join("0"))?;
                    } else {
                        fs::write(replicas.join("2"), b"broken")?;
                    }
                }
                let observed = rows(dir);
                bounds.push((usize::from(stage == "cleanup"), usize::from(published)));
                assert_eq!(
                    &observed,
                    if published { &expected } else { &before },
                    "{op}/{stage}"
                );
                let mut outcomes = vec![observed];
                if stage == "after-root" {
                    // Model the other possible directory image at an interrupted rename barrier.
                    fs::copy(base.join("root"), dir.join("root"))?;
                    assert_eq!(rows(dir), before);
                }
                let recovered = rows(dir);
                if matches!(stage, "frame-partial" | "after-root") {
                    outcomes.push(recovered.clone());
                }
                cuts.push(outcomes);
                open(dir).reclaim()?;
                open(dir).compact()?;
                assert_eq!(rows(dir), recovered);
                assert_eq!(open(dir).insert("retry".into())?, recovered.0);
            }
            // A returned update raises the floor. Reopening must now give
            // exactly the new rows and allocation cursor.
            if matches!(op, "insert" | "delete") {
                let tmp = tempfile::tempdir()?;
                for name in [PAGES, "root"] {
                    fs::copy(base.join(name), tmp.path().join(name))?;
                }
                if op == "insert" {
                    open(tmp.path()).insert("new".into())?;
                } else {
                    assert!(open(tmp.path()).delete(1)?);
                }
                cuts.push(vec![rows(tmp.path())]);
                bounds.push((1, 1));
            }
            use crate::logical::typed::modal::recovery::RecoveryGraph;
            assert!(
                RecoveryGraph::from_versions(&cuts, &[before.clone(), expected], &bounds)
                    .unwrap()
                    .verified()
            );
        }
        Ok(())
    }
}

#[cfg(test)]
mod allocation_tests {
    use super::*;

    #[test]
    fn mixed_reservations_never_revisit_a_protected_or_new_byte() -> io::Result<()> {
        // Bits outside the two holes represent the union of protected roots.
        for seed in 0..64u64 {
            let mut pages = Pages::<Json> {
                guarded: false,
                file: tempfile::tempfile()?,
                end: 128,
                tail: 128,
                free: vec![
                    Extent { start: 8, end: 44 },
                    Extent {
                        start: 60,
                        end: 116,
                    },
                ],
                format: PhantomData,
            };
            let mut taken = vec![true; 128];
            taken[8..44].fill(false);
            taken[60..116].fill(false);
            for step in 0..96 {
                let size = 1 + (step * 7 + seed) % 23;
                let lower = if step % 5 == 0 {
                    pages.tail
                } else {
                    (seed + step * 11) % 65
                };
                let offset = pages.allocate(lower, size)?;
                assert!(offset >= lower);
                taken.resize(pages.tail as usize, false);
                let bytes = &mut taken[offset as usize..(offset + size) as usize];
                assert!(bytes.iter().all(|b| !b));
                bytes.fill(true);
                let mut remaining = taken.clone();
                for gap in &pages.free {
                    let span = &mut remaining[gap.start as usize..gap.end as usize];
                    assert!(span.iter().all(|b| !b));
                    span.fill(true);
                }
                assert!(remaining.iter().all(|b| *b));
            }
        }
        Ok(())
    }

    #[test]
    fn cursor_preserves_skipped_extents_and_checks_append_overflow() -> io::Result<()> {
        let mut pages = Pages::<Json> {
            guarded: false,
            file: tempfile::tempfile()?,
            end: 100,
            tail: 100,
            free: vec![
                Extent { start: 2, end: 12 },
                Extent { start: 20, end: 23 },
                Extent { start: 30, end: 40 },
                Extent { start: 55, end: 65 },
            ],
            format: PhantomData,
        };
        let gaps = |p: &Pages<Json>| p.free.iter().map(|g| (g.start, g.end)).collect::<Vec<_>>();
        assert_eq!(pages.allocate(10, 6)?, 30);
        assert_eq!(gaps(&pages), [(2, 12), (20, 23), (36, 40), (55, 65)]);
        assert_eq!(pages.allocate(10, 4)?, 36);
        assert_eq!(gaps(&pages), [(2, 12), (20, 23), (55, 65)]);
        assert_eq!(pages.tail, 100);
        assert_eq!(pages.allocate(0, 11)?, 100);
        assert_eq!(pages.tail, 111);
        assert!(pages.allocate(0, u64::MAX).is_err());
        assert_eq!(pages.tail, 111);
        assert_eq!(gaps(&pages), [(2, 12), (20, 23), (55, 65)]);
        Ok(())
    }
}
