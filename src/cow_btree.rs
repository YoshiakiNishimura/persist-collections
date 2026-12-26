use super::bptree::{BPlusTree, Link, Page, ReadPages, WritePages};
use crate::{Checked, FileSnapshot, Json, SnapshotFormat};
use persist_collections_proof_kernel::{
    FrameInput, FrameOutput, read_frame, valid_child, write_frame,
};
use serde::{Deserialize, Serialize};
#[cfg(test)]
use std::io::Write;
use std::{
    fs::{File, OpenOptions},
    io::{self, Read, Seek, SeekFrom},
    marker::PhantomData,
    path::Path,
};

const VERSION: u8 = 1;
const PAGES: &str = "pages";
const ALTERNATE: &str = "pages.alternate";
const MAINTAINED: u8 = 2;

mod maintenance;
use maintenance::{Extent, checkpoint, sync_directory};

#[derive(Deserialize, Serialize)]
struct Root {
    version: u8,
    codec: String,
    next_id: u64,
    end: u64,
    tree: Option<Link<u64, u64>>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    alternate: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    free: Vec<Extent>,
}

pub struct Tree<'a, F> {
    _lock: Option<crate::record_store::StoreLock>,
    directory: &'a Path,
    root: Root,
    initialized: bool,
    format: PhantomData<fn() -> F>,
}

impl<'a, F: SnapshotFormat> Tree<'a, F> {
    pub fn open_locked(directory: &'a Path, codec: &str) -> io::Result<Self> {
        let lock = crate::record_store::lock(&directory.join("store"), true)?;
        let mut tree = Self::open(directory, codec)?;
        tree._lock = Some(lock);
        Ok(tree)
    }

    pub(crate) fn load_records(&self) -> io::Result<crate::IdRecords> {
        let mut rows = Vec::new();
        self.visit(1, u64::MAX, |id, text| {
            rows.push(crate::IdRecord::from_parts(id, text.to_owned()));
            Ok(())
        })?;
        crate::IdRecords::from_parts(self.root.next_id, rows)
    }

    // The caller holds the directory's store lock throughout this view.
    pub(super) fn open(directory: &'a Path, codec: &str) -> io::Result<Self> {
        let manifest = FileSnapshot::<Checked<Json>>::new(directory.join("root"))?;
        let (root, initialized) = match manifest.read_value::<Root>() {
            Ok(root) => (root, true),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {
                if directory.join(PAGES).try_exists()?
                    || directory.join(ALTERNATE).try_exists()?
                    || directory.join("format").try_exists()?
                {
                    return Err(invalid(
                        "missing B+ tree root or directory belongs to a WAL store",
                    ));
                }
                (
                    Root {
                        version: VERSION,
                        codec: codec.into(),
                        next_id: 1,
                        end: 0,
                        tree: None,
                        alternate: false,
                        free: Vec::new(),
                    },
                    false,
                )
            }
            Err(error) => return Err(error),
        };
        if !matches!(root.version, VERSION | MAINTAINED) || root.codec != codec {
            return Err(invalid("B+ tree uses a different format or version"));
        }
        if root.next_id == 0
            || root.tree.is_some_and(|link| {
                link.first == 0 || link.first >= root.next_id || link.address >= root.end
            })
        {
            return Err(invalid("invalid B+ tree root"));
        }
        root.validate_space()?;
        #[cfg(unix)]
        crate::sector::recover(directory, root.page_name())?;
        Ok(Self {
            _lock: None,
            directory,
            root,
            initialized,
            format: PhantomData,
        })
    }

    pub fn get(&self, key: u64) -> io::Result<Option<String>> {
        if self.root.tree.is_none_or(|link| key < link.first) {
            return Ok(None);
        }
        BPlusTree::from_root(self.root.tree).get(&mut self.reader()?, key)
    }

    pub fn visit(
        &self,
        first: u64,
        last: u64,
        mut emit: impl FnMut(u64, &str) -> io::Result<()>,
    ) -> io::Result<()> {
        if self.root.tree.is_none() || first > last {
            return Ok(());
        }
        BPlusTree::from_root(self.root.tree).visit(
            &mut self.reader()?,
            first,
            last,
            |key, value| emit(key, value),
        )
    }

    /// Build a private tree under a single unpublished root. Preserve gaps,
    /// including a deleted highest ID and a completely empty live set.
    pub(crate) fn import(mut self, records: &crate::IdRecords) -> io::Result<()> {
        if self.initialized {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                "COW target exists",
            ));
        }
        let mut pages = self.writer()?;
        use crate::bptree::write;
        use persist_collections_proof_kernel::FANOUT;
        let mut level = Vec::new();
        for chunk in records.restrict(..).chunks(FANOUT) {
            let rows = chunk
                .iter()
                .map(|r| (r.id(), r.text().to_owned()))
                .collect();
            level.push(write(&mut pages, None, Page::Leaf(rows))?);
        }
        while level.len() > 1 {
            level = level
                .chunks(FANOUT)
                .map(|children| write(&mut pages, None, Page::Branch(children.to_vec())))
                .collect::<io::Result<_>>()?;
        }
        self.root.next_id = records.next_id();
        self.publish(pages, level.pop())
    }

    pub fn insert(mut self, text: String) -> io::Result<u64> {
        let id = self.root.next_id;
        let next_id = id
            .checked_add(1)
            .ok_or_else(|| io::Error::other("record IDs exhausted"))?;
        let manifest = FileSnapshot::<Checked<Json>>::new(self.directory.join("root"))?;
        if !self.initialized {
            manifest.create_value(&self.root)?;
        }
        let mut pages = self.update_writer()?;
        let mut tree = BPlusTree::from_root(self.root.tree);
        tree.insert(&mut pages, id, text)?;
        self.root.next_id = next_id;
        self.publish(pages, tree.root())?;
        Ok(id)
    }

    /// A missing key leaves the root and page file untouched.
    pub fn delete(self, id: u64) -> io::Result<bool> {
        if self.root.tree.is_none() {
            return Ok(false);
        }
        let mut pages = self.update_writer()?;
        let mut tree = BPlusTree::from_root(self.root.tree);
        if !tree.delete(&mut pages, id)? {
            #[cfg(unix)]
            crate::sector::finish(self.directory, self.root.page_name())?;
            return Ok(false);
        }
        self.publish(pages, tree.root())?;
        Ok(true)
    }

    fn reader(&self) -> io::Result<Pages<F>> {
        self.pages(File::open(self.directory.join(self.root.page_name()))?)
    }

    fn update_writer(&self) -> io::Result<Pages<F>> {
        let mut pages = self.writer()?;
        #[cfg(unix)]
        crate::sector::begin(
            self.directory,
            self.root.page_name(),
            pages.tail,
            pages.free.iter().flat_map(|gap| [gap.start, gap.end]),
        )?;
        pages.guarded = true;
        Ok(pages)
    }

    fn writer(&self) -> io::Result<Pages<F>> {
        if self.root.version == MAINTAINED {
            sync_directory(self.directory)?;
        }
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(self.root.end == 0)
            .truncate(false)
            .open(self.directory.join(self.root.page_name()))?;
        let mut pages = self.pages(file)?;
        pages.free.clone_from(&self.root.free);
        Ok(pages)
    }

    fn pages(&self, file: File) -> io::Result<Pages<F>> {
        let tail = file.metadata()?.len();
        if tail < self.root.end {
            return Err(invalid(
                "B+ tree page file is shorter than the published root",
            ));
        }
        Ok(Pages {
            guarded: false,
            file,
            end: self.root.end,
            tail,
            free: Vec::new(),
            format: PhantomData,
        })
    }

    fn publish(mut self, pages: Pages<F>, tree: Option<Link<u64, u64>>) -> io::Result<()> {
        pages.file.sync_all()?;
        checkpoint("pages-synced");
        #[cfg(unix)]
        if pages.guarded {
            crate::sector::finish(self.directory, self.root.page_name())?;
        }
        // The first commit can create pages. Its name must survive before the
        // manifest can begin to reference it, even if the final sync is interrupted.
        #[cfg(unix)]
        if self.root.end == 0 {
            File::open(self.directory)?.sync_all()?;
        }
        self.root.tree = tree;
        self.root.end = pages.tail;
        self.root.free = pages.free;
        // The new root becomes visible only after all new pages have been synced.
        self.save_root()
    }
}

struct Pages<F> {
    guarded: bool,
    file: File,
    end: u64,
    tail: u64,
    free: Vec<Extent>,
    format: PhantomData<fn() -> F>,
}

impl<F: SnapshotFormat> FrameInput for Pages<F> {
    type Page = Page<u64, String, u64>;
    type Error = io::Error;

    fn header(&mut self, address: u64) -> io::Result<u64> {
        self.file.seek(SeekFrom::Start(address))?;
        let mut header = [0; 4];
        self.file.read_exact(&mut header)?;
        Ok(u32::from_le_bytes(header).into())
    }

    fn decode(&mut self, size: u64) -> io::Result<Self::Page> {
        // read_frame checks the 16 MiB cap before allocation.
        let mut payload = vec![0; usize::try_from(size).map_err(|_| Self::bad_length())?];
        self.file.read_exact(&mut payload)?;
        Checked::<F>::decode(payload.as_slice())
    }

    fn bad_header() -> io::Error {
        invalid("B+ tree page header is outside the published file")
    }

    fn bad_length() -> io::Error {
        invalid("invalid B+ tree page length")
    }
}

impl<F: SnapshotFormat> Pages<F> {
    fn read_at(&mut self, address: u64) -> io::Result<(Page<u64, String, u64>, u64)> {
        let (page, end) = read_frame(self, address, self.end)?;
        if let Page::Branch(children) = &page
            && children
                .iter()
                .any(|child| !valid_child(child.address, address))
        {
            return Err(invalid("invalid copy-on-write child link"));
        }
        Ok((page, end))
    }
}

impl<F: SnapshotFormat> ReadPages<u64, String> for Pages<F> {
    type Address = u64;

    fn read_page(&mut self, address: u64) -> io::Result<Page<u64, String, u64>> {
        self.read_at(address).map(|(page, _)| page)
    }
}

impl<F: SnapshotFormat> WritePages<u64, String> for Pages<F> {
    fn write_page(
        &mut self,
        _previous: Option<u64>,
        page: Page<u64, String, u64>,
    ) -> io::Result<u64> {
        let mut payload = Vec::new();
        Checked::<F>::encode(&mut payload, &page)?;
        let lower = match &page {
            Page::Leaf(_) => 0,
            Page::Branch(links) => links
                .iter()
                .map(|c| c.address)
                .max()
                .unwrap_or(0)
                .checked_add(1)
                .ok_or_else(|| invalid("page offset overflow"))?,
        };
        write_frame(
            &mut PageOutput {
                pages: self,
                lower,
                payload: &payload,
                #[cfg(test)]
                branch: matches!(page, Page::Branch(_)),
            },
            payload.len() as u64,
        )
    }
}

struct PageOutput<'a, F> {
    pages: &'a mut Pages<F>,
    lower: u64,
    payload: &'a [u8],
    #[cfg(test)]
    branch: bool,
}

impl<F> FrameOutput for PageOutput<'_, F> {
    type Error = io::Error;
    fn bad_size() -> io::Error {
        io::Error::new(io::ErrorKind::InvalidInput, "B+ tree page exceeds 16 MiB")
    }

    fn reserve(&mut self, bytes: u64) -> io::Result<u64> {
        self.pages.allocate(self.lower, bytes)
    }

    fn header(&mut self, offset: u64, size: u64) -> io::Result<()> {
        self.pages.file.seek(SeekFrom::Start(offset))?;
        crate::byte_writer::exact(&mut self.pages.file, &(size as u32).to_le_bytes())?;
        checkpoint("frame-header");
        Ok(())
    }

    fn payload(&mut self) -> io::Result<()> {
        let payload = self.payload;
        #[cfg(test)]
        let payload = {
            let (start, rest) = payload.split_at(payload.len() / 2);
            crate::byte_writer::exact(&mut self.pages.file, start)?;
            checkpoint("frame-partial");
            if self.branch {
                checkpoint("branch-partial");
            }
            rest
        };
        crate::byte_writer::exact(&mut self.pages.file, payload)
    }
}

fn invalid(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

#[cfg(all(test, feature = "msgpack", feature = "postcard"))]
mod tests {
    use super::*;
    use std::fs;

    fn check_frame_reads<F: SnapshotFormat>() -> io::Result<()> {
        let mut pages = Pages::<F> {
            guarded: false,
            file: tempfile::tempfile()?,
            end: 0,
            tail: 0,
            free: Vec::new(),
            format: PhantomData,
        };
        pages.write_page(None, Page::Leaf(vec![(1, "before".into())]))?;
        let offset = pages.write_page(None, Page::Leaf(vec![(2, "日本語".into())]))?;
        let stop = pages.tail;
        pages.write_page(None, Page::Leaf(vec![(3, "unpublished".into())]))?;

        // Physical bytes exist beyond every simulated publication boundary.
        for end in offset..stop {
            pages.end = end;
            assert!(pages.read_at(offset).is_err(), "cut at {end}");
        }
        pages.end = stop;
        let (page, end) = pages.read_at(offset)?;
        assert_eq!(end, stop);
        assert_eq!(pages.file.stream_position()?, stop);
        assert!(matches!(page,Page::Leaf(rows) if rows == [(2,"日本語".into())]));
        assert!(pages.read_at(stop).is_err());
        assert!(pages.read_at(u64::MAX - 2).is_err());

        // Mutate the magic, version, encoded value and checksum independently.
        for position in [offset + 4, offset + 8, offset + 9, stop - 1] {
            pages.file.seek(SeekFrom::Start(position))?;
            let mut byte = [0];
            pages.file.read_exact(&mut byte)?;
            pages.file.seek(SeekFrom::Start(position))?;
            pages.file.write_all(&[byte[0] ^ 1])?;
            assert!(pages.read_at(offset).is_err());
            pages.file.seek(SeekFrom::Start(position))?;
            pages.file.write_all(&byte)?;
        }
        assert!(pages.read_at(offset).is_ok());
        Ok(())
    }

    fn check_branch_roundtrip<F: SnapshotFormat>(codec: &str) -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut tree = Tree::<F>::open(dir.path(), codec)?;
        let mut pages = tree.writer()?;
        let mut links = Vec::new();
        let leaves = [
            vec![(1, "first".to_string()), (3, "三".into())],
            vec![(9, "last".into())],
        ];
        for rows in &leaves {
            let address = pages.write_page(None, Page::Leaf(rows.clone()))?;
            links.push(Link {
                first: rows[0].0,
                address,
            });
        }
        let address = pages.write_page(None, Page::Branch(links.clone()))?;
        tree.root.next_id = 10;
        tree.publish(pages, Some(Link { first: 1, address }))?;
        let reopened = Tree::<F>::open(dir.path(), codec)?;
        let root = reopened.root.tree.unwrap();
        assert_eq!((root.first, root.address), (1, address));
        let mut reader = reopened.reader()?;
        let Page::Branch(children) = reader.read_page(root.address)? else {
            panic!("expected branch")
        };
        assert_eq!(children.len(), leaves.len());
        for ((child, expected), rows) in children.iter().zip(links).zip(leaves) {
            assert_eq!(
                (child.first, child.address),
                (expected.first, expected.address)
            );
            assert!(
                matches!(reader.read_page(child.address)?, Page::Leaf(actual) if actual == rows)
            );
        }
        Ok(())
    }

    #[test]
    fn published_branch_roundtrips_across_codecs() -> io::Result<()> {
        check_branch_roundtrip::<Json>("json")?;
        check_branch_roundtrip::<crate::MessagePack>("msgpack")?;
        check_branch_roundtrip::<crate::Postcard>("postcard")
    }

    #[test]
    fn published_frame_boundaries_and_corruption() -> io::Result<()> {
        check_frame_reads::<Json>()?;
        check_frame_reads::<crate::MessagePack>()?;
        check_frame_reads::<crate::Postcard>()
    }

    #[test]
    fn inserts_split_pages_and_previous_root_still_reads_previous_state() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path();
        for id in 1..=160 {
            assert_eq!(
                Tree::<Json>::open(path, "json")?.insert(format!("note {id}"))?,
                id
            );
        }
        let old_root = fs::read(path.join("root"))?;
        let old_pages = fs::read(path.join(PAGES))?;
        let mut range = Vec::new();
        Tree::<Json>::open(path, "json")?.visit(9, 26, |id, _| {
            range.push(id);
            Ok(())
        })?;
        assert_eq!(range, (9..=26).collect::<Vec<_>>());

        assert!(Tree::<Json>::open(path, "json")?.delete(9)?);
        assert_eq!(Tree::<Json>::open(path, "json")?.insert("new".into())?, 161);
        assert!(fs::read(path.join(PAGES))?.starts_with(&old_pages));
        let current_root = fs::read(path.join("root"))?;
        fs::write(path.join("root"), old_root)?;
        let old_tree = Tree::<Json>::open(path, "json")?;
        assert_eq!(old_tree.get(9)?.as_deref(), Some("note 9"));
        assert_eq!(old_tree.get(161)?, None);
        fs::write(path.join("root"), current_root)?;
        let tree = Tree::<Json>::open(path, "json")?;
        assert_eq!(tree.get(9)?, None);
        assert_eq!(tree.get(161)?.as_deref(), Some("new"));
        Ok(())
    }

    #[test]
    fn point_and_range_reads_skip_unrelated_pages() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path();
        for id in 1..=40 {
            Tree::<Json>::open(path, "json")?.insert(format!("note {id}"))?;
        }
        let tree = Tree::<Json>::open(path, "json")?;
        let Page::Branch(children) = tree.reader()?.read_page(tree.root.tree.unwrap().address)?
        else {
            panic!("the root should have split into branches");
        };
        let mut file = OpenOptions::new().write(true).open(path.join(PAGES))?;
        // Damage the leftmost live child. Queries addressing only the right side still work.
        file.seek(SeekFrom::Start(children[0].address + 4))?;
        file.write_all(b"x")?;
        drop(file);
        assert_eq!(tree.get(40)?.as_deref(), Some("note 40"));
        assert!(tree.get(1).is_err());
        let mut rows = Vec::new();
        tree.visit(38, 40, |id, _| {
            rows.push(id);
            Ok(())
        })?;
        assert_eq!(rows, [38, 39, 40]);

        let predicate = crate::RecordPredicate::IdBetween(38..=40)
            .and(crate::RecordPredicate::TextEq("note 39"));
        let bounds = predicate.id_bounds();
        let mut matched = Vec::new();
        tree.visit(*bounds.start(), *bounds.end(), |id, text| {
            if predicate.matches(id, text) {
                matched.push(id);
            }
            Ok(())
        })?;
        assert_eq!(matched, [39]);
        Ok(())
    }
}
