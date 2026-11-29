use super::*;
use crate::PersistentBPlusTree;
use persist_collections_proof_kernel::{
    GenerationError, candidate_generation_valid, committed_generation,
};
use std::collections::BTreeMap;

#[derive(Clone, Debug, Deserialize, Serialize)]
struct CollectionRoot<K> {
    root: Option<Link<K>>,
    len: u64,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
struct ReferencedDatabaseRoot<N> {
    root: Option<Link<N>>,
    len: u64,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
struct ReferencedDatabaseVersion<N> {
    generation: u64,
    database: ReferencedDatabaseRoot<N>,
}

#[derive(Deserialize, Serialize)]
struct ReferencedManifest<T> {
    system_root: Option<Link<DatabaseAddress<T>>>,
    system_len: u64,
}

struct ReferencedState<T> {
    arena: u32,
    generation: u64,
    end: u64,
    system_root: Option<Link<DatabaseAddress<T>>>,
    system_len: u64,
}

/// The default durable database strategy.
///
/// ROOT, candidate databases, named collections, and collection contents are
/// separate copy-on-write B+ tree roots in one atomically published page
/// arena. A collection replacement is compared with its previous value and
/// writes only changed collection paths plus the two containing root paths.
pub struct DurableDatabaseSystem<T, N, K, V, F> {
    directory: PathBuf,
    schema: u64,
    state: ReferencedState<T>,
    names: PhantomData<fn() -> N>,
    keys: PhantomData<fn() -> K>,
    values: PhantomData<fn() -> V>,
    format: PhantomData<fn() -> F>,
}

impl<T, N, K, V, F> DurableDatabaseSystem<T, N, K, V, F>
where
    T: Clone + Ord + DeserializeOwned + Serialize,
    N: Clone + Ord + DeserializeOwned + Serialize,
    K: Clone + Ord + DeserializeOwned + Serialize,
    V: Clone + PartialEq + DeserializeOwned + Serialize,
    F: SnapshotFormat,
{
    /// Create a database whose physical default is root-referenced partial
    /// writing. The schema identifies this complete nested representation.
    pub fn create(
        directory: impl AsRef<Path>,
        schema: u64,
        database: PersistentBPlusTree<N, PersistentBPlusTree<K, V>>,
    ) -> io::Result<Self> {
        let directory = directory.as_ref().to_path_buf();
        fs::create_dir_all(&directory)?;
        let state = read_referenced_state::<T, N, F>(&directory, schema)?;
        if state.generation != 0 {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                "durable database system already exists",
            ));
        }
        let mut system = Self {
            directory,
            schema,
            state,
            names: PhantomData,
            keys: PhantomData,
            values: PhantomData,
            format: PhantomData,
        };
        system.publish(move |pages, _, _| {
            let database = write_database(pages, database)?;
            let insertion = tree_insert(
                pages,
                None,
                DatabaseAddress::Root,
                ReferencedDatabaseVersion {
                    generation: 0,
                    database,
                },
            )?;
            Ok((Some(insertion.root), 1, ()))
        })?;
        Ok(system)
    }

    /// Open an existing root-referenced database.
    pub fn open(directory: impl AsRef<Path>, schema: u64) -> io::Result<Self> {
        let directory = directory.as_ref().to_path_buf();
        let state = read_referenced_state::<T, N, F>(&directory, schema)?;
        if state.generation == 0 {
            return Err(io::Error::new(
                io::ErrorKind::NotFound,
                "durable database system does not exist",
            ));
        }
        Ok(Self {
            directory,
            schema,
            state,
            names: PhantomData,
            keys: PhantomData,
            values: PhantomData,
            format: PhantomData,
        })
    }

    pub const fn physical_generation(&self) -> u64 {
        self.state.generation
    }

    pub fn refresh(&mut self) -> io::Result<()> {
        self.state = read_referenced_state::<T, N, F>(&self.directory, self.schema)?;
        Ok(())
    }

    /// Copy only databases and collections reachable from ROOT or a retained
    /// candidate into the inactive arena. Equal database roots remain shared.
    pub fn compact(&mut self) -> io::Result<CompactionStats> {
        let lock = open_lock(&self.directory)?;
        lock.lock()?;
        let durable = read_referenced_state::<T, N, F>(&self.directory, self.schema)?;
        if durable.generation != self.state.generation {
            self.state = durable;
            return Err(io::Error::new(
                io::ErrorKind::WouldBlock,
                "root generation changed before compaction",
            ));
        }
        if durable.generation > u64::MAX - 2 {
            return Err(invalid("root generation cannot advance through compaction"));
        }
        let bytes_before = arena_bytes(&self.directory, 0)?
            .checked_add(arena_bytes(&self.directory, 1)?)
            .ok_or_else(|| invalid("page arena size overflow"))?;
        let mut reader = PageReader::<F>::open(&self.directory, durable.arena, durable.end)?;
        let mut versions: Vec<(DatabaseAddress<T>, ReferencedDatabaseVersion<N>)> = Vec::new();
        if let Some(root) = durable.system_root.clone() {
            tree_collect(&mut reader, root, &mut versions)?;
        }
        if versions.len() as u64 != durable.system_len {
            return Err(invalid("system root length does not match its entries"));
        }

        let target_arena = 1 - durable.arena;
        let target_path = page_path(&self.directory, target_arena);
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(true)
            .open(&target_path)?;
        let mut writer = PageWriter::<F> {
            file,
            committed_end: 0,
            tail: 0,
            format: PhantomData,
        };
        let mut rebuilt = Vec::with_capacity(versions.len());
        let mut shared = BTreeMap::<Option<u64>, ReferencedDatabaseRoot<N>>::new();
        for (address, version) in versions {
            let identity = version.database.root.as_ref().map(|root| root.address);
            let database = if let Some(database) = shared.get(&identity) {
                database.clone()
            } else {
                let logical = materialize_database::<N, K, V, F>(&mut reader, version.database)?;
                let database = write_database(&mut writer, logical)?;
                shared.insert(identity, database.clone());
                database
            };
            rebuilt.push((
                address,
                ReferencedDatabaseVersion {
                    generation: version.generation,
                    database,
                },
            ));
        }
        let system_root = build_dense_tree(&mut writer, rebuilt)?;
        let (manifest, manifest_len) = writer.write_record(&ReferencedManifest {
            system_root: system_root.clone(),
            system_len: durable.system_len,
        })?;
        writer.file.sync_all()?;
        sync_directory(&self.directory)?;
        let first_generation = durable.generation + 1;
        let first = Anchor {
            arena: target_arena,
            schema: self.schema,
            generation: first_generation,
            end: writer.tail,
            manifest,
            manifest_len,
        };
        publish_anchor(&self.directory, first)?;
        let generation = first_generation + 1;
        publish_anchor(
            &self.directory,
            Anchor {
                generation,
                ..first
            },
        )?;
        let old_path = page_path(&self.directory, durable.arena);
        if old_path.try_exists()? {
            fs::remove_file(old_path)?;
            sync_directory(&self.directory)?;
        }
        self.state = ReferencedState {
            arena: target_arena,
            generation,
            end: writer.tail,
            system_root,
            system_len: durable.system_len,
        };
        let bytes_after = arena_bytes(&self.directory, target_arena)?;
        Ok(CompactionStats {
            generation,
            entries: durable.system_len,
            bytes_before,
            bytes_after,
            reclaimed_bytes: bytes_before.saturating_sub(bytes_after),
        })
    }

    /// Materialize the currently adopted logical database.
    pub fn root(&self) -> io::Result<PersistentBPlusTree<N, PersistentBPlusTree<K, V>>> {
        let mut pages = PageReader::<F>::open(&self.directory, self.state.arena, self.state.end)?;
        let version = referenced_version(
            &mut pages,
            self.state.system_root.clone(),
            &DatabaseAddress::Root,
        )?
        .ok_or_else(|| invalid("ROOT is missing"))?;
        materialize_database(&mut pages, version.database)
    }

    pub fn begin(&mut self, transaction: T) -> io::Result<()> {
        self.publish(move |pages, system_root, system_len| {
            let address = DatabaseAddress::Candidate(transaction);
            if tree_get::<_, ReferencedDatabaseVersion<N>, F>(
                &mut pages.reader()?,
                system_root.clone(),
                &address,
            )?
            .is_some()
            {
                return Err(io::Error::new(
                    io::ErrorKind::AlreadyExists,
                    "candidate already exists",
                ));
            }
            let root: ReferencedDatabaseVersion<N> = referenced_version(
                &mut pages.reader()?,
                system_root.clone(),
                &DatabaseAddress::Root,
            )?
            .ok_or_else(|| invalid("ROOT is missing"))?;
            let insertion = tree_insert(pages, system_root, address, root)?;
            Ok((
                Some(insertion.root),
                system_len
                    .checked_add(u64::from(insertion.added))
                    .ok_or_else(|| invalid("system length overflow"))?,
                (),
            ))
        })
    }

    /// Replace or remove a named logical collection while physically writing
    /// only entries whose key/value relation changed.
    pub fn change(
        &mut self,
        transaction: T,
        change: MapChange<N, PersistentBPlusTree<K, V>>,
    ) -> io::Result<()> {
        self.publish(move |pages, system_root, system_len| {
            let address = DatabaseAddress::Candidate(transaction);
            let mut version =
                referenced_version(&mut pages.reader()?, system_root.clone(), &address)?
                    .ok_or_else(missing_candidate)?;
            version.database = change_database(pages, version.database, change)?;
            let insertion = tree_insert(pages, system_root, address, version)?;
            Ok((Some(insertion.root), system_len, ()))
        })
    }

    pub fn rollback(&mut self, transaction: T) -> io::Result<()> {
        self.publish(move |pages, system_root, system_len| {
            let address = DatabaseAddress::Candidate(transaction);
            let deletion =
                tree_delete::<_, ReferencedDatabaseVersion<N>, F>(pages, system_root, &address)?;
            if !deletion.removed {
                return Err(missing_candidate());
            }
            Ok((
                deletion.root,
                system_len
                    .checked_sub(1)
                    .ok_or_else(|| invalid("system length underflow"))?,
                (),
            ))
        })
    }

    pub fn commit(&mut self, transaction: T) -> io::Result<()> {
        self.publish(move |pages, system_root, system_len| {
            let address = DatabaseAddress::Candidate(transaction);
            let candidate: ReferencedDatabaseVersion<N> =
                referenced_version(&mut pages.reader()?, system_root.clone(), &address)?
                    .ok_or_else(missing_candidate)?;
            let root: ReferencedDatabaseVersion<N> = referenced_version(
                &mut pages.reader()?,
                system_root.clone(),
                &DatabaseAddress::Root,
            )?
            .ok_or_else(|| invalid("ROOT is missing"))?;
            let generation =
                committed_generation(root.generation, candidate.generation).map_err(|error| {
                    match error {
                        GenerationError::StaleCandidate => io::Error::new(
                            io::ErrorKind::WouldBlock,
                            "candidate is based on an older ROOT generation",
                        ),
                        GenerationError::CandidateNewerThanRoot => {
                            invalid("candidate generation is newer than ROOT")
                        }
                        GenerationError::RootOverflow => invalid("ROOT generation overflow"),
                    }
                })?;
            let insertion = tree_insert(
                pages,
                system_root,
                DatabaseAddress::Root,
                ReferencedDatabaseVersion {
                    generation,
                    database: candidate.database,
                },
            )?;
            let deletion = tree_delete::<_, ReferencedDatabaseVersion<N>, F>(
                pages,
                Some(insertion.root),
                &address,
            )?;
            Ok((
                deletion.root,
                system_len
                    .checked_sub(1)
                    .ok_or_else(|| invalid("system length underflow"))?,
                (),
            ))
        })
    }

    fn publish<R>(
        &mut self,
        transition: impl FnOnce(
            &mut PageWriter<F>,
            Option<Link<DatabaseAddress<T>>>,
            u64,
        ) -> io::Result<(Option<Link<DatabaseAddress<T>>>, u64, R)>,
    ) -> io::Result<R> {
        let lock = open_lock(&self.directory)?;
        lock.lock()?;
        let durable = read_referenced_state::<T, N, F>(&self.directory, self.schema)?;
        if durable.generation != self.state.generation {
            self.state = durable;
            return Err(io::Error::new(
                io::ErrorKind::WouldBlock,
                "root generation changed before publication",
            ));
        }
        ensure_anchor(&self.directory)?;
        let path = page_path(&self.directory, durable.arena);
        let existed = path.try_exists()?;
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(path)?;
        file.set_len(durable.end)?;
        let mut pages = PageWriter::<F> {
            file,
            committed_end: durable.end,
            tail: durable.end,
            format: PhantomData,
        };
        let (system_root, system_len, result) =
            transition(&mut pages, durable.system_root, durable.system_len)?;
        let manifest = ReferencedManifest {
            system_root: system_root.clone(),
            system_len,
        };
        let (manifest_address, manifest_len) = pages.write_record(&manifest)?;
        pages.file.sync_all()?;
        if !existed {
            sync_directory(&self.directory)?;
        }
        let generation = durable
            .generation
            .checked_add(1)
            .ok_or_else(|| invalid("root generation overflow"))?;
        publish_anchor(
            &self.directory,
            Anchor {
                arena: durable.arena,
                schema: self.schema,
                generation,
                end: pages.tail,
                manifest: manifest_address,
                manifest_len,
            },
        )?;
        self.state = ReferencedState {
            arena: durable.arena,
            generation,
            end: pages.tail,
            system_root,
            system_len,
        };
        Ok(result)
    }
}

fn referenced_version<T, N, F>(
    pages: &mut PageReader<F>,
    system_root: Option<Link<DatabaseAddress<T>>>,
    address: &DatabaseAddress<T>,
) -> io::Result<Option<ReferencedDatabaseVersion<N>>>
where
    T: Clone + Ord + DeserializeOwned,
    N: DeserializeOwned,
    F: SnapshotFormat,
{
    tree_get(pages, system_root, address)
}

fn write_database<N, K, V, F>(
    pages: &mut PageWriter<F>,
    database: PersistentBPlusTree<N, PersistentBPlusTree<K, V>>,
) -> io::Result<ReferencedDatabaseRoot<N>>
where
    N: Clone + Serialize,
    K: Clone + Serialize,
    V: Clone + Serialize,
    F: SnapshotFormat,
{
    let mut collections = Vec::with_capacity(database.len());
    for (name, collection) in database.iter() {
        let entries = collection
            .iter()
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect::<Vec<_>>();
        let len = entries.len() as u64;
        collections.push((
            name.clone(),
            CollectionRoot {
                root: build_dense_tree(pages, entries)?,
                len,
            },
        ));
    }
    let len = collections.len() as u64;
    Ok(ReferencedDatabaseRoot {
        root: build_dense_tree(pages, collections)?,
        len,
    })
}

fn materialize_database<N, K, V, F>(
    pages: &mut PageReader<F>,
    database: ReferencedDatabaseRoot<N>,
) -> io::Result<PersistentBPlusTree<N, PersistentBPlusTree<K, V>>>
where
    N: Clone + Ord + DeserializeOwned,
    K: Clone + Ord + DeserializeOwned,
    V: DeserializeOwned,
    F: SnapshotFormat,
{
    let mut collections: Vec<(N, CollectionRoot<K>)> = Vec::new();
    if let Some(root) = database.root {
        tree_collect(pages, root, &mut collections)?;
    }
    if collections.len() as u64 != database.len {
        return Err(invalid("database root length does not match its entries"));
    }
    let mut result = PersistentBPlusTree::new();
    for (name, collection) in collections {
        let mut entries: Vec<(K, V)> = Vec::new();
        if let Some(root) = collection.root {
            tree_collect(pages, root, &mut entries)?;
        }
        if entries.len() as u64 != collection.len {
            return Err(invalid("collection root length does not match its entries"));
        }
        let mut value = PersistentBPlusTree::new();
        for (key, item) in entries {
            value = value.with_inserted(key, item);
        }
        result = result.with_inserted(name, value);
    }
    Ok(result)
}

fn change_database<N, K, V, F>(
    pages: &mut PageWriter<F>,
    mut database: ReferencedDatabaseRoot<N>,
    change: MapChange<N, PersistentBPlusTree<K, V>>,
) -> io::Result<ReferencedDatabaseRoot<N>>
where
    N: Clone + Ord + DeserializeOwned + Serialize,
    K: Clone + Ord + DeserializeOwned + Serialize,
    V: Clone + PartialEq + DeserializeOwned + Serialize,
    F: SnapshotFormat,
{
    match change {
        MapChange::Associate { key, value } => {
            let current = tree_get::<_, CollectionRoot<K>, F>(
                &mut pages.reader()?,
                database.root.clone(),
                &key,
            )?
            .unwrap_or(CollectionRoot { root: None, len: 0 });
            let collection = change_collection(pages, current, value)?;
            let insertion = tree_insert(pages, database.root, key, collection)?;
            database.root = Some(insertion.root);
            database.len = database
                .len
                .checked_add(u64::from(insertion.added))
                .ok_or_else(|| invalid("database length overflow"))?;
        }
        MapChange::Remove { key } => {
            let deletion = tree_delete::<_, CollectionRoot<K>, F>(pages, database.root, &key)?;
            database.root = deletion.root;
            database.len = database
                .len
                .checked_sub(u64::from(deletion.removed))
                .ok_or_else(|| invalid("database length underflow"))?;
        }
    }
    Ok(database)
}

fn change_collection<K, V, F>(
    pages: &mut PageWriter<F>,
    mut current: CollectionRoot<K>,
    next: PersistentBPlusTree<K, V>,
) -> io::Result<CollectionRoot<K>>
where
    K: Clone + Ord + DeserializeOwned + Serialize,
    V: Clone + PartialEq + DeserializeOwned + Serialize,
    F: SnapshotFormat,
{
    let mut previous: Vec<(K, V)> = Vec::new();
    if let Some(root) = current.root.clone() {
        tree_collect(&mut pages.reader()?, root, &mut previous)?;
    }
    if previous.len() as u64 != current.len {
        return Err(invalid("collection root length does not match its entries"));
    }
    let desired = next
        .iter()
        .map(|(key, value)| (key.clone(), value.clone()))
        .collect::<Vec<_>>();
    let mut old = previous.into_iter().peekable();
    let mut new = desired.into_iter().peekable();
    while old.peek().is_some() || new.peek().is_some() {
        match (old.peek(), new.peek()) {
            (Some((old_key, _)), Some((new_key, _))) if old_key < new_key => {
                let key = old.next().expect("peeked entry").0;
                let deletion = tree_delete::<K, V, F>(pages, current.root, &key)?;
                current.root = deletion.root;
                current.len = current
                    .len
                    .checked_sub(u64::from(deletion.removed))
                    .ok_or_else(|| invalid("collection length underflow"))?;
            }
            (Some((old_key, _)), Some((new_key, _))) if old_key > new_key => {
                let (key, value) = new.next().expect("peeked entry");
                let insertion = tree_insert(pages, current.root, key, value)?;
                current.root = Some(insertion.root);
                current.len = current
                    .len
                    .checked_add(u64::from(insertion.added))
                    .ok_or_else(|| invalid("collection length overflow"))?;
            }
            (Some(_), Some(_)) => {
                let (_, old_value) = old.next().expect("peeked entry");
                let (key, new_value) = new.next().expect("peeked entry");
                if old_value != new_value {
                    let insertion = tree_insert(pages, current.root, key, new_value)?;
                    current.root = Some(insertion.root);
                }
            }
            (Some(_), None) => {
                let key = old.next().expect("peeked entry").0;
                let deletion = tree_delete::<K, V, F>(pages, current.root, &key)?;
                current.root = deletion.root;
                current.len = current
                    .len
                    .checked_sub(u64::from(deletion.removed))
                    .ok_or_else(|| invalid("collection length underflow"))?;
            }
            (None, Some(_)) => {
                let (key, value) = new.next().expect("peeked entry");
                let insertion = tree_insert(pages, current.root, key, value)?;
                current.root = Some(insertion.root);
                current.len = current
                    .len
                    .checked_add(u64::from(insertion.added))
                    .ok_or_else(|| invalid("collection length overflow"))?;
            }
            (None, None) => break,
        }
    }
    Ok(current)
}

fn read_referenced_state<T, N, F>(directory: &Path, schema: u64) -> io::Result<ReferencedState<T>>
where
    T: Clone + Ord + DeserializeOwned,
    N: DeserializeOwned,
    F: SnapshotFormat,
{
    let anchors = read_anchors(directory, schema)?;
    if anchors.is_empty() {
        return Ok(ReferencedState {
            arena: 0,
            generation: 0,
            end: 0,
            system_root: None,
            system_len: 0,
        });
    }
    for anchor in anchors {
        if let Ok(state) = load_referenced_anchor_state::<T, N, F>(directory, anchor) {
            return Ok(state);
        }
    }
    Err(invalid("no root anchor points to a readable page arena"))
}

fn load_referenced_anchor_state<T, N, F>(
    directory: &Path,
    anchor: Anchor,
) -> io::Result<ReferencedState<T>>
where
    T: Clone + Ord + DeserializeOwned,
    N: DeserializeOwned,
    F: SnapshotFormat,
{
    if anchor.generation == 0
        || anchor.arena > 1
        || u64::from(anchor.manifest_len) > MAX_RECORD_BYTES as u64
        || anchor
            .manifest
            .checked_add(4 + u64::from(anchor.manifest_len))
            != Some(anchor.end)
    {
        return Err(invalid("invalid root anchor fields"));
    }
    let mut pages = PageReader::<F>::open(directory, anchor.arena, anchor.end)?;
    let (length, payload) = read_record_bytes(&mut pages.file, anchor.manifest, anchor.end)?;
    if length != anchor.manifest_len {
        return Err(invalid("root manifest length does not match the anchor"));
    }
    let manifest: ReferencedManifest<T> = F::decode(payload.as_slice())?;
    if manifest
        .system_root
        .as_ref()
        .is_some_and(|root| root.address >= anchor.manifest)
    {
        return Err(invalid("system root is outside the published page region"));
    }
    if let Some(root) = manifest.system_root.as_ref() {
        let _: Page<DatabaseAddress<T>, ReferencedDatabaseVersion<N>> = pages.read_page(root)?;
    } else if manifest.system_len != 0 {
        return Err(invalid("empty system root has a nonzero length"));
    }
    let mut versions: Vec<(DatabaseAddress<T>, ReferencedDatabaseVersion<N>)> = Vec::new();
    if let Some(root) = manifest.system_root.clone() {
        tree_collect(&mut pages, root, &mut versions)?;
    }
    if versions.len() as u64 != manifest.system_len {
        return Err(invalid("system root length does not match its entries"));
    }
    let root_generation = versions
        .iter()
        .find_map(|(address, version)| {
            matches!(address, DatabaseAddress::Root).then_some(version.generation)
        })
        .ok_or_else(|| invalid("ROOT is missing"))?;
    if versions.iter().any(|(address, version)| {
        matches!(address, DatabaseAddress::Candidate(_))
            && !candidate_generation_valid(root_generation, version.generation)
    }) {
        return Err(invalid("candidate generation is newer than ROOT"));
    }
    Ok(ReferencedState {
        arena: anchor.arena,
        generation: anchor.generation,
        end: anchor.end,
        system_root: manifest.system_root,
        system_len: manifest.system_len,
    })
}

fn missing_candidate() -> io::Error {
    io::Error::new(io::ErrorKind::NotFound, "candidate does not exist")
}
