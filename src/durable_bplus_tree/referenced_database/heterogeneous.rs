use super::*;
use crate::database::validate_schema_migration;
use crate::{
    ApplyBatch, CollectionFamily, CollectionInstance, CollectionSchema, DatabaseConstraint,
    HeterogeneousDatabase, HeterogeneousDatabaseChange, MapChange,
};
use std::collections::BTreeSet;

/// The durable witness and encoded typed root of one collection.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct StoredCollectionRoot {
    schema: CollectionSchema,
    root: Vec<u8>,
    len: u64,
}

impl StoredCollectionRoot {
    pub const fn schema(&self) -> CollectionSchema {
        self.schema
    }

    pub const fn len(&self) -> u64 {
        self.len
    }

    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }
}

/// Read access supplied to a heterogeneous collection-family implementation.
///
/// The expected schema is checked before the typed root or any typed page is
/// decoded. Consequently an incorrect key/value type cannot be used merely by
/// choosing another generic argument.
pub struct DurableCollectionReader<'a, F> {
    pages: &'a mut PageReader<F>,
}

impl<F: SnapshotFormat> DurableCollectionReader<'_, F> {
    pub fn materialize<K, V>(
        &mut self,
        stored: &StoredCollectionRoot,
        expected: CollectionSchema,
    ) -> io::Result<PersistentBPlusTree<K, V>>
    where
        K: Clone + Ord + DeserializeOwned,
        V: DeserializeOwned,
    {
        ensure_collection_schema(stored, expected)?;
        let root: Option<Link<K>> = F::decode(stored.root.as_slice())?;
        let mut entries = Vec::new();
        if let Some(root) = root {
            tree_collect(self.pages, root, &mut entries)?;
        }
        if entries.len() as u64 != stored.len {
            return Err(invalid("collection root length does not match its entries"));
        }
        let mut collection = PersistentBPlusTree::new();
        for (key, value) in entries {
            collection = collection.with_inserted(key, value);
        }
        Ok(collection)
    }
}

/// Partial-write access supplied to a collection-family implementation.
pub struct DurableCollectionWriter<'a, F> {
    pages: &'a mut PageWriter<F>,
}

impl<F: SnapshotFormat> DurableCollectionWriter<'_, F> {
    /// Write an initial or compacted collection as typed B+ tree pages.
    pub fn write<K, V>(
        &mut self,
        schema: CollectionSchema,
        collection: &PersistentBPlusTree<K, V>,
    ) -> io::Result<StoredCollectionRoot>
    where
        K: Clone + Serialize,
        V: Clone + Serialize,
    {
        let entries = collection
            .iter()
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect::<Vec<_>>();
        let len = entries.len() as u64;
        let root = build_dense_tree(self.pages, entries)?;
        Ok(StoredCollectionRoot {
            schema,
            root: encode_typed_root::<K, F>(&root)?,
            len,
        })
    }

    /// Apply one native map change to one typed tree path.
    pub fn apply<K, V>(
        &mut self,
        stored: &StoredCollectionRoot,
        expected: CollectionSchema,
        change: MapChange<K, V>,
    ) -> io::Result<StoredCollectionRoot>
    where
        K: Clone + Ord + DeserializeOwned + Serialize,
        V: DeserializeOwned + Serialize,
    {
        ensure_collection_schema(stored, expected)?;
        let root: Option<Link<K>> = F::decode(stored.root.as_slice())?;
        let (root, len) = match change {
            MapChange::Associate { key, value } => {
                let insertion = tree_insert(self.pages, root, key, value)?;
                let len = stored
                    .len
                    .checked_add(u64::from(insertion.added))
                    .ok_or_else(|| invalid("collection length overflow"))?;
                (Some(insertion.root), len)
            }
            MapChange::Remove { key } => {
                let deletion = tree_delete::<K, V, F>(self.pages, root, &key)?;
                let len = stored
                    .len
                    .checked_sub(u64::from(deletion.removed))
                    .ok_or_else(|| invalid("collection length underflow"))?;
                (deletion.root, len)
            }
        };
        Ok(StoredCollectionRoot {
            schema: expected,
            root: encode_typed_root::<K, F>(&root)?,
            len,
        })
    }
}

/// Connect an application's closed collection sum to typed durable roots.
///
/// Implementations dispatch on their collection/change enum and call the
/// reader or writer with the key/value types belonging to that variant.
pub trait DurableCollectionFamily<F>: CollectionFamily
where
    F: SnapshotFormat,
    Self::Change: Clone,
{
    fn load(
        stored: &StoredCollectionRoot,
        reader: &mut DurableCollectionReader<'_, F>,
    ) -> io::Result<Self>;

    fn store(
        &self,
        writer: &mut DurableCollectionWriter<'_, F>,
    ) -> io::Result<StoredCollectionRoot>;

    fn apply_stored(
        stored: &StoredCollectionRoot,
        change: Self::Change,
        writer: &mut DurableCollectionWriter<'_, F>,
    ) -> io::Result<StoredCollectionRoot>;

    /// Observational equality used to prove that the physical partial update
    /// implements the same logical `apply_change` result.
    fn equivalent(left: &Self, right: &Self) -> bool;
}

/// A partial-write durable database whose named collections may have different
/// key and value types.
pub struct DurableHeterogeneousDatabaseSystem<T, N, C, P, F> {
    directory: PathBuf,
    schema: u64,
    state: ReferencedState<T>,
    names: PhantomData<fn() -> N>,
    collections: PhantomData<fn() -> (C, P)>,
    format: PhantomData<fn() -> F>,
}

impl<T, N, C, P, F> DurableHeterogeneousDatabaseSystem<T, N, C, P, F>
where
    T: Clone + Ord + DeserializeOwned + Serialize,
    N: Clone + Ord + DeserializeOwned + Serialize,
    C: DurableCollectionFamily<F>,
    C::Change: Clone,
    P: DatabaseConstraint<N, C> + 'static,
    F: SnapshotFormat,
{
    pub fn create(
        directory: impl AsRef<Path>,
        schema: u64,
        database: HeterogeneousDatabase<N, C>,
    ) -> io::Result<Self> {
        validate_logical_database::<N, C, P>(&database)?;
        let directory = directory.as_ref().to_path_buf();
        fs::create_dir_all(&directory)?;
        let guard = shared_anchor(&directory)?;
        let state = read_heterogeneous_state::<T, N, F>(&directory, schema)?;
        drop(guard);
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
            collections: PhantomData,
            format: PhantomData,
        };
        system.publish(move |pages, _, _| {
            let database = write_logical_database::<N, C, F>(pages, &database)?;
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

    pub fn open(directory: impl AsRef<Path>, schema: u64) -> io::Result<Self> {
        let directory = directory.as_ref().to_path_buf();
        let _guard = shared_anchor(&directory)?;
        let state = read_heterogeneous_state::<T, N, F>(&directory, schema)?;
        if state.generation == 0 {
            return Err(io::Error::new(
                io::ErrorKind::NotFound,
                "durable database system does not exist",
            ));
        }
        let system = Self {
            directory,
            schema,
            state,
            names: PhantomData,
            collections: PhantomData,
            format: PhantomData,
        };
        system.validate_all_versions()?;
        Ok(system)
    }

    pub const fn physical_generation(&self) -> u64 {
        self.state.generation
    }

    pub fn refresh(&mut self) -> io::Result<()> {
        *self = Self::open(&self.directory, self.schema)?;
        Ok(())
    }

    /// Rebuild only typed collections reachable from ROOT or retained
    /// candidates, then switch both recovery anchors before deleting the old
    /// arena.
    pub fn compact(&mut self) -> io::Result<CompactionStats> {
        let lock = open_lock(&self.directory)?;
        lock.lock()?;
        let durable = read_heterogeneous_state::<T, N, F>(&self.directory, self.schema)?;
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
        let mut versions = Vec::<(DatabaseAddress<T>, ReferencedDatabaseVersion<N>)>::new();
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
            pending: None,
            leaf_hint: None,
            leaf_boundary: None,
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
                let logical =
                    materialize_logical_database::<N, C, F>(&mut reader, version.database)?;
                validate_logical_database::<N, C, P>(&logical)?;
                let database = write_logical_database::<N, C, F>(&mut writer, &logical)?;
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

    pub fn root(&self) -> io::Result<HeterogeneousDatabase<N, C>> {
        let _guard = guard_snapshot(
            &self.directory,
            self.schema,
            self.state.generation,
            self.state.arena,
            self.state.end,
        )?;
        let mut pages = PageReader::<F>::open(&self.directory, self.state.arena, self.state.end)?;
        let version = heterogeneous_version(
            &mut pages,
            self.state.system_root.clone(),
            &DatabaseAddress::Root,
        )?
        .ok_or_else(|| invalid("ROOT is missing"))?;
        materialize_logical_database::<N, C, F>(&mut pages, version.database)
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
            let root: ReferencedDatabaseVersion<N> = heterogeneous_version(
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

    pub fn change(
        &mut self,
        transaction: T,
        change: HeterogeneousDatabaseChange<N, C>,
    ) -> io::Result<()> {
        self.change_batch(transaction, ApplyBatch(vec![change]))
    }

    pub fn change_batch(
        &mut self,
        transaction: T,
        batch: ApplyBatch<HeterogeneousDatabaseChange<N, C>>,
    ) -> io::Result<()> {
        let changed = batch
            .0
            .iter()
            .map(|change| change.changed_name().clone())
            .collect::<BTreeSet<_>>();
        self.publish(move |pages, system_root, system_len| {
            let address = DatabaseAddress::Candidate(transaction);
            let mut version =
                heterogeneous_version(&mut pages.reader()?, system_root.clone(), &address)?
                    .ok_or_else(missing_candidate)?;
            for change in batch.0 {
                version.database =
                    change_heterogeneous_database::<N, C, F>(pages, version.database, change)?;
            }
            validate_stored_database_delta::<N, C, P, F>(
                pages,
                version.database.clone(),
                &changed,
            )?;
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
            let candidate =
                heterogeneous_version(&mut pages.reader()?, system_root.clone(), &address)?
                    .ok_or_else(missing_candidate)?;
            validate_stored_database::<N, C, P, F>(pages, candidate.database.clone())?;
            let root: ReferencedDatabaseVersion<N> = heterogeneous_version(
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

    fn validate_all_versions(&self) -> io::Result<()> {
        let mut pages = PageReader::<F>::open(&self.directory, self.state.arena, self.state.end)?;
        let mut versions = Vec::<(DatabaseAddress<T>, ReferencedDatabaseVersion<N>)>::new();
        if let Some(root) = self.state.system_root.clone() {
            tree_collect(&mut pages, root, &mut versions)?;
        }
        for (_, version) in versions {
            let logical = materialize_logical_database::<N, C, F>(&mut pages, version.database)?;
            validate_logical_database::<N, C, P>(&logical)?;
        }
        Ok(())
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
        let durable = read_heterogeneous_state::<T, N, F>(&self.directory, self.schema)?;
        if durable.generation != self.state.generation {
            self.state = durable;
            return Err(io::Error::new(
                io::ErrorKind::WouldBlock,
                "root generation changed before publication",
            ));
        }
        ensure_anchor(&self.directory, durable.generation)?;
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
            pending: None,
            leaf_hint: None,
            leaf_boundary: None,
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

fn encode_typed_root<K: Serialize, F: SnapshotFormat>(
    root: &Option<Link<K>>,
) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    F::encode(&mut bytes, root)?;
    Ok(bytes)
}

fn ensure_collection_schema(
    stored: &StoredCollectionRoot,
    expected: CollectionSchema,
) -> io::Result<()> {
    if stored.schema != expected {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "stored collection schema does not match the requested type",
        ));
    }
    Ok(())
}

fn write_logical_database<N, C, F>(
    pages: &mut PageWriter<F>,
    database: &HeterogeneousDatabase<N, C>,
) -> io::Result<ReferencedDatabaseRoot<N>>
where
    N: Clone + Serialize,
    C: DurableCollectionFamily<F>,
    C::Change: Clone,
    F: SnapshotFormat,
{
    let mut collections = Vec::with_capacity(database.len());
    for (name, instance) in database.iter() {
        if instance.schema() != instance.value().schema() {
            return Err(invalid("stored collection schema does not match its value"));
        }
        let stored = C::store(instance.value(), &mut DurableCollectionWriter { pages })?;
        if stored.schema != instance.schema() {
            return Err(invalid("collection writer changed its schema"));
        }
        collections.push((name.clone(), stored));
    }
    let len = collections.len() as u64;
    Ok(ReferencedDatabaseRoot {
        root: build_dense_tree(pages, collections)?,
        len,
    })
}

fn materialize_logical_database<N, C, F>(
    pages: &mut PageReader<F>,
    database: ReferencedDatabaseRoot<N>,
) -> io::Result<HeterogeneousDatabase<N, C>>
where
    N: Clone + Ord + DeserializeOwned,
    C: DurableCollectionFamily<F>,
    C::Change: Clone,
    F: SnapshotFormat,
{
    let mut collections: Vec<(N, StoredCollectionRoot)> = Vec::new();
    if let Some(root) = database.root {
        tree_collect(pages, root, &mut collections)?;
    }
    if collections.len() as u64 != database.len {
        return Err(invalid("database root length does not match its entries"));
    }
    let mut result = HeterogeneousDatabase::new();
    for (name, stored) in collections {
        let collection = C::load(&stored, &mut DurableCollectionReader { pages })?;
        if collection.schema() != stored.schema {
            return Err(invalid("collection reader changed its schema"));
        }
        result = result.with_inserted(name, CollectionInstance::new(collection)?);
    }
    Ok(result)
}

fn validate_logical_database<N, C, P>(database: &HeterogeneousDatabase<N, C>) -> io::Result<()>
where
    N: Clone + Ord,
    C: CollectionFamily,
    P: DatabaseConstraint<N, C>,
{
    for (_, instance) in database.iter() {
        if instance.schema() != instance.value().schema() {
            return Err(invalid("stored collection schema does not match its value"));
        }
        instance.value().validate()?;
    }
    P::validate(database)
}

fn validate_stored_database<N, C, P, F>(
    pages: &mut PageWriter<F>,
    database: ReferencedDatabaseRoot<N>,
) -> io::Result<()>
where
    N: Clone + Ord + DeserializeOwned,
    C: DurableCollectionFamily<F>,
    C::Change: Clone,
    P: DatabaseConstraint<N, C>,
    F: SnapshotFormat,
{
    let logical = materialize_logical_database::<N, C, F>(&mut pages.reader()?, database)?;
    validate_logical_database::<N, C, P>(&logical)
}

fn validate_stored_database_delta<N, C, P, F>(
    pages: &mut PageWriter<F>,
    database: ReferencedDatabaseRoot<N>,
    changed: &BTreeSet<N>,
) -> io::Result<()>
where
    N: Clone + Ord + DeserializeOwned,
    C: DurableCollectionFamily<F>,
    C::Change: Clone,
    P: DatabaseConstraint<N, C> + 'static,
    F: SnapshotFormat,
{
    let Some(plan) = P::complete_incremental_plan() else {
        return validate_stored_database::<N, C, P, F>(pages, database);
    };
    if !plan.belongs_to::<P>() {
        return validate_stored_database::<N, C, P, F>(pages, database);
    }
    let Some(required) = plan.required_collections(changed) else {
        return validate_stored_database::<N, C, P, F>(pages, database);
    };
    let logical =
        materialize_selected_database::<N, C, F>(&mut pages.reader()?, database, &required)?;
    plan.validate_delta(&logical, changed)
}

fn materialize_selected_database<N, C, F>(
    pages: &mut PageReader<F>,
    database: ReferencedDatabaseRoot<N>,
    names: &BTreeSet<N>,
) -> io::Result<HeterogeneousDatabase<N, C>>
where
    N: Clone + Ord + DeserializeOwned,
    C: DurableCollectionFamily<F>,
    C::Change: Clone,
    F: SnapshotFormat,
{
    let mut result = HeterogeneousDatabase::new();
    for name in names {
        let Some(stored) =
            tree_get::<_, StoredCollectionRoot, F>(pages, database.root.clone(), name)?
        else {
            continue;
        };
        let collection = C::load(&stored, &mut DurableCollectionReader { pages })?;
        if collection.schema() != stored.schema {
            return Err(invalid("collection reader changed its schema"));
        }
        result = result.with_inserted(name.clone(), CollectionInstance::new(collection)?);
    }
    Ok(result)
}

fn change_heterogeneous_database<N, C, F>(
    pages: &mut PageWriter<F>,
    mut database: ReferencedDatabaseRoot<N>,
    change: HeterogeneousDatabaseChange<N, C>,
) -> io::Result<ReferencedDatabaseRoot<N>>
where
    N: Clone + Ord + DeserializeOwned + Serialize,
    C: DurableCollectionFamily<F>,
    C::Change: Clone,
    F: SnapshotFormat,
{
    match change {
        HeterogeneousDatabaseChange::CreateCollection { name, collection } => {
            if tree_get::<_, StoredCollectionRoot, F>(
                &mut pages.reader()?,
                database.root.clone(),
                &name,
            )?
            .is_some()
            {
                return Err(io::Error::new(
                    io::ErrorKind::AlreadyExists,
                    "collection already exists",
                ));
            }
            collection.validate()?;
            let expected = collection.schema();
            let stored = C::store(&collection, &mut DurableCollectionWriter { pages })?;
            if stored.schema != expected {
                return Err(invalid("collection writer changed its schema"));
            }
            let insertion = tree_insert(pages, database.root, name, stored)?;
            database.root = Some(insertion.root);
            database.len = database
                .len
                .checked_add(u64::from(insertion.added))
                .ok_or_else(|| invalid("database length overflow"))?;
        }
        HeterogeneousDatabaseChange::ApplyToCollection {
            name,
            change: collection_change,
        } => {
            let stored = tree_get::<_, StoredCollectionRoot, F>(
                &mut pages.reader()?,
                database.root.clone(),
                &name,
            )?
            .ok_or_else(collection_missing)?;
            let expected = C::change_schema(&collection_change);
            ensure_collection_schema(&stored, expected)?;
            let before = C::load(
                &stored,
                &mut DurableCollectionReader {
                    pages: &mut pages.reader()?,
                },
            )?;
            before.validate()?;
            let mut logical = before.clone();
            logical.apply_change(collection_change.clone())?;
            if logical.schema() != expected {
                return Err(invalid("logical apply changed its collection schema"));
            }
            logical.validate()?;
            let changed = C::apply_stored(
                &stored,
                collection_change,
                &mut DurableCollectionWriter { pages },
            )?;
            if changed.schema != expected {
                return Err(invalid("collection writer changed its schema"));
            }
            let collection = C::load(
                &changed,
                &mut DurableCollectionReader {
                    pages: &mut pages.reader()?,
                },
            )?;
            if collection.schema() != expected {
                return Err(invalid("collection reader changed its schema"));
            }
            collection.validate()?;
            if !C::equivalent(&logical, &collection) {
                return Err(invalid(
                    "physical collection update differs from logical apply",
                ));
            }
            let insertion = tree_insert(pages, database.root, name, changed)?;
            database.root = Some(insertion.root);
        }
        HeterogeneousDatabaseChange::MigrateCollection { name, migration } => {
            let stored = tree_get::<_, StoredCollectionRoot, F>(
                &mut pages.reader()?,
                database.root.clone(),
                &name,
            )?
            .ok_or_else(collection_missing)?;
            let (source, target) = C::migration_schemas(&migration);
            validate_schema_migration(source, target)?;
            ensure_collection_schema(&stored, source)?;
            let collection = C::load(
                &stored,
                &mut DurableCollectionReader {
                    pages: &mut pages.reader()?,
                },
            )?;
            if collection.schema() != source {
                return Err(invalid(
                    "collection reader changed the migration source schema",
                ));
            }
            collection.validate()?;
            let migrated = collection.migrate(migration)?;
            if migrated.schema() != target {
                return Err(invalid(
                    "migration result does not match its declared target schema",
                ));
            }
            migrated.validate()?;
            // A schema migration deliberately writes a new immutable typed
            // tree. The previous tree remains reachable from the old
            // database ROOT until commit/compaction decides otherwise.
            let changed = C::store(&migrated, &mut DurableCollectionWriter { pages })?;
            if changed.schema != target {
                return Err(invalid(
                    "collection writer changed the migration target schema",
                ));
            }
            let insertion = tree_insert(pages, database.root, name, changed)?;
            database.root = Some(insertion.root);
        }
        HeterogeneousDatabaseChange::RemoveCollection { name } => {
            let deletion = tree_delete::<_, StoredCollectionRoot, F>(pages, database.root, &name)?;
            if !deletion.removed {
                return Err(collection_missing());
            }
            database.root = deletion.root;
            database.len = database
                .len
                .checked_sub(1)
                .ok_or_else(|| invalid("database length underflow"))?;
        }
    }
    Ok(database)
}

fn heterogeneous_version<T, N, F>(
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

fn read_heterogeneous_state<T, N, F>(
    directory: &Path,
    schema: u64,
) -> io::Result<ReferencedState<T>>
where
    T: Clone + Ord + DeserializeOwned,
    N: DeserializeOwned,
    F: SnapshotFormat,
{
    let Some(anchor) = read_anchor(directory, schema)? else {
        return Ok(ReferencedState {
            arena: 0,
            generation: 0,
            end: 0,
            system_root: None,
            system_len: 0,
        });
    };
    load_heterogeneous_anchor_state::<T, N, F>(directory, anchor)
}

fn load_heterogeneous_anchor_state<T, N, F>(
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
    let mut versions = Vec::<(DatabaseAddress<T>, ReferencedDatabaseVersion<N>)>::new();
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

#[cfg(all(test, feature = "json"))]
mod tests {
    use super::*;
    use crate::{
        CompleteConstraintRule, CompleteConstraintRuleSet, CompleteIncrementalConstraint,
        ConstraintDependencies, Json, One, apply, restrict,
    };
    use std::cell::Cell;

    const PEOPLE: CollectionSchema = CollectionSchema::new(101, 1);
    const PEOPLE_V2: CollectionSchema = CollectionSchema::new(101, 2);
    const EVENTS: CollectionSchema = CollectionSchema::new(102, 1);

    #[derive(Clone)]
    enum Family {
        People(PersistentBPlusTree<String, u8>),
        PeopleV2(PersistentBPlusTree<String, u16>),
        Events(PersistentBPlusTree<u64, String>),
    }

    #[derive(Clone)]
    enum Change {
        People(MapChange<String, u8>),
        Events(MapChange<u64, String>),
        CorruptPhysicalForTest(MapChange<String, u8>),
    }

    enum Migration {
        PeopleV1ToV2,
    }

    thread_local! {
        static PEOPLE_LOADS: Cell<usize> = const { Cell::new(0) };
        static EVENT_LOADS: Cell<usize> = const { Cell::new(0) };
    }

    impl CollectionFamily for Family {
        type Change = Change;
        type Migration = Migration;

        fn schema(&self) -> CollectionSchema {
            match self {
                Self::People(_) => PEOPLE,
                Self::PeopleV2(_) => PEOPLE_V2,
                Self::Events(_) => EVENTS,
            }
        }

        fn change_schema(change: &Self::Change) -> CollectionSchema {
            match change {
                Change::People(_) => PEOPLE,
                Change::Events(_) => EVENTS,
                Change::CorruptPhysicalForTest(_) => PEOPLE,
            }
        }

        fn validate(&self) -> io::Result<()> {
            match self {
                Self::People(people) if people.iter().any(|(_, age)| *age > 120) => {
                    Err(invalid("invalid person age"))
                }
                Self::Events(events) if events.iter().any(|(_, text)| text.is_empty()) => {
                    Err(invalid("empty event"))
                }
                Self::PeopleV2(people) if people.iter().any(|(_, age)| *age > 150) => {
                    Err(invalid("invalid v2 person age"))
                }
                Self::People(_) | Self::PeopleV2(_) | Self::Events(_) => Ok(()),
            }
        }

        fn apply_change(&mut self, change: Self::Change) -> io::Result<()> {
            match (self, change) {
                (Self::People(collection), Change::People(change)) => apply(collection, change),
                (Self::People(collection), Change::CorruptPhysicalForTest(change)) => {
                    apply(collection, change)
                }
                (Self::Events(collection), Change::Events(change)) => apply(collection, change),
                _ => Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "change variant mismatch",
                )),
            }
        }

        fn migration_schemas(migration: &Self::Migration) -> (CollectionSchema, CollectionSchema) {
            match migration {
                Migration::PeopleV1ToV2 => (PEOPLE, PEOPLE_V2),
            }
        }

        fn migrate(self, migration: Self::Migration) -> io::Result<Self> {
            match (self, migration) {
                (Self::People(people), Migration::PeopleV1ToV2) => {
                    let mut migrated = PersistentBPlusTree::new();
                    for (name, age) in people.iter() {
                        migrated = migrated.with_inserted(name.clone(), u16::from(*age));
                    }
                    Ok(Self::PeopleV2(migrated))
                }
                _ => Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "collection migration variant mismatch",
                )),
            }
        }
    }

    impl DurableCollectionFamily<Json> for Family {
        fn load(
            stored: &StoredCollectionRoot,
            reader: &mut DurableCollectionReader<'_, Json>,
        ) -> io::Result<Self> {
            match stored.schema() {
                PEOPLE => {
                    PEOPLE_LOADS.set(PEOPLE_LOADS.get() + 1);
                    Ok(Self::People(reader.materialize(stored, PEOPLE)?))
                }
                PEOPLE_V2 => {
                    PEOPLE_LOADS.set(PEOPLE_LOADS.get() + 1);
                    Ok(Self::PeopleV2(reader.materialize(stored, PEOPLE_V2)?))
                }
                EVENTS => {
                    EVENT_LOADS.set(EVENT_LOADS.get() + 1);
                    Ok(Self::Events(reader.materialize(stored, EVENTS)?))
                }
                _ => Err(invalid("unknown collection schema")),
            }
        }

        fn store(
            &self,
            writer: &mut DurableCollectionWriter<'_, Json>,
        ) -> io::Result<StoredCollectionRoot> {
            match self {
                Self::People(collection) => writer.write(PEOPLE, collection),
                Self::PeopleV2(collection) => writer.write(PEOPLE_V2, collection),
                Self::Events(collection) => writer.write(EVENTS, collection),
            }
        }

        fn apply_stored(
            stored: &StoredCollectionRoot,
            change: Self::Change,
            writer: &mut DurableCollectionWriter<'_, Json>,
        ) -> io::Result<StoredCollectionRoot> {
            match change {
                Change::People(change) => writer.apply(stored, PEOPLE, change),
                Change::Events(change) => writer.apply(stored, EVENTS, change),
                Change::CorruptPhysicalForTest(_) => Ok(stored.clone()),
            }
        }

        fn equivalent(left: &Self, right: &Self) -> bool {
            match (left, right) {
                (Self::People(left), Self::People(right)) => left.iter().eq(right.iter()),
                (Self::PeopleV2(left), Self::PeopleV2(right)) => left.iter().eq(right.iter()),
                (Self::Events(left), Self::Events(right)) => left.iter().eq(right.iter()),
                _ => false,
            }
        }
    }

    struct Names;

    impl DatabaseConstraint<String, Family> for Names {
        fn validate(database: &HeterogeneousDatabase<String, Family>) -> io::Result<()> {
            if database.iter().any(|(name, instance)| {
                !matches!(
                    (name.as_str(), instance.value()),
                    ("people", Family::People(_))
                        | ("people", Family::PeopleV2(_))
                        | ("events", Family::Events(_))
                )
            }) {
                return Err(invalid("name and collection schema disagree"));
            }
            Ok(())
        }
    }

    enum NameRule {
        People,
        Events,
    }

    impl CompleteConstraintRule<String, Family> for NameRule {
        fn dependencies(&self) -> ConstraintDependencies<String> {
            ConstraintDependencies::Collections(vec![match self {
                Self::People => "people".to_owned(),
                Self::Events => "events".to_owned(),
            }])
        }

        fn validate(&self, observed: &HeterogeneousDatabase<String, Family>) -> io::Result<()> {
            let valid = observed.iter().all(|(name, collection)| match self {
                Self::People => {
                    name == "people"
                        && matches!(collection.value(), Family::People(_) | Family::PeopleV2(_))
                }
                Self::Events => name == "events" && matches!(collection.value(), Family::Events(_)),
            });
            if valid {
                Ok(())
            } else {
                Err(invalid("name and collection schema disagree"))
            }
        }
    }

    struct NameRules;

    impl CompleteConstraintRuleSet<String, Family> for NameRules {
        type Rule = NameRule;

        fn rules() -> Vec<Self::Rule> {
            vec![NameRule::People, NameRule::Events]
        }
    }

    type System = DurableHeterogeneousDatabaseSystem<u64, String, Family, Names, Json>;
    type IncrementalSystem = DurableHeterogeneousDatabaseSystem<
        u64,
        String,
        Family,
        CompleteIncrementalConstraint<NameRules>,
        Json,
    >;

    fn empty_system(directory: &Path) -> io::Result<System> {
        System::create(directory, 91, HeterogeneousDatabase::new())
    }

    #[test]
    fn stale_heterogeneous_root_requires_refresh_after_reuse() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut writer = empty_system(dir.path())?;
        let mut reader = System::open(dir.path(), 91)?;
        writer.compact()?;
        writer.compact()?;
        assert!(matches!(reader.root(), Err(e) if e.kind() == io::ErrorKind::WouldBlock));
        reader.refresh()?;
        let _ = reader.root()?;
        Ok(())
    }

    fn stored_collection(system: &System, name: &str) -> io::Result<StoredCollectionRoot> {
        let mut pages =
            PageReader::<Json>::open(&system.directory, system.state.arena, system.state.end)?;
        let version: ReferencedDatabaseVersion<String> = heterogeneous_version(
            &mut pages,
            system.state.system_root.clone(),
            &DatabaseAddress::Root,
        )?
        .ok_or_else(|| invalid("ROOT is missing"))?;
        tree_get(&mut pages, version.database.root, &name.to_owned())?
            .ok_or_else(collection_missing)
    }

    #[test]
    fn different_collection_types_round_trip_through_partial_roots() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let mut system = empty_system(directory.path())?;
        system.begin(1)?;
        system.change_batch(
            1,
            ApplyBatch(vec![
                HeterogeneousDatabaseChange::CreateCollection {
                    name: "people".to_owned(),
                    collection: Family::People(PersistentBPlusTree::new()),
                },
                HeterogeneousDatabaseChange::CreateCollection {
                    name: "events".to_owned(),
                    collection: Family::Events(PersistentBPlusTree::new()),
                },
                HeterogeneousDatabaseChange::ApplyToCollection {
                    name: "people".to_owned(),
                    change: Change::People(MapChange::Associate {
                        key: "alice".to_owned(),
                        value: 20,
                    }),
                },
                HeterogeneousDatabaseChange::ApplyToCollection {
                    name: "events".to_owned(),
                    change: Change::Events(MapChange::Associate {
                        key: 7,
                        value: "created".to_owned(),
                    }),
                },
            ]),
        )?;
        system.commit(1)?;
        drop(system);

        let mut system = System::open(directory.path(), 91)?;
        let root = system.root()?;
        let people = restrict(&root, One("people".to_owned()))
            .next()
            .map(|(_, value)| value.value())
            .expect("people");
        let Family::People(people) = people else {
            panic!("people schema");
        };
        assert_eq!(people.get(&"alice".to_owned()), Some(&20));
        let events = restrict(&root, One("events".to_owned()))
            .next()
            .map(|(_, value)| value.value())
            .expect("events");
        let Family::Events(events) = events else {
            panic!("events schema");
        };
        assert_eq!(events.get(&7), Some(&"created".to_owned()));
        system.compact()?;
        let compacted = system.root()?;
        assert!(
            restrict(&compacted, One("people".to_owned()))
                .next()
                .is_some()
        );
        Ok(())
    }

    #[test]
    fn schema_migration_rebuilds_one_immutable_typed_tree() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let mut system = empty_system(directory.path())?;
        system.begin(1)?;
        system.change_batch(
            1,
            ApplyBatch(vec![
                HeterogeneousDatabaseChange::CreateCollection {
                    name: "people".to_owned(),
                    collection: Family::People(PersistentBPlusTree::new()),
                },
                HeterogeneousDatabaseChange::ApplyToCollection {
                    name: "people".to_owned(),
                    change: Change::People(MapChange::Associate {
                        key: "alice".to_owned(),
                        value: 20,
                    }),
                },
            ]),
        )?;
        system.commit(1)?;
        let v1_root = stored_collection(&system, "people")?;
        assert_eq!(v1_root.schema(), PEOPLE);

        system.begin(2)?;
        system.change(
            2,
            HeterogeneousDatabaseChange::MigrateCollection {
                name: "people".to_owned(),
                migration: Migration::PeopleV1ToV2,
            },
        )?;
        // Candidate pages exist, but the adopted ROOT still exposes v1.
        assert_eq!(stored_collection(&system, "people")?, v1_root);
        system.commit(2)?;

        let v2_root = stored_collection(&system, "people")?;
        assert_eq!(v2_root.schema(), PEOPLE_V2);
        assert_ne!(v2_root, v1_root);
        drop(system);

        let mut reopened = System::open(directory.path(), 91)?;
        let root = reopened.root()?;
        let collection = restrict(&root, One("people".to_owned()))
            .next()
            .map(|(_, value)| value.value())
            .expect("people");
        let Family::PeopleV2(people) = collection else {
            panic!("reopen must decode the migrated schema");
        };
        assert_eq!(people.get(&"alice".to_owned()), Some(&20_u16));
        reopened.compact()?;
        assert_eq!(stored_collection(&reopened, "people")?.schema(), PEOPLE_V2);
        Ok(())
    }

    #[test]
    fn durable_delta_validation_loads_no_unaffected_collection() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let mut system =
            IncrementalSystem::create(directory.path(), 92, HeterogeneousDatabase::new())?;
        system.begin(1)?;
        system.change_batch(
            1,
            ApplyBatch(vec![
                HeterogeneousDatabaseChange::CreateCollection {
                    name: "people".to_owned(),
                    collection: Family::People(PersistentBPlusTree::new()),
                },
                HeterogeneousDatabaseChange::CreateCollection {
                    name: "events".to_owned(),
                    collection: Family::Events(PersistentBPlusTree::new()),
                },
            ]),
        )?;
        system.commit(1)?;

        PEOPLE_LOADS.set(0);
        EVENT_LOADS.set(0);
        system.begin(2)?;
        system.change(
            2,
            HeterogeneousDatabaseChange::ApplyToCollection {
                name: "people".to_owned(),
                change: Change::People(MapChange::Associate {
                    key: "alice".to_owned(),
                    value: 20,
                }),
            },
        )?;
        assert!(PEOPLE_LOADS.get() > 0);
        assert_eq!(EVENT_LOADS.get(), 0);
        Ok(())
    }

    #[test]
    fn ordinary_constraint_falls_back_to_full_database_validation() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let mut system = empty_system(directory.path())?;
        system.begin(1)?;
        system.change_batch(
            1,
            ApplyBatch(vec![
                HeterogeneousDatabaseChange::CreateCollection {
                    name: "people".to_owned(),
                    collection: Family::People(PersistentBPlusTree::new()),
                },
                HeterogeneousDatabaseChange::CreateCollection {
                    name: "events".to_owned(),
                    collection: Family::Events(PersistentBPlusTree::new()),
                },
            ]),
        )?;
        system.commit(1)?;

        PEOPLE_LOADS.set(0);
        EVENT_LOADS.set(0);
        system.begin(2)?;
        system.change(
            2,
            HeterogeneousDatabaseChange::ApplyToCollection {
                name: "people".to_owned(),
                change: Change::People(MapChange::Associate {
                    key: "alice".to_owned(),
                    value: 20,
                }),
            },
        )?;
        assert!(PEOPLE_LOADS.get() > 0);
        assert!(EVENT_LOADS.get() > 0);
        Ok(())
    }

    #[test]
    fn individual_or_database_constraint_failure_publishes_nothing() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let mut system = empty_system(directory.path())?;
        system.begin(1)?;
        let generation = system.physical_generation();
        let result = system.change_batch(
            1,
            ApplyBatch(vec![
                HeterogeneousDatabaseChange::CreateCollection {
                    name: "people".to_owned(),
                    collection: Family::People(PersistentBPlusTree::new()),
                },
                HeterogeneousDatabaseChange::ApplyToCollection {
                    name: "people".to_owned(),
                    change: Change::People(MapChange::Associate {
                        key: "alice".to_owned(),
                        value: 121,
                    }),
                },
            ]),
        );
        assert_eq!(
            result.err().map(|error| error.kind()),
            Some(io::ErrorKind::InvalidData)
        );
        assert_eq!(system.physical_generation(), generation);

        let wrong_name = system.change(
            1,
            HeterogeneousDatabaseChange::CreateCollection {
                name: "events".to_owned(),
                collection: Family::People(PersistentBPlusTree::new()),
            },
        );
        assert_eq!(
            wrong_name.err().map(|error| error.kind()),
            Some(io::ErrorKind::InvalidData)
        );
        assert_eq!(system.physical_generation(), generation);
        Ok(())
    }

    #[test]
    fn changing_one_type_keeps_the_other_typed_root_shared() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let mut system = empty_system(directory.path())?;
        system.begin(1)?;
        system.change_batch(
            1,
            ApplyBatch(vec![
                HeterogeneousDatabaseChange::CreateCollection {
                    name: "people".to_owned(),
                    collection: Family::People(
                        PersistentBPlusTree::new().with_inserted("alice".to_owned(), 20),
                    ),
                },
                HeterogeneousDatabaseChange::CreateCollection {
                    name: "events".to_owned(),
                    collection: Family::Events(PersistentBPlusTree::new()),
                },
            ]),
        )?;
        system.commit(1)?;
        let people_before = stored_collection(&system, "people")?;

        system.begin(2)?;
        system.change(
            2,
            HeterogeneousDatabaseChange::ApplyToCollection {
                name: "events".to_owned(),
                change: Change::Events(MapChange::Associate {
                    key: 1,
                    value: "only event changed".to_owned(),
                }),
            },
        )?;
        system.commit(2)?;

        assert_eq!(stored_collection(&system, "people")?, people_before);
        Ok(())
    }

    #[test]
    fn physical_dispatch_must_equal_the_logical_apply_result() -> io::Result<()> {
        let directory = tempfile::tempdir()?;
        let mut system = empty_system(directory.path())?;
        system.begin(1)?;
        system.change(
            1,
            HeterogeneousDatabaseChange::CreateCollection {
                name: "people".to_owned(),
                collection: Family::People(PersistentBPlusTree::new()),
            },
        )?;
        let generation = system.physical_generation();
        let result = system.change(
            1,
            HeterogeneousDatabaseChange::ApplyToCollection {
                name: "people".to_owned(),
                change: Change::CorruptPhysicalForTest(MapChange::Associate {
                    key: "alice".to_owned(),
                    value: 20,
                }),
            },
        );
        assert_eq!(
            result.err().map(|error| error.kind()),
            Some(io::ErrorKind::InvalidData)
        );
        assert_eq!(system.physical_generation(), generation);
        Ok(())
    }
}
