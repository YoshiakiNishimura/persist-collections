use crate::restricted_apply::{RestrictedApply, ValidState};
use crate::{
    ApplyBatch, ApplyRule, Associate, Collection, MapChange, One, PersistentBPlusTree, RemoveByKey,
    apply, restrict,
};
use persist_collections_proof_kernel::{
    GenerationError, candidate_generation_valid, committed_generation, incremental_constraint_valid,
};
use serde::{Deserialize, Serialize};
use std::{any::TypeId, collections::BTreeSet, io, marker::PhantomData};

/// A database is a finite partial function from collection names to collections.
pub type Database<N, C> = PersistentBPlusTree<N, C>;

/// Stable identity of one collection type in a heterogeneous database.
///
/// `identity` identifies the logical key/value contract. `version` advances
/// whenever that contract changes. Neither field is inferred from a Rust type
/// name, because compiler paths are not a durable storage contract.
#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
pub struct CollectionSchema {
    pub identity: u128,
    pub version: u32,
}

impl CollectionSchema {
    pub const fn new(identity: u128, version: u32) -> Self {
        Self { identity, version }
    }
}

/// The disjoint union of collection types admitted by one database.
///
/// Applications normally implement this trait for an enum whose variants
/// contain differently typed collections. Its change type is another enum
/// with one variant per collection type. Each variant owns its individual
/// invariant in [`Self::validate`] and its closed change language in
/// [`Self::apply_change`]. Its migration type closes the allowed transitions
/// between schema versions through [`Self::migrate`].
pub trait CollectionFamily: Clone {
    /// Same-schema changes admitted by this family.
    type Change;
    /// Version-changing transformations admitted by this family.
    type Migration;

    /// Identify the concrete collection variant and its contract version.
    fn schema(&self) -> CollectionSchema;

    /// Identify the only collection variant to which a change may apply.
    fn change_schema(change: &Self::Change) -> CollectionSchema;

    /// Check the invariant specific to this concrete collection.
    fn validate(&self) -> io::Result<()>;

    /// Apply one change from the family's closed change language.
    fn apply_change(&mut self, change: Self::Change) -> io::Result<()>;

    /// Declare the source and target contracts of one closed schema migration.
    fn migration_schemas(migration: &Self::Migration) -> (CollectionSchema, CollectionSchema);

    /// Rebuild one collection under a newer contract.
    ///
    /// Implementations consume the old value so callers cannot accidentally
    /// continue using a partially migrated collection.
    fn migrate(self, migration: Self::Migration) -> io::Result<Self>;
}

/// One collection value paired with its persisted schema witness.
///
/// The fields are private so normal construction and change paths cannot make
/// the witness disagree with the collection variant. Deserialization may
/// produce arbitrary input, so [`HeterogeneousDatabaseSystem::new`] checks the
/// stored witness before accepting it.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct CollectionInstance<C> {
    schema: CollectionSchema,
    collection: C,
}

impl<C: CollectionFamily> CollectionInstance<C> {
    pub fn new(collection: C) -> io::Result<Self> {
        collection.validate()?;
        Ok(Self {
            schema: collection.schema(),
            collection,
        })
    }

    pub const fn schema(&self) -> CollectionSchema {
        self.schema
    }

    pub const fn value(&self) -> &C {
        &self.collection
    }

    fn validate(&self) -> io::Result<()> {
        if self.schema != self.collection.schema() {
            return Err(invalid_system(
                "stored collection schema does not match its value",
            ));
        }
        self.collection.validate()
    }
}

/// A finite partial function from names to schema-tagged collection values.
pub type HeterogeneousDatabase<N, C> = Database<N, CollectionInstance<C>>;

/// A constraint spanning the complete set of named collections.
///
/// Individual value constraints belong to [`CollectionFamily::validate`].
/// This second layer expresses relations such as allowed name/schema pairs,
/// foreign-key-like references, and agreement between primary collections and
/// secondary indexes.
pub trait DatabaseConstraint<N, C> {
    fn validate(database: &HeterogeneousDatabase<N, C>) -> io::Result<()>;

    #[doc(hidden)]
    fn complete_incremental_plan() -> Option<CompleteConstraintPlan<N, C>> {
        None
    }
}

/// The collection dependency of one constraint rule.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ConstraintDependencies<N> {
    /// The rule observes every collection and therefore requires full loading.
    All,
    /// The rule observes only these named collections.
    Collections(Vec<N>),
}

/// One independently checkable database rule.
///
/// The validator receives a projection containing only its declared
/// dependencies. This makes an unaffected rule's observation identical before
/// and after a change, which is the premise used by the completeness proof.
pub trait CompleteConstraintRule<N, C> {
    fn dependencies(&self) -> ConstraintDependencies<N>;
    fn validate(&self, observed: &HeterogeneousDatabase<N, C>) -> io::Result<()>;
}

/// Supplies the finite rule set of a complete incremental constraint.
pub trait CompleteConstraintRuleSet<N, C> {
    type Rule: CompleteConstraintRule<N, C> + 'static;

    fn rules() -> Vec<Self::Rule>;
}

/// A database constraint whose full and differential checks are derived from
/// the same dependency-restricted rules.
pub struct CompleteIncrementalConstraint<R>(PhantomData<fn() -> R>);

/// An opaque proof-carrying validation plan.
///
/// Its fields and constructor are private. The only public way to obtain one
/// is [`CompleteIncrementalConstraint`], which derives full and differential
/// validation from the same rules.
pub struct CompleteConstraintPlan<N, C> {
    owner: TypeId,
    rules: Vec<PlannedConstraintRule<N, C>>,
}

struct PlannedConstraintRule<N, C> {
    dependencies: ConstraintDependencies<N>,
    rule: Box<dyn CompleteConstraintRule<N, C>>,
}

impl<N, C, R> DatabaseConstraint<N, C> for CompleteIncrementalConstraint<R>
where
    N: Clone + Ord + 'static,
    C: CollectionFamily + 'static,
    R: CompleteConstraintRuleSet<N, C> + 'static,
{
    fn validate(database: &HeterogeneousDatabase<N, C>) -> io::Result<()> {
        Self::complete_incremental_plan()
            .expect("complete incremental constraints always provide a plan")
            .validate_full(database)
    }

    fn complete_incremental_plan() -> Option<CompleteConstraintPlan<N, C>> {
        Some(CompleteConstraintPlan {
            owner: TypeId::of::<Self>(),
            rules: R::rules()
                .into_iter()
                .map(|rule| PlannedConstraintRule {
                    dependencies: rule.dependencies(),
                    rule: Box::new(rule),
                })
                .collect(),
        })
    }
}

impl<N, C> CompleteConstraintPlan<N, C>
where
    N: Clone + Ord,
    C: CollectionFamily,
{
    pub(crate) fn validate_full(&self, database: &HeterogeneousDatabase<N, C>) -> io::Result<()> {
        self.validate_rules(database, self.rules.iter())
    }

    pub(crate) fn validate_delta(
        &self,
        database: &HeterogeneousDatabase<N, C>,
        changed: &BTreeSet<N>,
    ) -> io::Result<()> {
        self.validate_rules(
            database,
            self.rules
                .iter()
                .filter(|rule| dependencies_intersect(&rule.dependencies, changed)),
        )
    }

    pub(crate) fn required_collections(&self, changed: &BTreeSet<N>) -> Option<BTreeSet<N>> {
        let mut required = BTreeSet::new();
        for rule in &self.rules {
            if !dependencies_intersect(&rule.dependencies, changed) {
                continue;
            }
            match &rule.dependencies {
                ConstraintDependencies::All => return None,
                ConstraintDependencies::Collections(names) => {
                    required.extend(names.iter().cloned());
                }
            }
        }
        Some(required)
    }

    pub(crate) fn belongs_to<P: 'static>(&self) -> bool {
        self.owner == TypeId::of::<P>()
    }

    fn validate_rules<'a>(
        &self,
        database: &HeterogeneousDatabase<N, C>,
        rules: impl Iterator<Item = &'a PlannedConstraintRule<N, C>>,
    ) -> io::Result<()>
    where
        N: 'a,
        C: 'a,
    {
        let mut first_error = None;
        for rule in rules {
            let observed = project_database(database, &rule.dependencies);
            if let Err(error) = rule.rule.validate(&observed)
                && first_error.is_none()
            {
                first_error = Some(error);
            }
        }
        if incremental_constraint_valid(first_error.is_none()) {
            Ok(())
        } else {
            Err(first_error.expect("a rejected rule records its error"))
        }
    }
}

fn dependencies_intersect<N: Ord>(
    dependencies: &ConstraintDependencies<N>,
    changed: &BTreeSet<N>,
) -> bool {
    match dependencies {
        ConstraintDependencies::All => true,
        ConstraintDependencies::Collections(names) => {
            names.iter().any(|name| changed.contains(name))
        }
    }
}

fn project_database<N, C>(
    database: &HeterogeneousDatabase<N, C>,
    dependencies: &ConstraintDependencies<N>,
) -> HeterogeneousDatabase<N, C>
where
    N: Clone + Ord,
    C: CollectionFamily,
{
    match dependencies {
        ConstraintDependencies::All => database.clone(),
        ConstraintDependencies::Collections(names) => names.iter().fold(
            HeterogeneousDatabase::new(),
            |projected, name| match database.get(name) {
                Some(collection) => projected.with_inserted(name.clone(), collection.clone()),
                None => projected,
            },
        ),
    }
}

/// The database-wide predicate that accepts every database.
pub struct NoDatabaseConstraint;

impl<N, C> DatabaseConstraint<N, C> for NoDatabaseConstraint {
    fn validate(_database: &HeterogeneousDatabase<N, C>) -> io::Result<()> {
        Ok(())
    }
}

/// The closed change language for a heterogeneous database.
pub enum HeterogeneousDatabaseChange<N, C: CollectionFamily> {
    CreateCollection { name: N, collection: C },
    ApplyToCollection { name: N, change: C::Change },
    MigrateCollection { name: N, migration: C::Migration },
    RemoveCollection { name: N },
}

impl<N, C: CollectionFamily> HeterogeneousDatabaseChange<N, C> {
    pub(crate) const fn changed_name(&self) -> &N {
        match self {
            Self::CreateCollection { name, .. }
            | Self::ApplyToCollection { name, .. }
            | Self::MigrateCollection { name, .. }
            | Self::RemoveCollection { name } => name,
        }
    }
}

impl<N, C> ApplyRule<HeterogeneousDatabase<N, C>> for HeterogeneousDatabaseChange<N, C>
where
    N: Clone + Ord,
    C: CollectionFamily,
{
    fn apply_to(self, database: &mut HeterogeneousDatabase<N, C>) -> io::Result<()> {
        match self {
            Self::CreateCollection { name, collection } => {
                if restrict(database, One(name.clone())).next().is_some() {
                    return Err(io::Error::new(
                        io::ErrorKind::AlreadyExists,
                        "collection already exists",
                    ));
                }
                let collection = CollectionInstance::new(collection)?;
                apply(
                    database,
                    Associate {
                        key: name,
                        value: collection,
                    },
                )
            }
            Self::ApplyToCollection {
                name,
                change: collection_change,
            } => {
                let expected = C::change_schema(&collection_change);
                let mut collection = restrict(database, One(name.clone()))
                    .next()
                    .map(|(_, collection)| collection.clone())
                    .ok_or_else(collection_missing)?;
                collection.validate()?;
                if collection.schema != expected {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        "change targets a different collection schema",
                    ));
                }
                collection.collection.apply_change(collection_change)?;
                if collection.collection.schema() != expected {
                    return Err(invalid_system("collection schema changed during apply"));
                }
                collection.validate()?;
                apply(
                    database,
                    Associate {
                        key: name,
                        value: collection,
                    },
                )
            }
            Self::MigrateCollection { name, migration } => {
                let (source, target) = C::migration_schemas(&migration);
                validate_schema_migration(source, target)?;
                let collection = restrict(database, One(name.clone()))
                    .next()
                    .map(|(_, collection)| collection.clone())
                    .ok_or_else(collection_missing)?;
                collection.validate()?;
                if collection.schema != source {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        "migration source does not match the stored collection schema",
                    ));
                }
                let migrated = collection.collection.migrate(migration)?;
                if migrated.schema() != target {
                    return Err(invalid_system(
                        "migration result does not match its declared target schema",
                    ));
                }
                let migrated = CollectionInstance::new(migrated)?;
                apply(
                    database,
                    Associate {
                        key: name,
                        value: migrated,
                    },
                )
            }
            Self::RemoveCollection { name } => {
                if restrict(database, One(name.clone())).next().is_none() {
                    return Err(collection_missing());
                }
                apply(database, RemoveByKey(name))
            }
        }
    }
}

pub(crate) fn validate_schema_migration(
    source: CollectionSchema,
    target: CollectionSchema,
) -> io::Result<()> {
    if source.identity != target.identity {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "schema migration must preserve the collection identity",
        ));
    }
    if target.version <= source.version {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "schema migration must advance the collection version",
        ));
    }
    Ok(())
}

/// The closed change language for a database of named ordered maps.
///
/// Collection creation and removal are explicit. An entry change can only be
/// applied to an existing collection, so a miss cannot silently create a
/// collection or replace its complete value.
pub enum DatabaseChange<N, K, V> {
    CreateCollection { name: N },
    ApplyToCollection { name: N, change: MapChange<K, V> },
    RemoveCollection { name: N },
}

impl<N, K, V> ApplyRule<Database<N, PersistentBPlusTree<K, V>>> for DatabaseChange<N, K, V>
where
    N: Clone + Ord,
    K: Clone + Ord,
{
    fn apply_to(self, database: &mut Database<N, PersistentBPlusTree<K, V>>) -> io::Result<()> {
        match self {
            Self::CreateCollection { name } => {
                if restrict(database, One(name.clone())).next().is_some() {
                    return Err(io::Error::new(
                        io::ErrorKind::AlreadyExists,
                        "collection already exists",
                    ));
                }
                apply(
                    database,
                    Associate {
                        key: name,
                        value: PersistentBPlusTree::new(),
                    },
                )
            }
            Self::ApplyToCollection {
                name,
                change: collection_change,
            } => {
                let mut collection = restrict(database, One(name.clone()))
                    .next()
                    .map(|(_, collection)| collection.clone())
                    .ok_or_else(collection_missing)?;
                apply(&mut collection, collection_change)?;
                apply(
                    database,
                    Associate {
                        key: name,
                        value: collection,
                    },
                )
            }
            Self::RemoveCollection { name } => {
                if restrict(database, One(name.clone())).next().is_none() {
                    return Err(collection_missing());
                }
                apply(database, RemoveByKey(name))
            }
        }
    }
}

/// Addresses in the set of database versions.
#[derive(Clone, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
pub(crate) enum DatabaseAddress<T> {
    /// The adopted database.
    Root,
    /// Another database in the same set that may later become ROOT.
    Candidate(T),
}

/// One database element and the generation from which it was derived.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub(crate) struct DatabaseVersion<D> {
    pub generation: u64,
    pub database: D,
}

/// The mathematical database system represented as one persistent set.
///
/// `restrict` is its observation relation, `apply` is its transition relation,
/// and the element at [`DatabaseAddress::Root`] is the currently adopted
/// database. No separate state type is required.
pub(crate) type DatabaseSystem<T, D> = PersistentBPlusTree<DatabaseAddress<T>, DatabaseVersion<D>>;

/// The complete logical change language admitted by a constrained database.
///
/// Adding another database operation requires adding a variant here and
/// implementing it in the single restricted transition below.
pub enum DatabaseOperation<T, C> {
    Begin(T),
    Change { transaction: T, change: C },
    Rollback(T),
    Commit(T),
}

struct DatabaseOperationSet<T, D>(PhantomData<fn() -> (T, D)>);

impl<T, D> RestrictedApply<DatabaseSystem<T, D>> for DatabaseOperationSet<T, D>
where
    T: Clone + Ord,
    D: Clone + Collection,
{
    type Change = DatabaseOperation<T, D::Change>;
    type Error = io::Error;

    fn validate(system: &DatabaseSystem<T, D>) -> io::Result<()> {
        let root_generation = restrict(system, One(DatabaseAddress::Root))
            .next()
            .map(|(_, version)| version.generation)
            .ok_or_else(|| invalid_system("ROOT is missing"))?;
        if restrict(system, crate::All).any(|(address, version)| {
            matches!(address, DatabaseAddress::Candidate(_))
                && !candidate_generation_valid(root_generation, version.generation)
        }) {
            return Err(invalid_system("candidate generation is newer than ROOT"));
        }
        Ok(())
    }

    fn apply(
        system: &DatabaseSystem<T, D>,
        operation: Self::Change,
    ) -> io::Result<DatabaseSystem<T, D>> {
        let mut candidate = system.clone();
        match operation {
            DatabaseOperation::Begin(transaction) => begin(&mut candidate, transaction)?,
            DatabaseOperation::Change {
                transaction,
                change: database_change,
            } => change(&mut candidate, transaction, database_change)?,
            DatabaseOperation::Rollback(transaction) => rollback(&mut candidate, transaction)?,
            DatabaseOperation::Commit(transaction) => commit(&mut candidate, transaction)?,
        }
        Ok(candidate)
    }
}

/// A database state that can advance only through [`DatabaseOperation`].
///
/// Its raw set has no mutable public accessor. Every successful transition is
/// checked for a ROOT and valid candidate generations before it is returned.
pub struct ConstrainedDatabaseSystem<T, D> {
    state: ValidState<DatabaseSystem<T, D>, DatabaseOperationSet<T, D>>,
}

impl<T, D> Clone for ConstrainedDatabaseSystem<T, D>
where
    T: Clone + Ord,
    D: Clone + Collection,
{
    fn clone(&self) -> Self {
        Self {
            state: self.state.clone(),
        }
    }
}

impl<T, D> ConstrainedDatabaseSystem<T, D>
where
    T: Clone + Ord,
    D: Clone + Collection,
{
    /// Create the initial valid state with generation zero at ROOT.
    pub fn new(database: D) -> io::Result<Self> {
        Self::try_from_raw(new_system(database)?)
    }

    /// Apply one operation from the closed database change language.
    #[must_use = "a successful database apply returns a new valid state"]
    pub fn apply(&self, operation: DatabaseOperation<T, D::Change>) -> io::Result<Self> {
        Ok(Self {
            state: self.state.apply(operation)?,
        })
    }

    /// Select the currently adopted database.
    pub fn root(&self) -> &D {
        root(self.state.get()).expect("ValidState guarantees one ROOT")
    }

    pub(crate) fn try_from_raw(system: DatabaseSystem<T, D>) -> io::Result<Self> {
        Ok(Self {
            state: ValidState::try_new(system)?,
        })
    }

    pub(crate) fn raw(&self) -> &DatabaseSystem<T, D> {
        self.state.get()
    }
}

impl<T, N, K, V> ConstrainedDatabaseSystem<T, Database<N, PersistentBPlusTree<K, V>>>
where
    T: Clone + Ord,
    N: Clone + Ord,
    K: Clone + Ord,
{
    /// Apply one operation from the named-map database change language.
    #[must_use = "a successful database apply returns a new valid state"]
    pub fn apply_database_operation(
        &self,
        operation: DatabaseOperation<T, DatabaseChange<N, K, V>>,
    ) -> io::Result<Self> {
        let mut candidate = self.raw().clone();
        match operation {
            DatabaseOperation::Begin(transaction) => begin(&mut candidate, transaction)?,
            DatabaseOperation::Change {
                transaction,
                change: database_change,
            } => change(
                &mut candidate,
                transaction,
                ApplyBatch(vec![database_change]),
            )?,
            DatabaseOperation::Rollback(transaction) => rollback(&mut candidate, transaction)?,
            DatabaseOperation::Commit(transaction) => commit(&mut candidate, transaction)?,
        }
        Self::try_from_raw(candidate)
    }

    /// Apply a finite composition of database changes to one candidate.
    ///
    /// Failure of any element rejects the complete batch.
    #[must_use = "a successful database batch returns a new valid state"]
    pub fn apply_database_batch(
        &self,
        transaction: T,
        batch: ApplyBatch<DatabaseChange<N, K, V>>,
    ) -> io::Result<Self> {
        let mut candidate = self.raw().clone();
        change(&mut candidate, transaction, batch)?;
        Self::try_from_raw(candidate)
    }
}

/// A database system containing differently typed collection variants.
///
/// The inner constrained system is private so callers cannot use the outer
/// map's replacement operation to bypass a collection's individual contract.
/// Every admitted change checks the target schema and individual invariant;
/// every resulting candidate also passes the database-wide predicate `P`.
pub struct HeterogeneousDatabaseSystem<T, N, C, P = NoDatabaseConstraint>
where
    C: CollectionFamily,
{
    system: ConstrainedDatabaseSystem<T, HeterogeneousDatabase<N, C>>,
    constraint: PhantomData<fn() -> P>,
}

impl<T, N, C, P> Clone for HeterogeneousDatabaseSystem<T, N, C, P>
where
    T: Clone + Ord,
    N: Clone + Ord,
    C: CollectionFamily,
{
    fn clone(&self) -> Self {
        Self {
            system: self.system.clone(),
            constraint: PhantomData,
        }
    }
}

impl<T, N, C, P> HeterogeneousDatabaseSystem<T, N, C, P>
where
    T: Clone + Ord,
    N: Clone + Ord,
    C: CollectionFamily,
    P: DatabaseConstraint<N, C> + 'static,
{
    /// Create a system after checking every individual collection and the
    /// complete database relation.
    pub fn new(database: HeterogeneousDatabase<N, C>) -> io::Result<Self> {
        validate_heterogeneous_database::<N, C, P>(&database)?;
        Ok(Self::from_valid_system(ConstrainedDatabaseSystem::new(
            database,
        )?))
    }

    /// Select the currently adopted heterogeneous database.
    pub fn root(&self) -> &HeterogeneousDatabase<N, C> {
        self.system.root()
    }

    /// Apply one lifecycle or heterogeneous collection operation.
    #[must_use = "a successful database apply returns a new valid state"]
    pub fn apply(
        &self,
        operation: DatabaseOperation<T, HeterogeneousDatabaseChange<N, C>>,
    ) -> io::Result<Self> {
        let mut candidate = self.system.raw().clone();
        match operation {
            DatabaseOperation::Begin(transaction) => begin(&mut candidate, transaction)?,
            DatabaseOperation::Change {
                transaction,
                change: database_change,
            } => {
                let changed = BTreeSet::from([database_change.changed_name().clone()]);
                let address = transaction.clone();
                change(
                    &mut candidate,
                    transaction,
                    ApplyBatch(vec![database_change]),
                )?;
                validate_candidate_delta::<T, N, C, P>(&candidate, address, &changed)?;
            }
            DatabaseOperation::Rollback(transaction) => rollback(&mut candidate, transaction)?,
            DatabaseOperation::Commit(transaction) => commit(&mut candidate, transaction)?,
        }
        Ok(Self::from_valid_system(
            ConstrainedDatabaseSystem::try_from_raw(candidate)?,
        ))
    }

    /// Apply a finite heterogeneous change composition to one candidate.
    ///
    /// Per-collection predicates are checked after each element. The global
    /// predicate is checked on the final candidate, allowing an index and its
    /// primary collection to be updated atomically in either order.
    #[must_use = "a successful database batch returns a new valid state"]
    pub fn apply_batch(
        &self,
        transaction: T,
        batch: ApplyBatch<HeterogeneousDatabaseChange<N, C>>,
    ) -> io::Result<Self> {
        let changed = batch
            .0
            .iter()
            .map(|change| change.changed_name().clone())
            .collect::<BTreeSet<_>>();
        let mut candidate = self.system.raw().clone();
        let address = transaction.clone();
        change(&mut candidate, transaction, batch)?;
        validate_candidate_delta::<T, N, C, P>(&candidate, address, &changed)?;
        Ok(Self::from_valid_system(
            ConstrainedDatabaseSystem::try_from_raw(candidate)?,
        ))
    }

    fn from_valid_system(
        system: ConstrainedDatabaseSystem<T, HeterogeneousDatabase<N, C>>,
    ) -> Self {
        Self {
            system,
            constraint: PhantomData,
        }
    }
}

fn validate_candidate_delta<T, N, C, P>(
    system: &DatabaseSystem<T, HeterogeneousDatabase<N, C>>,
    transaction: T,
    changed: &BTreeSet<N>,
) -> io::Result<()>
where
    T: Clone + Ord,
    N: Clone + Ord,
    C: CollectionFamily,
    P: DatabaseConstraint<N, C> + 'static,
{
    let database = restrict(system, One(DatabaseAddress::Candidate(transaction)))
        .next()
        .map(|(_, version)| &version.database)
        .ok_or_else(candidate_missing)?;
    if let Some(plan) = P::complete_incremental_plan()
        && plan.belongs_to::<P>()
    {
        plan.validate_delta(database, changed)
    } else {
        P::validate(database)
    }
}

fn validate_heterogeneous_database<N, C, P>(
    database: &HeterogeneousDatabase<N, C>,
) -> io::Result<()>
where
    N: Clone + Ord,
    C: CollectionFamily,
    P: DatabaseConstraint<N, C>,
{
    for (_, collection) in restrict(database, crate::All) {
        collection.validate()?;
    }
    P::validate(database)
}

/// Create a database system containing only its initial ROOT element.
pub(crate) fn new_system<T: Clone + Ord, D>(database: D) -> io::Result<DatabaseSystem<T, D>> {
    let mut system = DatabaseSystem::new();
    apply(
        &mut system,
        Associate {
            key: DatabaseAddress::Root,
            value: DatabaseVersion {
                generation: 0,
                database,
            },
        },
    )?;
    Ok(system)
}

/// Select the database currently named by ROOT.
pub(crate) fn root<T: Clone + Ord, D>(system: &DatabaseSystem<T, D>) -> io::Result<&D> {
    restrict(system, One(DatabaseAddress::Root))
        .next()
        .map(|(_, version)| &version.database)
        .ok_or_else(|| invalid_system("ROOT is missing"))
}

/// Add a candidate database derived from ROOT.
pub(crate) fn begin<T: Clone + Ord, D: Clone>(
    system: &mut DatabaseSystem<T, D>,
    transaction: T,
) -> io::Result<()> {
    let address = DatabaseAddress::Candidate(transaction);
    if restrict(system, One(address.clone())).next().is_some() {
        return Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "candidate already exists",
        ));
    }
    let version = restrict(system, One(DatabaseAddress::Root))
        .next()
        .map(|(_, version)| version.clone())
        .ok_or_else(|| invalid_system("ROOT is missing"))?;
    apply(
        system,
        Associate {
            key: address,
            value: version,
        },
    )
}

/// Apply a transition to one candidate database.
pub(crate) fn change<T, D, R>(
    system: &mut DatabaseSystem<T, D>,
    transaction: T,
    rule: R,
) -> io::Result<()>
where
    T: Clone + Ord,
    D: Clone + crate::Collection,
    R: ApplyRule<D>,
{
    let address = DatabaseAddress::Candidate(transaction);
    let mut version = restrict(system, One(address.clone()))
        .next()
        .map(|(_, version)| version.clone())
        .ok_or_else(candidate_missing)?;
    apply(&mut version.database, rule)?;
    apply(
        system,
        Associate {
            key: address,
            value: version,
        },
    )
}

/// Remove a candidate database from the system set.
pub(crate) fn rollback<T: Clone + Ord, D>(
    system: &mut DatabaseSystem<T, D>,
    transaction: T,
) -> io::Result<()> {
    let address = DatabaseAddress::Candidate(transaction);
    if restrict(system, One(address.clone())).next().is_none() {
        return Err(candidate_missing());
    }
    apply(system, RemoveByKey(address))
}

/// Adopt a candidate as ROOT and remove its candidate address in one `apply`.
pub(crate) fn commit<T: Clone + Ord, D: Clone>(
    system: &mut DatabaseSystem<T, D>,
    transaction: T,
) -> io::Result<()> {
    let address = DatabaseAddress::Candidate(transaction);
    let candidate = restrict(system, One(address.clone()))
        .next()
        .map(|(_, version)| version.clone())
        .ok_or_else(candidate_missing)?;
    let root_generation = restrict(system, One(DatabaseAddress::Root))
        .next()
        .map(|(_, version)| version.generation)
        .ok_or_else(|| invalid_system("ROOT is missing"))?;
    let generation = committed_generation(root_generation, candidate.generation).map_err(
        |error| match error {
            GenerationError::StaleCandidate => io::Error::new(
                io::ErrorKind::WouldBlock,
                "candidate is based on an older ROOT generation",
            ),
            GenerationError::CandidateNewerThanRoot => {
                invalid_system("candidate generation is newer than ROOT")
            }
            GenerationError::RootOverflow => invalid_system("ROOT generation overflow"),
        },
    )?;
    apply(
        system,
        ApplyBatch(vec![
            MapChange::Associate {
                key: DatabaseAddress::Root,
                value: DatabaseVersion {
                    generation,
                    database: candidate.database,
                },
            },
            MapChange::Remove { key: address },
        ]),
    )
}

fn candidate_missing() -> io::Error {
    io::Error::new(io::ErrorKind::NotFound, "candidate does not exist")
}

fn collection_missing() -> io::Error {
    io::Error::new(io::ErrorKind::NotFound, "collection does not exist")
}

fn invalid_system(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Associate, One, RemoveByKey, restrict};
    use std::cell::Cell;

    type NamedCollection = PersistentBPlusTree<String, i32>;
    type ExampleDatabase = Database<String, NamedCollection>;

    fn named_collection(key: &str, value: i32) -> io::Result<NamedCollection> {
        let mut collection = NamedCollection::new();
        apply(
            &mut collection,
            Associate {
                key: key.to_owned(),
                value,
            },
        )?;
        Ok(collection)
    }

    #[derive(Clone)]
    enum ExampleCollectionFamily {
        People(PersistentBPlusTree<String, u8>),
        PeopleV2(PersistentBPlusTree<String, u16>),
        Events(PersistentBPlusTree<u64, String>),
    }

    enum ExampleCollectionChange {
        People(MapChange<String, u8>),
        Events(MapChange<u64, String>),
    }

    enum ExampleCollectionMigration {
        PeopleV1ToV2,
    }

    const PEOPLE_SCHEMA: CollectionSchema = CollectionSchema::new(1, 1);
    const PEOPLE_SCHEMA_V2: CollectionSchema = CollectionSchema::new(1, 2);
    const EVENTS_SCHEMA: CollectionSchema = CollectionSchema::new(2, 1);

    impl CollectionFamily for ExampleCollectionFamily {
        type Change = ExampleCollectionChange;
        type Migration = ExampleCollectionMigration;

        fn schema(&self) -> CollectionSchema {
            match self {
                Self::People(_) => PEOPLE_SCHEMA,
                Self::PeopleV2(_) => PEOPLE_SCHEMA_V2,
                Self::Events(_) => EVENTS_SCHEMA,
            }
        }

        fn change_schema(change: &Self::Change) -> CollectionSchema {
            match change {
                ExampleCollectionChange::People(_) => PEOPLE_SCHEMA,
                ExampleCollectionChange::Events(_) => EVENTS_SCHEMA,
            }
        }

        fn validate(&self) -> io::Result<()> {
            match self {
                Self::People(people) if people.iter().any(|(_, age)| *age > 120) => {
                    Err(invalid_system("person age exceeds the collection limit"))
                }
                Self::Events(events) if events.iter().any(|(_, text)| text.is_empty()) => {
                    Err(invalid_system("event text is empty"))
                }
                Self::PeopleV2(people) if people.iter().any(|(_, age)| *age > 150) => {
                    Err(invalid_system("person age exceeds the v2 collection limit"))
                }
                Self::People(_) | Self::PeopleV2(_) | Self::Events(_) => Ok(()),
            }
        }

        fn apply_change(&mut self, change: Self::Change) -> io::Result<()> {
            match (self, change) {
                (Self::People(people), ExampleCollectionChange::People(change)) => {
                    apply(people, change)
                }
                (Self::Events(events), ExampleCollectionChange::Events(change)) => {
                    apply(events, change)
                }
                _ => Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "collection change variant mismatch",
                )),
            }
        }

        fn migration_schemas(migration: &Self::Migration) -> (CollectionSchema, CollectionSchema) {
            match migration {
                ExampleCollectionMigration::PeopleV1ToV2 => (PEOPLE_SCHEMA, PEOPLE_SCHEMA_V2),
            }
        }

        fn migrate(self, migration: Self::Migration) -> io::Result<Self> {
            match (self, migration) {
                (Self::People(people), ExampleCollectionMigration::PeopleV1ToV2) => {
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

    struct NamesMatchSchemas;

    impl DatabaseConstraint<String, ExampleCollectionFamily> for NamesMatchSchemas {
        fn validate(
            database: &HeterogeneousDatabase<String, ExampleCollectionFamily>,
        ) -> io::Result<()> {
            if database.iter().any(|(name, collection)| {
                !matches!(
                    (name.as_str(), collection.value()),
                    ("people", ExampleCollectionFamily::People(_))
                        | ("people", ExampleCollectionFamily::PeopleV2(_))
                        | ("events", ExampleCollectionFamily::Events(_))
                )
            }) {
                return Err(invalid_system(
                    "collection name does not match its collection schema",
                ));
            }
            Ok(())
        }
    }

    thread_local! {
        static PEOPLE_RULE_CALLS: Cell<usize> = const { Cell::new(0) };
        static EVENTS_RULE_CALLS: Cell<usize> = const { Cell::new(0) };
    }

    enum NameSchemaRule {
        People,
        Events,
    }

    impl CompleteConstraintRule<String, ExampleCollectionFamily> for NameSchemaRule {
        fn dependencies(&self) -> ConstraintDependencies<String> {
            ConstraintDependencies::Collections(vec![match self {
                Self::People => "people".to_owned(),
                Self::Events => "events".to_owned(),
            }])
        }

        fn validate(
            &self,
            observed: &HeterogeneousDatabase<String, ExampleCollectionFamily>,
        ) -> io::Result<()> {
            match self {
                Self::People => {
                    PEOPLE_RULE_CALLS.set(PEOPLE_RULE_CALLS.get() + 1);
                    if observed.iter().any(|(name, collection)| {
                        name != "people"
                            || !matches!(
                                collection.value(),
                                ExampleCollectionFamily::People(_)
                                    | ExampleCollectionFamily::PeopleV2(_)
                            )
                    }) {
                        return Err(invalid_system("people rule failed"));
                    }
                }
                Self::Events => {
                    EVENTS_RULE_CALLS.set(EVENTS_RULE_CALLS.get() + 1);
                    if observed.iter().any(|(name, collection)| {
                        name != "events"
                            || !matches!(collection.value(), ExampleCollectionFamily::Events(_))
                    }) {
                        return Err(invalid_system("events rule failed"));
                    }
                }
            }
            Ok(())
        }
    }

    struct NameSchemaRules;

    impl CompleteConstraintRuleSet<String, ExampleCollectionFamily> for NameSchemaRules {
        type Rule = NameSchemaRule;

        fn rules() -> Vec<Self::Rule> {
            vec![NameSchemaRule::People, NameSchemaRule::Events]
        }
    }

    type IncrementalNames = CompleteIncrementalConstraint<NameSchemaRules>;

    #[test]
    fn system_is_one_set_with_restrict_apply_and_root() -> io::Result<()> {
        let mut system = new_system::<u64, _>(ExampleDatabase::new())?;

        begin(&mut system, 1)?;
        change(
            &mut system,
            1,
            Associate {
                key: "people".to_owned(),
                value: named_collection("alpha", 1)?,
            },
        )?;
        assert!(
            restrict(root(&system)?, One("people".to_owned()))
                .next()
                .is_none()
        );
        commit(&mut system, 1)?;
        let people = restrict(root(&system)?, One("people".to_owned()))
            .next()
            .map(|(_, collection)| collection)
            .expect("committed collection");
        assert_eq!(
            restrict(people, One("alpha".to_owned())).next(),
            Some(("alpha".to_owned(), &1))
        );
        assert!(
            restrict(&system, One(DatabaseAddress::Candidate(1)))
                .next()
                .is_none()
        );

        begin(&mut system, 2)?;
        change(
            &mut system,
            2,
            Associate {
                key: "places".to_owned(),
                value: named_collection("beta", 2)?,
            },
        )?;
        rollback(&mut system, 2)?;
        assert!(
            restrict(root(&system)?, One("places".to_owned()))
                .next()
                .is_none()
        );

        begin(&mut system, 3)?;
        change(&mut system, 3, RemoveByKey("people".to_owned()))?;
        change(
            &mut system,
            3,
            Associate {
                key: "outfits".to_owned(),
                value: named_collection("uniform", 3)?,
            },
        )?;
        commit(&mut system, 3)?;
        assert!(
            restrict(root(&system)?, One("people".to_owned()))
                .next()
                .is_none()
        );
        assert!(
            restrict(root(&system)?, One("outfits".to_owned()))
                .next()
                .is_some()
        );
        Ok(())
    }

    #[test]
    fn stale_candidates_cannot_replace_root() -> io::Result<()> {
        let mut system = new_system::<u64, _>(ExampleDatabase::new())?;
        begin(&mut system, 1)?;
        begin(&mut system, 2)?;
        change(
            &mut system,
            1,
            Associate {
                key: "first".to_owned(),
                value: named_collection("value", 1)?,
            },
        )?;
        change(
            &mut system,
            2,
            Associate {
                key: "second".to_owned(),
                value: named_collection("value", 2)?,
            },
        )?;
        commit(&mut system, 1)?;

        let error = commit(&mut system, 2).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::WouldBlock);
        assert!(
            restrict(root(&system)?, One("second".to_owned()))
                .next()
                .is_none()
        );
        Ok(())
    }

    #[test]
    fn constrained_database_accepts_only_its_closed_operation_language() -> io::Result<()> {
        let initial =
            ConstrainedDatabaseSystem::<u64, ExampleDatabase>::new(ExampleDatabase::new())?;
        let begun = initial.apply(DatabaseOperation::Begin(1))?;
        let changed = begun.apply(DatabaseOperation::Change {
            transaction: 1,
            change: MapChange::Associate {
                key: "people".to_owned(),
                value: named_collection("alpha", 1)?,
            },
        })?;
        assert!(
            restrict(initial.root(), One("people".to_owned()))
                .next()
                .is_none()
        );
        assert!(
            restrict(changed.root(), One("people".to_owned()))
                .next()
                .is_none()
        );

        let committed = changed.apply(DatabaseOperation::Commit(1))?;
        assert!(
            restrict(committed.root(), One("people".to_owned()))
                .next()
                .is_some()
        );
        assert!(
            restrict(changed.root(), One("people".to_owned()))
                .next()
                .is_none()
        );
        Ok(())
    }

    #[test]
    fn named_map_changes_are_closed_and_require_explicit_collections() -> io::Result<()> {
        let initial =
            ConstrainedDatabaseSystem::<u64, ExampleDatabase>::new(ExampleDatabase::new())?;
        let begun = initial.apply_database_operation(DatabaseOperation::Begin(1))?;
        let missing = begun.apply_database_operation(DatabaseOperation::Change {
            transaction: 1,
            change: DatabaseChange::ApplyToCollection {
                name: "people".to_owned(),
                change: MapChange::Associate {
                    key: "alpha".to_owned(),
                    value: 1,
                },
            },
        });
        assert_eq!(
            missing.err().map(|error| error.kind()),
            Some(io::ErrorKind::NotFound)
        );

        let failed_batch = begun.apply_database_batch(
            1,
            ApplyBatch(vec![
                DatabaseChange::CreateCollection {
                    name: "people".to_owned(),
                },
                DatabaseChange::CreateCollection {
                    name: "people".to_owned(),
                },
            ]),
        );
        assert_eq!(
            failed_batch.err().map(|error| error.kind()),
            Some(io::ErrorKind::AlreadyExists)
        );

        let created = begun.apply_database_operation(DatabaseOperation::Change {
            transaction: 1,
            change: DatabaseChange::CreateCollection {
                name: "people".to_owned(),
            },
        })?;
        let changed = created.apply_database_operation(DatabaseOperation::Change {
            transaction: 1,
            change: DatabaseChange::ApplyToCollection {
                name: "people".to_owned(),
                change: MapChange::Associate {
                    key: "alpha".to_owned(),
                    value: 1,
                },
            },
        })?;
        let committed = changed.apply_database_operation(DatabaseOperation::Commit(1))?;
        let people = restrict(committed.root(), One("people".to_owned()))
            .next()
            .map(|(_, collection)| collection)
            .expect("created collection");
        assert_eq!(
            restrict(people, One("alpha".to_owned())).next(),
            Some(("alpha".to_owned(), &1))
        );

        let begun = committed.apply_database_operation(DatabaseOperation::Begin(2))?;
        let removed = begun.apply_database_operation(DatabaseOperation::Change {
            transaction: 2,
            change: DatabaseChange::RemoveCollection {
                name: "people".to_owned(),
            },
        })?;
        let committed = removed.apply_database_operation(DatabaseOperation::Commit(2))?;
        assert!(
            restrict(committed.root(), One("people".to_owned()))
                .next()
                .is_none()
        );
        Ok(())
    }

    #[test]
    fn heterogeneous_database_holds_different_key_and_value_types() -> io::Result<()> {
        type System =
            HeterogeneousDatabaseSystem<u64, String, ExampleCollectionFamily, NamesMatchSchemas>;

        let initial = System::new(Database::new())?;
        let begun = initial.apply(DatabaseOperation::Begin(1))?;
        let changed = begun.apply_batch(
            1,
            ApplyBatch(vec![
                HeterogeneousDatabaseChange::CreateCollection {
                    name: "people".to_owned(),
                    collection: ExampleCollectionFamily::People(PersistentBPlusTree::new()),
                },
                HeterogeneousDatabaseChange::CreateCollection {
                    name: "events".to_owned(),
                    collection: ExampleCollectionFamily::Events(PersistentBPlusTree::new()),
                },
                HeterogeneousDatabaseChange::ApplyToCollection {
                    name: "people".to_owned(),
                    change: ExampleCollectionChange::People(MapChange::Associate {
                        key: "alice".to_owned(),
                        value: 20,
                    }),
                },
                HeterogeneousDatabaseChange::ApplyToCollection {
                    name: "events".to_owned(),
                    change: ExampleCollectionChange::Events(MapChange::Associate {
                        key: 7,
                        value: "created".to_owned(),
                    }),
                },
            ]),
        )?;
        let committed = changed.apply(DatabaseOperation::Commit(1))?;

        let people = restrict(committed.root(), One("people".to_owned()))
            .next()
            .map(|(_, collection)| collection)
            .expect("people collection");
        let ExampleCollectionFamily::People(people) = people.value() else {
            panic!("schema constraint guarantees people type");
        };
        assert_eq!(people.get(&"alice".to_owned()), Some(&20));

        let events = restrict(committed.root(), One("events".to_owned()))
            .next()
            .map(|(_, collection)| collection)
            .expect("events collection");
        let ExampleCollectionFamily::Events(events) = events.value() else {
            panic!("schema constraint guarantees events type");
        };
        assert_eq!(events.get(&7), Some(&"created".to_owned()));
        Ok(())
    }

    #[test]
    fn schema_migration_builds_a_new_version_before_root_commit() -> io::Result<()> {
        type System =
            HeterogeneousDatabaseSystem<u64, String, ExampleCollectionFamily, NamesMatchSchemas>;

        let initial = System::new(Database::new())?;
        let begun = initial.apply(DatabaseOperation::Begin(1))?;
        let populated = begun.apply_batch(
            1,
            ApplyBatch(vec![
                HeterogeneousDatabaseChange::CreateCollection {
                    name: "people".to_owned(),
                    collection: ExampleCollectionFamily::People(PersistentBPlusTree::new()),
                },
                HeterogeneousDatabaseChange::ApplyToCollection {
                    name: "people".to_owned(),
                    change: ExampleCollectionChange::People(MapChange::Associate {
                        key: "alice".to_owned(),
                        value: 20,
                    }),
                },
            ]),
        )?;
        let committed_v1 = populated.apply(DatabaseOperation::Commit(1))?;
        let begun = committed_v1.apply(DatabaseOperation::Begin(2))?;
        let migrated = begun.apply(DatabaseOperation::Change {
            transaction: 2,
            change: HeterogeneousDatabaseChange::MigrateCollection {
                name: "people".to_owned(),
                migration: ExampleCollectionMigration::PeopleV1ToV2,
            },
        })?;

        let before_commit = restrict(migrated.root(), One("people".to_owned()))
            .next()
            .map(|(_, collection)| collection)
            .expect("adopted v1 collection remains visible");
        assert_eq!(before_commit.schema(), PEOPLE_SCHEMA);

        let committed_v2 = migrated.apply(DatabaseOperation::Commit(2))?;
        let after_commit = restrict(committed_v2.root(), One("people".to_owned()))
            .next()
            .map(|(_, collection)| collection)
            .expect("migrated collection");
        assert_eq!(after_commit.schema(), PEOPLE_SCHEMA_V2);
        let ExampleCollectionFamily::PeopleV2(people) = after_commit.value() else {
            panic!("migration must publish the v2 collection variant");
        };
        assert_eq!(people.get(&"alice".to_owned()), Some(&20_u16));
        Ok(())
    }

    #[test]
    fn schema_migration_preserves_identity_and_moves_only_forward() {
        assert_eq!(
            validate_schema_migration(CollectionSchema::new(1, 1), CollectionSchema::new(2, 2),)
                .expect_err("identity change must fail")
                .kind(),
            io::ErrorKind::InvalidInput,
        );
        assert_eq!(
            validate_schema_migration(CollectionSchema::new(1, 2), CollectionSchema::new(1, 1),)
                .expect_err("version rollback must fail")
                .kind(),
            io::ErrorKind::InvalidInput,
        );
    }

    #[test]
    fn complete_incremental_constraint_checks_exactly_affected_rules() -> io::Result<()> {
        type System =
            HeterogeneousDatabaseSystem<u64, String, ExampleCollectionFamily, IncrementalNames>;

        let initial = System::new(HeterogeneousDatabase::new())?;
        PEOPLE_RULE_CALLS.set(0);
        EVENTS_RULE_CALLS.set(0);
        let begun = initial.apply(DatabaseOperation::Begin(1))?;
        let changed = begun.apply(DatabaseOperation::Change {
            transaction: 1,
            change: HeterogeneousDatabaseChange::CreateCollection {
                name: "people".to_owned(),
                collection: ExampleCollectionFamily::People(PersistentBPlusTree::new()),
            },
        })?;
        assert_eq!(PEOPLE_RULE_CALLS.get(), 1);
        assert_eq!(EVENTS_RULE_CALLS.get(), 0);
        let committed = changed.apply(DatabaseOperation::Commit(1))?;
        assert!(
            restrict(committed.root(), One("people".to_owned()))
                .next()
                .is_some()
        );
        Ok(())
    }

    #[test]
    fn delta_validation_is_sound_and_complete_against_full_rules() -> io::Result<()> {
        let valid = HeterogeneousDatabase::new().with_inserted(
            "people".to_owned(),
            CollectionInstance::new(ExampleCollectionFamily::People(PersistentBPlusTree::new()))?,
        );
        let invalid = HeterogeneousDatabase::new().with_inserted(
            "people".to_owned(),
            CollectionInstance::new(ExampleCollectionFamily::Events(PersistentBPlusTree::new()))?,
        );
        let changed = BTreeSet::from(["people".to_owned()]);
        let plan = IncrementalNames::complete_incremental_plan().expect("verified plan");

        for candidate in [&valid, &invalid] {
            assert_eq!(
                plan.validate_delta(candidate, &changed).is_ok(),
                IncrementalNames::validate(candidate).is_ok(),
            );
        }
        Ok(())
    }

    #[test]
    fn heterogeneous_change_rejects_wrong_collection_schema() -> io::Result<()> {
        type System =
            HeterogeneousDatabaseSystem<u64, String, ExampleCollectionFamily, NamesMatchSchemas>;
        let initial = System::new(Database::new())?;
        let begun = initial.apply(DatabaseOperation::Begin(1))?;
        let created = begun.apply(DatabaseOperation::Change {
            transaction: 1,
            change: HeterogeneousDatabaseChange::CreateCollection {
                name: "people".to_owned(),
                collection: ExampleCollectionFamily::People(PersistentBPlusTree::new()),
            },
        })?;
        let result = created.apply(DatabaseOperation::Change {
            transaction: 1,
            change: HeterogeneousDatabaseChange::ApplyToCollection {
                name: "people".to_owned(),
                change: ExampleCollectionChange::Events(MapChange::Associate {
                    key: 1,
                    value: "wrong target".to_owned(),
                }),
            },
        });
        assert_eq!(
            result.err().map(|error| error.kind()),
            Some(io::ErrorKind::InvalidInput)
        );
        Ok(())
    }

    #[test]
    fn heterogeneous_database_rejects_a_mismatched_stored_schema() {
        type System =
            HeterogeneousDatabaseSystem<u64, String, ExampleCollectionFamily, NamesMatchSchemas>;
        let database = Database::new().with_inserted(
            "people".to_owned(),
            CollectionInstance {
                schema: EVENTS_SCHEMA,
                collection: ExampleCollectionFamily::People(PersistentBPlusTree::new()),
            },
        );
        let error = System::new(database)
            .err()
            .expect("stored schema mismatch must be rejected");
        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    }

    #[test]
    fn heterogeneous_batch_checks_individual_and_database_constraints() -> io::Result<()> {
        type System =
            HeterogeneousDatabaseSystem<u64, String, ExampleCollectionFamily, NamesMatchSchemas>;
        let initial = System::new(Database::new())?;
        let begun = initial.apply(DatabaseOperation::Begin(1))?;

        let wrong_name = begun.apply(DatabaseOperation::Change {
            transaction: 1,
            change: HeterogeneousDatabaseChange::CreateCollection {
                name: "events".to_owned(),
                collection: ExampleCollectionFamily::People(PersistentBPlusTree::new()),
            },
        });
        assert_eq!(
            wrong_name.err().map(|error| error.kind()),
            Some(io::ErrorKind::InvalidData)
        );

        let invalid_value = begun.apply_batch(
            1,
            ApplyBatch(vec![
                HeterogeneousDatabaseChange::CreateCollection {
                    name: "people".to_owned(),
                    collection: ExampleCollectionFamily::People(PersistentBPlusTree::new()),
                },
                HeterogeneousDatabaseChange::ApplyToCollection {
                    name: "people".to_owned(),
                    change: ExampleCollectionChange::People(MapChange::Associate {
                        key: "alice".to_owned(),
                        value: 121,
                    }),
                },
            ]),
        );
        assert_eq!(
            invalid_value.err().map(|error| error.kind()),
            Some(io::ErrorKind::InvalidData)
        );
        assert!(
            restrict(begun.root(), One("people".to_owned()))
                .next()
                .is_none()
        );
        Ok(())
    }

    #[test]
    fn invalid_raw_database_cannot_enter_the_constrained_system() {
        let raw = DatabaseSystem::<u64, ExampleDatabase>::new();
        let error = ConstrainedDatabaseSystem::try_from_raw(raw)
            .err()
            .expect("missing ROOT must be rejected");
        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    }

    #[test]
    fn candidate_cannot_claim_a_generation_newer_than_root() -> io::Result<()> {
        let mut raw = new_system::<u64, _>(ExampleDatabase::new())?;
        apply(
            &mut raw,
            Associate {
                key: DatabaseAddress::Candidate(1),
                value: DatabaseVersion {
                    generation: 1,
                    database: ExampleDatabase::new(),
                },
            },
        )?;
        let error = ConstrainedDatabaseSystem::try_from_raw(raw)
            .err()
            .expect("future candidate must be rejected");
        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
        Ok(())
    }
}
