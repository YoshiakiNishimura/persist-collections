use crate::restricted_apply::{RestrictedApply, ValidState};
use crate::{
    ApplyChanges, ApplyRule, Associate, Collection, MapChange, One, PersistentBPlusTree,
    RemoveByKey, apply, restrict,
};
use persist_collections_proof_kernel::{
    GenerationError, candidate_generation_valid, committed_generation,
};
use serde::{Deserialize, Serialize};
use std::{io, marker::PhantomData};

/// A database is a finite partial function from collection names to collections.
pub type Database<N, C> = PersistentBPlusTree<N, C>;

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
        ApplyChanges(vec![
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

fn invalid_system(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Associate, One, RemoveByKey, restrict};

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
