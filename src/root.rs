use crate::{
    ApplyChanges, ApplyRule, Associate, MapChange, One, PersistentBPlusTree, RemoveByKey, apply,
    restrict,
};
use serde::{Deserialize, Serialize};
use std::io;

/// Addresses in the collection reached directly from the physical root anchor.
#[derive(Clone, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
pub enum RootAddress<T> {
    Current,
    Transaction(T),
}

/// Values stored in the collection reached from the physical root anchor.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub enum RootEntry<C> {
    Current { generation: u64, collection: C },
    Transaction { base_generation: u64, candidate: C },
}

/// The logical root is itself a persistent collection.
pub type RootCollection<T, C> = PersistentBPlusTree<RootAddress<T>, RootEntry<C>>;

/// Create the first logical root. The physical root anchor points to this value.
pub fn new_root<T: Clone + Ord, C>(collection: C) -> io::Result<RootCollection<T, C>> {
    let mut root = RootCollection::new();
    apply(
        &mut root,
        Associate {
            key: RootAddress::Current,
            value: RootEntry::Current {
                generation: 0,
                collection,
            },
        },
    )?;
    Ok(root)
}

/// Read the currently published logical collection through `restrict`.
pub fn current<T: Clone + Ord, C>(root: &RootCollection<T, C>) -> io::Result<&C> {
    match restrict(root, One(RootAddress::Current)).next() {
        Some((_, RootEntry::Current { collection, .. })) => Ok(collection),
        Some(_) => Err(invalid_root("current address has a transaction value")),
        None => Err(invalid_root("current address is missing")),
    }
}

/// Begin by associating a transaction address with a candidate cloned from current.
pub fn begin<T: Clone + Ord, C: Clone>(
    root: &mut RootCollection<T, C>,
    transaction: T,
) -> io::Result<()> {
    let address = RootAddress::Transaction(transaction);
    if restrict(root, One(address.clone())).next().is_some() {
        return Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "transaction already exists",
        ));
    }
    let (base_generation, candidate) = match restrict(root, One(RootAddress::Current)).next() {
        Some((
            _,
            RootEntry::Current {
                generation,
                collection,
            },
        )) => (*generation, collection.clone()),
        Some(_) => return Err(invalid_root("current address has a transaction value")),
        None => return Err(invalid_root("current address is missing")),
    };
    apply(
        root,
        Associate {
            key: address,
            value: RootEntry::Transaction {
                base_generation,
                candidate,
            },
        },
    )
}

/// Change only one transaction candidate and put it back through `apply`.
pub fn change<T, C, R>(root: &mut RootCollection<T, C>, transaction: T, rule: R) -> io::Result<()>
where
    T: Clone + Ord,
    C: Clone + crate::Collection,
    R: ApplyRule<C>,
{
    let address = RootAddress::Transaction(transaction);
    let (base_generation, mut candidate) = match restrict(root, One(address.clone())).next() {
        Some((
            _,
            RootEntry::Transaction {
                base_generation,
                candidate,
            },
        )) => (*base_generation, candidate.clone()),
        Some(_) => return Err(invalid_root("transaction address has a current value")),
        None => return Err(transaction_missing()),
    };
    apply(&mut candidate, rule)?;
    apply(
        root,
        Associate {
            key: address,
            value: RootEntry::Transaction {
                base_generation,
                candidate,
            },
        },
    )
}

/// Roll back by removing the candidate through `apply`.
pub fn rollback<T: Clone + Ord, C>(
    root: &mut RootCollection<T, C>,
    transaction: T,
) -> io::Result<()> {
    let address = RootAddress::Transaction(transaction);
    if restrict(root, One(address.clone())).next().is_none() {
        return Err(transaction_missing());
    }
    apply(root, RemoveByKey(address))
}

/// Commit by replacing current and removing the candidate in one `apply`.
pub fn commit<T: Clone + Ord, C: Clone>(
    root: &mut RootCollection<T, C>,
    transaction: T,
) -> io::Result<()> {
    let address = RootAddress::Transaction(transaction);
    let (base_generation, candidate) = match restrict(root, One(address.clone())).next() {
        Some((
            _,
            RootEntry::Transaction {
                base_generation,
                candidate,
            },
        )) => (*base_generation, candidate.clone()),
        Some(_) => return Err(invalid_root("transaction address has a current value")),
        None => return Err(transaction_missing()),
    };
    let current_generation = match restrict(root, One(RootAddress::Current)).next() {
        Some((_, RootEntry::Current { generation, .. })) => *generation,
        Some(_) => return Err(invalid_root("current address has a transaction value")),
        None => return Err(invalid_root("current address is missing")),
    };
    if base_generation != current_generation {
        return Err(io::Error::new(
            io::ErrorKind::WouldBlock,
            "transaction is based on an older root generation",
        ));
    }
    let generation = current_generation
        .checked_add(1)
        .ok_or_else(|| invalid_root("root generation overflow"))?;
    apply(
        root,
        ApplyChanges(vec![
            MapChange::Associate {
                key: RootAddress::Current,
                value: RootEntry::Current {
                    generation,
                    collection: candidate,
                },
            },
            MapChange::Remove { key: address },
        ]),
    )
}

fn transaction_missing() -> io::Error {
    io::Error::new(io::ErrorKind::NotFound, "transaction does not exist")
}

fn invalid_root(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Associate, One, restrict};

    type State = PersistentBPlusTree<String, i32>;

    #[test]
    fn lifecycle_is_composed_only_from_restrict_and_apply() -> io::Result<()> {
        let mut root = new_root::<u64, _>(State::new())?;

        begin(&mut root, 1)?;
        change(
            &mut root,
            1,
            Associate {
                key: "alpha".to_owned(),
                value: 1,
            },
        )?;
        assert!(
            restrict(current(&root)?, One("alpha".to_owned()))
                .next()
                .is_none()
        );
        commit(&mut root, 1)?;
        assert_eq!(
            restrict(current(&root)?, One("alpha".to_owned())).next(),
            Some(("alpha".to_owned(), &1))
        );
        assert!(
            restrict(&root, One(RootAddress::Transaction(1)))
                .next()
                .is_none()
        );

        begin(&mut root, 2)?;
        change(
            &mut root,
            2,
            Associate {
                key: "beta".to_owned(),
                value: 2,
            },
        )?;
        rollback(&mut root, 2)?;
        assert!(
            restrict(current(&root)?, One("beta".to_owned()))
                .next()
                .is_none()
        );
        Ok(())
    }

    #[test]
    fn stale_candidates_cannot_replace_a_newer_root() -> io::Result<()> {
        let mut root = new_root::<u64, _>(State::new())?;
        begin(&mut root, 1)?;
        begin(&mut root, 2)?;
        change(
            &mut root,
            1,
            Associate {
                key: "first".to_owned(),
                value: 1,
            },
        )?;
        change(
            &mut root,
            2,
            Associate {
                key: "second".to_owned(),
                value: 2,
            },
        )?;
        commit(&mut root, 1)?;

        let error = commit(&mut root, 2).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::WouldBlock);
        assert!(
            restrict(current(&root)?, One("second".to_owned()))
                .next()
                .is_none()
        );
        Ok(())
    }
}
