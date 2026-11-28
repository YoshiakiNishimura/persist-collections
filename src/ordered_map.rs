use crate::{
    AssociateKey, AssociateMany, Collection, MapChange, OrderedAddresses, PersistentBPlusTree,
    PersistentBufferedTree, PersistentPaCTree, PersistentPackedMemoryMap, PersistentRedBlackTree,
    PersistentZipZipTree, RemoveKey, RemoveMany,
};
use std::{hash::Hash, io, ops::RangeBounds};

/// A finite partial function from a totally ordered key set to a value set.
///
/// Implementations differ only in representation and performance. They use
/// the same [`crate::restrict`] and [`crate::apply`] contract as every other
/// collection. Clone a map before applying a change to retain the old version.
pub trait FiniteOrderedMap<K: Clone + Ord, V>:
    Clone + Default + Collection<Address = K, Item = V> + OrderedAddresses + AssociateKey + RemoveKey
{
}

macro_rules! collection_impl {
    ($map:ident $(, $bound:path)?) => {
        impl<K: Clone + Ord $(+ $bound)?, V> Collection for $map<K, V> {
            type Address = K;
            type Item = V;
            type Change = MapChange<K, V>;

            fn entries(&self) -> impl Iterator<Item = (K, &V)> {
                self.iter().map(|(key, value)| (key.clone(), value))
            }

            fn at(&self, key: K) -> Option<&V> {
                self.get(&key)
            }

            fn apply(&mut self, change: Self::Change) -> io::Result<()> {
                match change {
                    MapChange::Associate { key, value } => self.associate_key(key, value),
                    MapChange::Remove { key } => self.remove_key(key),
                }
            }
        }

        impl<K: Clone + Ord $(+ $bound)?, V> OrderedAddresses for $map<K, V> {
            fn entries_in(&self, bounds: impl RangeBounds<K>) -> impl Iterator<Item = (K, &V)> {
                let mut selected = Vec::new();
                self.visit_range(bounds, |key, value| selected.push((key.clone(), value)));
                selected.into_iter()
            }
        }

        impl<K: Clone + Ord $(+ $bound)?, V> AssociateKey for $map<K, V> {
            fn associate_key(&mut self, key: K, value: V) -> io::Result<()> {
                *self = self.with_inserted(key, value);
                Ok(())
            }
        }

        impl<K: Clone + Ord $(+ $bound)?, V> RemoveKey for $map<K, V> {
            fn remove_key(&mut self, key: K) -> io::Result<()> {
                *self = self.without(&key);
                Ok(())
            }
        }

        impl<K: Clone + Ord $(+ $bound)?, V> FiniteOrderedMap<K, V> for $map<K, V> {}
    };
}

collection_impl!(PersistentBPlusTree);
collection_impl!(PersistentBufferedTree);
collection_impl!(PersistentPaCTree);
collection_impl!(PersistentPackedMemoryMap);
collection_impl!(PersistentRedBlackTree);
collection_impl!(PersistentZipZipTree, Hash);

impl<K: Clone + Ord, V> AssociateMany for PersistentPackedMemoryMap<K, V> {
    fn associate_many(&mut self, entries: Vec<(K, V)>) -> io::Result<()> {
        *self = self.with_inserted_batch(entries);
        Ok(())
    }
}

impl<K: Clone + Ord, V> RemoveMany for PersistentPackedMemoryMap<K, V> {
    fn remove_many(&mut self, keys: Vec<K>) -> io::Result<()> {
        *self = self.without_batch(keys);
        Ok(())
    }
}
