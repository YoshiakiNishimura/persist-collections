use crate::{
    BPlusTreeIter, BufferedTreeIter, PaCTreeIter, PackedMemoryMapIter, PersistentBPlusTree,
    PersistentBufferedTree, PersistentPaCTree, PersistentPackedMemoryMap, PersistentRedBlackTree,
    PersistentZipZipTree, RedBlackTreeIter, ZipZipTreeIter,
};
use std::hash::Hash;

/// A finite partial function from a totally ordered key set to a value set.
///
/// Implementations differ only in representation and performance. Every
/// update returns a new value and leaves the input map unchanged.
pub trait FiniteOrderedMap<K: Clone + Ord, V>: Clone {
    type Iter<'a>: Iterator<Item = (&'a K, &'a V)>
    where
        Self: 'a,
        K: 'a,
        V: 'a;

    fn empty() -> Self;
    fn len(&self) -> usize;
    fn get(&self, key: &K) -> Option<&V>;
    fn iter(&self) -> Self::Iter<'_>;
    fn with_inserted(&self, key: K, value: V) -> Self;
    fn without(&self, key: &K) -> Self;

    fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

macro_rules! ordered_map_impl {
    ($map:ident, $iter:ident) => {
        impl<K: Clone + Ord, V> FiniteOrderedMap<K, V> for $map<K, V> {
            type Iter<'a>
                = $iter<'a, K, V>
            where
                Self: 'a,
                K: 'a,
                V: 'a;

            fn empty() -> Self {
                Self::new()
            }

            fn len(&self) -> usize {
                self.len()
            }

            fn get(&self, key: &K) -> Option<&V> {
                self.get(key)
            }

            fn iter(&self) -> Self::Iter<'_> {
                self.iter()
            }

            fn with_inserted(&self, key: K, value: V) -> Self {
                self.with_inserted(key, value)
            }

            fn without(&self, key: &K) -> Self {
                self.without(key)
            }
        }
    };
}

ordered_map_impl!(PersistentBPlusTree, BPlusTreeIter);
ordered_map_impl!(PersistentBufferedTree, BufferedTreeIter);
ordered_map_impl!(PersistentPaCTree, PaCTreeIter);
ordered_map_impl!(PersistentPackedMemoryMap, PackedMemoryMapIter);
ordered_map_impl!(PersistentRedBlackTree, RedBlackTreeIter);

impl<K: Clone + Hash + Ord, V> FiniteOrderedMap<K, V> for PersistentZipZipTree<K, V> {
    type Iter<'a>
        = ZipZipTreeIter<'a, K, V>
    where
        Self: 'a,
        K: 'a,
        V: 'a;

    fn empty() -> Self {
        Self::new()
    }

    fn len(&self) -> usize {
        self.len()
    }

    fn get(&self, key: &K) -> Option<&V> {
        self.get(key)
    }

    fn iter(&self) -> Self::Iter<'_> {
        self.iter()
    }

    fn with_inserted(&self, key: K, value: V) -> Self {
        self.with_inserted(key, value)
    }

    fn without(&self, key: &K) -> Self {
        self.without(key)
    }
}
