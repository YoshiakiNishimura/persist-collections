//! Static single-key read/modify/write contracts for a durable COW tree.
//! These remove *application* synchronization only. Independently opened
//! handles can still race, so publication always checks the durable anchor.
//!
//! ```compile_fail
//! use persist_collections::concurrency::ExternalExclusive;
//! let mut value = 0;
//! let first = ExternalExclusive::new(&mut value);
//! let second = ExternalExclusive::new(&mut value);
//! drop((first, second));
//! ```
use crate::{CachePolicy, ConcurrencyControl, DurableBPlusTree as Tree, MapChange, SnapshotFormat};
use serde::{Serialize, de::DeserializeOwned};
use std::{io, sync::Mutex};

/// Single-key operations on a durable handle. None from an update removes the key. Update success returns
/// the published generation. Never retry ambiguous I/O failures automatically.
/// Do not capture another database read or re-enter a held lock from the rule.
pub trait ConcurrencyContract<K, V> {
    /// One committed observation. MVCC captures a fresh snapshot per call.
    fn read(&mut self, key: &K) -> io::Result<Option<V>>;
    fn update(&mut self, key: K, rule: impl FnOnce(Option<V>) -> Option<V>) -> io::Result<u64>;
}

/// Exclusive ownership of one handle, not of its directory.
#[repr(transparent)]
pub struct SingleOwner<T>(pub T);

/// Access already serialized by the caller, e.g. via a MutexGuard.
#[repr(transparent)]
pub struct ExternalExclusive<'a, T>(&'a mut T);
impl<'a, T> ExternalExclusive<'a, T> {
    pub fn new(handle: &'a mut T) -> Self {
        Self(handle)
    }
}

/// Share by reference; the guard spans the read through durable publication.
pub struct InternalLock<T>(Mutex<T>);
impl<T> InternalLock<T> {
    pub fn new(handle: T) -> Self {
        Self(Mutex::new(handle))
    }
    pub fn into_inner(self) -> std::sync::LockResult<T> {
        self.0.into_inner()
    }
}

/// One handle per writer. Pin the latest root and certify the accessed key.
/// A WouldBlock conflict calls for a new transaction and fresh computation.
#[repr(transparent)]
pub struct Mvcc<T>(pub T);

impl<K, V, F> ConcurrencyContract<K, V> for ExternalExclusive<'_, Tree<K, V, F>>
where
    K: Clone + Ord + Serialize + DeserializeOwned,
    V: Serialize + DeserializeOwned,
    F: SnapshotFormat,
{
    #[inline]
    fn read(&mut self, key: &K) -> io::Result<Option<V>> {
        self.0.get(key)
    }
    fn update(&mut self, key: K, rule: impl FnOnce(Option<V>) -> Option<V>) -> io::Result<u64> {
        let generation = self.0.generation();
        let change = match rule(self.0.get(&key)?) {
            Some(value) => MapChange::Associate { key, value },
            None => MapChange::Remove { key },
        };
        self.0.publish(generation, [change])
    }
}

impl<K, V, F> ConcurrencyContract<K, V> for SingleOwner<Tree<K, V, F>>
where
    K: Clone + Ord + Serialize + DeserializeOwned,
    V: Serialize + DeserializeOwned,
    F: SnapshotFormat,
{
    #[inline]
    fn read(&mut self, key: &K) -> io::Result<Option<V>> {
        self.0.get(key)
    }
    fn update(&mut self, key: K, rule: impl FnOnce(Option<V>) -> Option<V>) -> io::Result<u64> {
        ExternalExclusive::new(&mut self.0).update(key, rule)
    }
}

impl<K, V, F> ConcurrencyContract<K, V> for &InternalLock<Tree<K, V, F>>
where
    K: Clone + Ord + Serialize + DeserializeOwned,
    V: Serialize + DeserializeOwned,
    F: SnapshotFormat,
{
    fn read(&mut self, key: &K) -> io::Result<Option<V>> {
        self.0
            .lock()
            .map_err(|_| io::Error::other("poisoned tree; reopen before use"))?
            .get(key)
    }
    fn update(&mut self, key: K, rule: impl FnOnce(Option<V>) -> Option<V>) -> io::Result<u64> {
        let mut guard = self
            .0
            .lock()
            .map_err(|_| io::Error::other("poisoned tree; reopen before use"))?;
        ExternalExclusive::new(&mut *guard).update(key, rule)
    }
}

impl<K, V, F> ConcurrencyContract<K, V> for Mvcc<Tree<K, V, F>>
where
    K: Clone + Ord + Serialize + DeserializeOwned,
    V: Clone + Eq + Serialize + DeserializeOwned,
    F: SnapshotFormat,
{
    fn read(&mut self, key: &K) -> io::Result<Option<V>> {
        let mut tx = self
            .0
            .begin_latest_transaction(ConcurrencyControl::Generation, CachePolicy::Disabled)?;
        let value = tx.get(key)?;
        tx.rollback();
        Ok(value)
    }
    fn update(&mut self, key: K, rule: impl FnOnce(Option<V>) -> Option<V>) -> io::Result<u64> {
        let mut tx = self
            .0
            .begin_latest_transaction(ConcurrencyControl::KeyRange, CachePolicy::Disabled)?;
        match rule(tx.get(&key)?) {
            Some(value) => tx.put(key, value),
            None => tx.remove(key),
        }
        tx.commit()
    }
}
