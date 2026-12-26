use crate::{CollectionShape, IdChange, IdRecord, IdRecords};
use std::{
    io,
    ops::{Bound, Range, RangeBounds},
};

/// A collection's addressing domain, ordered traversal, and accepted changes.
pub trait Collection: CollectionShape {
    type Address: Clone;
    type Item;
    type Change: ApplyRule<Self>;

    /// Traverse entries in the order guaranteed by the collection.
    fn entries(&self) -> impl Iterator<Item = (Self::Address, &Self::Item)>;

    /// Resolve a single address.
    fn at(&self, address: Self::Address) -> Option<&Self::Item>;

    /// Apply one change allowed by this collection's contract.
    fn apply(&mut self, change: Self::Change) -> io::Result<()>;
}

/// A restriction over a collection's addresses and values.
pub trait Selection<C: Collection + ?Sized> {
    fn select(self, collection: &C) -> impl Iterator<Item = (C::Address, &C::Item)>;
}

/// Select every entry.
pub struct All;

/// Select zero or one entries at the given address.
pub struct One<K>(pub K);

/// Select entries for which the predicate accepts the address and value.
pub struct Matching<P>(pub P);

/// Select an interval of addresses, preserving the original addresses.
pub struct Between<R>(pub R);

/// Addresses have an ascending order and support direct interval traversal.
pub trait OrderedAddresses: Collection<Address: Ord> {
    fn entries_in(
        &self,
        bounds: impl RangeBounds<Self::Address>,
    ) -> impl Iterator<Item = (Self::Address, &Self::Item)>;
}

impl<C: Collection + ?Sized> Selection<C> for All {
    fn select(self, collection: &C) -> impl Iterator<Item = (C::Address, &C::Item)> {
        collection.entries()
    }
}

impl<C: Collection> Selection<C> for One<C::Address> {
    fn select(self, collection: &C) -> impl Iterator<Item = (C::Address, &C::Item)> {
        let address = self.0;
        collection
            .at(address.clone())
            .map(|item| (address, item))
            .into_iter()
    }
}

impl<C, P> Selection<C> for Matching<P>
where
    C: Collection + ?Sized,
    P: FnMut(C::Address, &C::Item) -> bool,
{
    fn select(mut self, collection: &C) -> impl Iterator<Item = (C::Address, &C::Item)> {
        crate::mapping::matching(collection.entries(), move |entry| {
            (self.0)(entry.0.clone(), entry.1)
        })
    }
}

impl<C: OrderedAddresses, R: RangeBounds<C::Address>> Selection<C> for Between<R> {
    fn select(self, collection: &C) -> impl Iterator<Item = (C::Address, &C::Item)> {
        collection.entries_in(self.0)
    }
}

/// Borrow entries selected from a collection, keeping their original addresses.
pub fn restrict<C: Collection + ?Sized>(
    collection: &C,
    selection: impl Selection<C>,
) -> impl Iterator<Item = (C::Address, &C::Item)> {
    selection.select(collection)
}

/// A rule that can be applied to collections meeting its requirements.
pub trait ApplyRule<C: Collection + ?Sized> {
    fn apply_to(self, collection: &mut C) -> io::Result<()>;
}

/// Apply a rule to an eligible collection in memory.
pub fn apply<C: Collection>(collection: &mut C, rule: impl ApplyRule<C>) -> io::Result<()> {
    rule.apply_to(collection)
}

/// Derive one atomic rule by composing a finite sequence of `apply` rules.
///
/// The original collection is replaced only after every rule succeeds. An
/// empty batch is the identity rule.
pub struct ApplyBatch<R>(pub Vec<R>);

impl<C, R> ApplyRule<C> for ApplyBatch<R>
where
    C: Clone + Collection,
    R: ApplyRule<C>,
{
    fn apply_to(self, collection: &mut C) -> io::Result<()> {
        let mut candidate = collection.clone();
        for rule in self.0 {
            apply(&mut candidate, rule)?;
        }
        *collection = candidate;
        Ok(())
    }
}

/// Values can be replaced at an existing position, preserving all positions and length.
pub trait ReplacePosition: Collection<Address = usize> {
    fn replace_position(&mut self, at: usize, value: Self::Item) -> io::Result<()>;
}

/// A position can be removed and subsequent positions shift down by one.
pub trait RemovePosition: Collection<Address = usize> {
    fn remove_position(&mut self, at: usize) -> io::Result<()>;
}

/// An element can be appended while preserving all existing positions.
pub trait AppendPosition: Collection<Address = usize> {
    fn append_position(&mut self, value: Self::Item) -> io::Result<()>;
}

/// An element can be inserted at a position, shifting that position and later ones.
pub trait InsertPosition: Collection<Address = usize> {
    fn insert_position(&mut self, at: usize, value: Self::Item) -> io::Result<()>;
}

/// An explicit unique key can be removed without changing any remaining keys.
pub trait RemoveKey: Collection {
    fn remove_key(&mut self, key: Self::Address) -> io::Result<()>;
}

/// A key can be associated with a value, replacing an existing association.
pub trait AssociateKey: Collection {
    fn associate_key(&mut self, key: Self::Address, value: Self::Item) -> io::Result<()>;
}

/// Several keys can be associated in one representation-specific batch.
pub trait AssociateMany: Collection {
    fn associate_many(&mut self, entries: Vec<(Self::Address, Self::Item)>) -> io::Result<()>;
}

/// Several keys can be removed in one representation-specific batch.
pub trait RemoveMany: Collection {
    fn remove_many(&mut self, keys: Vec<Self::Address>) -> io::Result<()>;
}

/// An already allocated key can be inserted together with its next allocation state.
pub trait InsertAllocatedKey: Collection {
    type Value;

    fn insert_allocated_key(
        &mut self,
        key: Self::Address,
        value: Self::Value,
        next_key: Self::Address,
    ) -> io::Result<()>;
}

/// Append a value after the last position.
pub struct PushBack<T>(pub T);

impl<C: AppendPosition> ApplyRule<C> for PushBack<C::Item> {
    fn apply_to(self, collection: &mut C) -> io::Result<()> {
        collection.append_position(self.0)
    }
}

/// Insert a value at a position, shifting existing positions from there onward.
///
/// ```compile_fail
/// use persist_collections::{InsertAt, apply};
/// let mut array = [1, 2, 3];
/// apply(&mut array, InsertAt { at: 1, value: 4 }).unwrap();
/// ```
pub struct InsertAt<T> {
    pub at: usize,
    pub value: T,
}

impl<C: InsertPosition> ApplyRule<C> for InsertAt<C::Item> {
    fn apply_to(self, collection: &mut C) -> io::Result<()> {
        collection.insert_position(self.at, self.value)
    }
}

/// Remove a record at a stable key.
///
/// ```compile_fail
/// use persist_collections::{RemoveByKey, apply};
/// let mut sequence = vec![1, 2, 3];
/// apply(&mut sequence, RemoveByKey(1_usize)).unwrap();
/// ```
pub struct RemoveByKey<K>(pub K);

impl<C: RemoveKey> ApplyRule<C> for RemoveByKey<C::Address> {
    fn apply_to(self, collection: &mut C) -> io::Result<()> {
        collection.remove_key(self.0)
    }
}

/// Associate one key with a value, replacing the old value when present.
pub struct Associate<K, V> {
    pub key: K,
    pub value: V,
}

impl<C: AssociateKey> ApplyRule<C> for Associate<C::Address, C::Item> {
    fn apply_to(self, collection: &mut C) -> io::Result<()> {
        collection.associate_key(self.key, self.value)
    }
}

/// Associate several keys through the common `apply` operation.
pub struct AssociateBatch<K, V>(pub Vec<(K, V)>);

impl<C: AssociateMany> ApplyRule<C> for AssociateBatch<C::Address, C::Item> {
    fn apply_to(self, collection: &mut C) -> io::Result<()> {
        collection.associate_many(self.0)
    }
}

/// Remove several keys through the common `apply` operation.
pub struct RemoveBatch<K>(pub Vec<K>);

impl<C: RemoveMany> ApplyRule<C> for RemoveBatch<C::Address> {
    fn apply_to(self, collection: &mut C) -> io::Result<()> {
        collection.remove_many(self.0)
    }
}

/// A change to a finite partial function.
#[derive(Clone)]
pub enum MapChange<K, V> {
    Associate { key: K, value: V },
    Remove { key: K },
}

impl<C> ApplyRule<C> for MapChange<C::Address, C::Item>
where
    C: AssociateKey + RemoveKey,
{
    fn apply_to(self, collection: &mut C) -> io::Result<()> {
        match self {
            Self::Associate { key, value } => collection.associate_key(key, value),
            Self::Remove { key } => collection.remove_key(key),
        }
    }
}

/// Add a record using its allocated key and advance the allocation state.
pub struct InsertAllocated<K, T> {
    pub key: K,
    pub value: T,
    pub next_key: K,
}

impl<C: InsertAllocatedKey> ApplyRule<C> for InsertAllocated<C::Address, C::Value> {
    fn apply_to(self, collection: &mut C) -> io::Result<()> {
        collection.insert_allocated_key(self.key, self.value, self.next_key)
    }
}

/// Replace the value at a position while preserving the collection's domain.
pub struct ReplaceAt<T> {
    pub at: usize,
    pub value: T,
}

impl<C: ReplacePosition> ApplyRule<C> for ReplaceAt<C::Item> {
    fn apply_to(self, collection: &mut C) -> io::Result<()> {
        collection.replace_position(self.at, self.value)
    }
}

/// Remove an element from a sequence with shifting positions.
///
/// ```compile_fail
/// use persist_collections::{RemoveAt, apply};
/// let mut array = [1, 2, 3];
/// apply(&mut array, RemoveAt { at: 1 }).unwrap();
/// ```
pub struct RemoveAt {
    pub at: usize,
}

impl<C: RemovePosition> ApplyRule<C> for RemoveAt {
    fn apply_to(self, collection: &mut C) -> io::Result<()> {
        collection.remove_position(self.at)
    }
}

/// Changes to a variable-length positional sequence.
pub enum VecChange<T> {
    Push(T),
    Insert { at: usize, value: T },
    Remove { at: usize },
    Replace { at: usize, value: T },
}

/// A change that preserves the length of a fixed-size array.
pub enum ArrayChange<T> {
    Replace { at: usize, value: T },
}

impl<T> ApplyRule<Vec<T>> for VecChange<T> {
    fn apply_to(self, collection: &mut Vec<T>) -> io::Result<()> {
        Collection::apply(collection, self)
    }
}

impl<T, const N: usize> ApplyRule<[T; N]> for ArrayChange<T> {
    fn apply_to(self, collection: &mut [T; N]) -> io::Result<()> {
        Collection::apply(collection, self)
    }
}

impl ApplyRule<IdRecords> for IdChange<String> {
    fn apply_to(self, collection: &mut IdRecords) -> io::Result<()> {
        IdRecords::apply(collection, self)
    }
}

// Borrow a candidate slice directly, without copying it into a Vec.
impl<T> ApplyRule<[T]> for std::convert::Infallible {
    fn apply_to(self, _: &mut [T]) -> io::Result<()> {
        match self {}
    }
}
impl<T> Collection for [T] {
    type Address = usize;
    type Item = T;
    type Change = std::convert::Infallible;
    fn entries(&self) -> impl Iterator<Item = (usize, &T)> {
        self.iter().enumerate()
    }
    fn at(&self, i: usize) -> Option<&T> {
        self.get(i)
    }
    fn apply(&mut self, change: Self::Change) -> io::Result<()> {
        match change {}
    }
}

impl<T> Collection for Vec<T> {
    type Address = usize;
    type Item = T;
    type Change = VecChange<T>;

    fn entries(&self) -> impl Iterator<Item = (usize, &T)> {
        self.iter().enumerate()
    }

    fn at(&self, address: usize) -> Option<&T> {
        self.get(address)
    }

    fn apply(&mut self, change: Self::Change) -> io::Result<()> {
        match change {
            VecChange::Push(value) => apply(self, PushBack(value)),
            VecChange::Insert { at, value } => apply(self, InsertAt { at, value }),
            VecChange::Remove { at } => apply(self, RemoveAt { at }),
            VecChange::Replace { at, value } => apply(self, ReplaceAt { at, value }),
        }
    }
}

impl<T> OrderedAddresses for Vec<T> {
    fn entries_in(&self, bounds: impl RangeBounds<usize>) -> impl Iterator<Item = (usize, &T)> {
        entries_at(self, bounds)
    }
}

impl<T> AppendPosition for Vec<T> {
    fn append_position(&mut self, value: T) -> io::Result<()> {
        self.push(value);
        Ok(())
    }
}

impl<T> InsertPosition for Vec<T> {
    fn insert_position(&mut self, at: usize, value: T) -> io::Result<()> {
        if at > self.len() {
            return Err(invalid_position(at));
        }
        self.insert(at, value);
        Ok(())
    }
}

impl<T> ReplacePosition for Vec<T> {
    fn replace_position(&mut self, at: usize, value: T) -> io::Result<()> {
        replace_at(self, at, value)
    }
}

impl<T> RemovePosition for Vec<T> {
    fn remove_position(&mut self, at: usize) -> io::Result<()> {
        if at >= self.len() {
            return Err(invalid_position(at));
        }
        self.remove(at);
        Ok(())
    }
}

impl<T, const N: usize> Collection for [T; N] {
    type Address = usize;
    type Item = T;
    type Change = ArrayChange<T>;

    fn entries(&self) -> impl Iterator<Item = (usize, &T)> {
        self.iter().enumerate()
    }

    fn at(&self, address: usize) -> Option<&T> {
        self.as_slice().get(address)
    }

    fn apply(&mut self, change: Self::Change) -> io::Result<()> {
        let ArrayChange::Replace { at, value } = change;
        apply(self, ReplaceAt { at, value })
    }
}

impl<T, const N: usize> ReplacePosition for [T; N] {
    fn replace_position(&mut self, at: usize, value: T) -> io::Result<()> {
        replace_at(self, at, value)
    }
}

impl<T, const N: usize> OrderedAddresses for [T; N] {
    fn entries_in(&self, bounds: impl RangeBounds<usize>) -> impl Iterator<Item = (usize, &T)> {
        entries_at(self, bounds)
    }
}

impl Collection for IdRecords {
    type Address = u64;
    type Item = IdRecord;
    type Change = IdChange<String>;

    fn entries(&self) -> impl Iterator<Item = (u64, &IdRecord)> {
        self.restrict(..).iter().map(|record| (record.id(), record))
    }

    fn at(&self, id: u64) -> Option<&IdRecord> {
        self.find(id)
    }

    fn apply(&mut self, change: Self::Change) -> io::Result<()> {
        IdRecords::apply(self, change)
    }
}

impl OrderedAddresses for IdRecords {
    fn entries_in(&self, bounds: impl RangeBounds<u64>) -> impl Iterator<Item = (u64, &IdRecord)> {
        self.restrict(bounds)
            .iter()
            .map(|record| (record.id(), record))
    }
}

fn entries_at<T>(
    values: &[T],
    bounds: impl RangeBounds<usize>,
) -> impl Iterator<Item = (usize, &T)> {
    let positions = position_interval(values.len(), bounds);
    positions.clone().zip(values[positions].iter())
}

pub(crate) fn position_interval(len: usize, bounds: impl RangeBounds<usize>) -> Range<usize> {
    let start = match bounds.start_bound() {
        Bound::Included(at) => *at,
        Bound::Excluded(at) => at.saturating_add(1),
        Bound::Unbounded => 0,
    }
    .min(len);
    let end = match bounds.end_bound() {
        Bound::Included(at) => at.saturating_add(1),
        Bound::Excluded(at) => *at,
        Bound::Unbounded => len,
    }
    .clamp(start, len);
    start..end
}

fn replace_at<T>(values: &mut [T], at: usize, value: T) -> io::Result<()> {
    *values.get_mut(at).ok_or_else(|| invalid_position(at))? = value;
    Ok(())
}

fn invalid_position(at: usize) -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        format!("position {at} is out of bounds"),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interval_selection_keeps_original_addresses_across_collection_types() -> io::Result<()> {
        let mut values = vec![10, 20];
        apply(&mut values, PushBack(40))?;
        apply(&mut values, InsertAt { at: 2, value: 30 })?;
        assert!(apply(&mut values, InsertAt { at: 7, value: 1 }).is_err());
        let slots = [10, 20, 30, 40];
        assert_eq!(
            restrict(&values, Between(1..3)).collect::<Vec<_>>(),
            [(1, &20), (2, &30)]
        );
        assert_eq!(
            restrict(&slots, Between(1..=2)).collect::<Vec<_>>(),
            [(1, &20), (2, &30)]
        );
        assert!(restrict(&slots, Between(usize::MAX..)).next().is_none());
        assert!(
            restrict(&slots, Between((Bound::Included(3), Bound::Excluded(1))))
                .next()
                .is_none()
        );

        let mut records = IdRecords::empty();
        for (key, value) in [(1, "first"), (2, "second"), (3, "third")] {
            apply(
                &mut records,
                InsertAllocated {
                    key,
                    value: value.into(),
                    next_key: key + 1,
                },
            )?;
        }
        assert!(
            apply(
                &mut records,
                InsertAllocated {
                    key: 3,
                    value: "duplicate".into(),
                    next_key: 4,
                }
            )
            .is_err()
        );
        apply(&mut records, RemoveByKey(2))?;
        assert_eq!(
            restrict(&records, Between(2..=3))
                .map(|(key, _)| key)
                .collect::<Vec<_>>(),
            [3]
        );
        assert_eq!(records.next_id(), 4);
        Ok(())
    }

    #[test]
    fn the_same_replacement_rule_preserves_the_domain_of_both_sequences() -> io::Result<()> {
        fn replace_second<C: ReplacePosition<Item = i32>>(values: &mut C) -> io::Result<()> {
            apply(values, ReplaceAt { at: 1, value: 99 })
        }

        let mut vector = vec![10, 20, 30];
        let mut array = [10, 20, 30];
        replace_second(&mut vector)?;
        replace_second(&mut array)?;
        assert_eq!(vector, array);
        assert_eq!(restrict(&vector, All).count(), 3);
        assert_eq!(restrict(&array, All).count(), 3);
        assert!(apply(&mut array, ReplaceAt { at: 3, value: 0 }).is_err());
        assert_eq!(array, [10, 99, 30]);

        apply(&mut vector, RemoveAt { at: 0 })?;
        assert_eq!(restrict(&vector, One(0)).next(), Some((0, &99)));
        assert_eq!(vector, [99, 30]);
        Ok(())
    }

    #[test]
    fn positional_restrictions_keep_addresses_and_updates_enforce_length() -> io::Result<()> {
        let mut values = vec![10, 20, 30];
        assert_eq!(restrict(&values, One(1)).next(), Some((1, &20)));
        assert_eq!(
            restrict(&values, Matching(|_, value: &i32| *value != 20)).collect::<Vec<_>>(),
            [(0, &10), (2, &30)]
        );
        assert!(apply(&mut values, VecChange::Remove { at: 3 }).is_err());
        apply(&mut values, VecChange::Remove { at: 1 })?;
        assert_eq!(
            restrict(&values, All).collect::<Vec<_>>(),
            [(0, &10), (1, &30)]
        );
        apply(&mut values, VecChange::Insert { at: 2, value: 40 })?;
        apply(&mut values, VecChange::Replace { at: 1, value: 35 })?;
        apply(&mut values, VecChange::Push(50))?;
        assert_eq!(values, [10, 35, 40, 50]);

        let mut slots = [10, 20, 20];
        assert!(restrict(&slots, One(3)).next().is_none());
        assert_eq!(
            restrict(&slots, Matching(|_, value: &i32| *value == 20)).collect::<Vec<_>>(),
            [(1, &20), (2, &20)]
        );
        assert!(apply(&mut slots, ArrayChange::Replace { at: 3, value: 0 }).is_err());
        apply(&mut slots, ArrayChange::Replace { at: 1, value: 99 })?;
        assert_eq!(restrict(&slots, All).count(), 3);
        assert_eq!(slots, [10, 99, 20]);
        assert_eq!(restrict(&[0_u8; 0], All).count(), 0);
        Ok(())
    }

    #[test]
    fn id_restrictions_preserve_stable_addresses() -> io::Result<()> {
        let mut records = IdRecords::empty();
        for text in ["first", "repeated", "repeated"] {
            let change = records.prepare_insert(text.into())?;
            apply(&mut records, change)?;
        }
        apply(&mut records, IdChange::Delete { id: 1 })?;
        assert!(restrict(&records, One(1)).next().is_none());
        let (id, record) = restrict(&records, One(3)).next().unwrap();
        assert_eq!((id, record.text()), (3, "repeated"));
        assert_eq!(
            restrict(&records, All)
                .map(|(id, _)| id)
                .collect::<Vec<_>>(),
            [2, 3]
        );
        let selected = restrict(
            &records,
            Matching(|id, record: &IdRecord| id < 3 && record.text() == "repeated"),
        );
        assert_eq!(selected.map(|(id, _)| id).collect::<Vec<_>>(), [2]);
        assert_eq!(records.next_id(), 4);
        Ok(())
    }
}
