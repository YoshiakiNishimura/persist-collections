use crate::{Collection, IdRecord, IdRecords, OrderedAddresses, Selection};
use std::ops::RangeInclusive;

/// An inspectable function from a record to a truth value.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub enum RecordPredicate<T> {
    IdBetween(RangeInclusive<u64>),
    TextEq(T),
    And(Box<Self>, Box<Self>),
}

impl<T> RecordPredicate<T> {
    /// Compose restrictions by intersection.
    pub fn and(self, other: Self) -> Self {
        Self::And(Box::new(self), Box::new(other))
    }

    /// Return an ID interval containing every possible match.
    ///
    /// An empty interval has its start greater than its end.
    pub fn id_bounds(&self) -> RangeInclusive<u64> {
        match self {
            Self::IdBetween(bounds) => bounds.clone(),
            Self::TextEq(_) => 0..=u64::MAX,
            Self::And(left, right) => {
                let left = left.id_bounds();
                let right = right.id_bounds();
                (*left.start()).max(*right.start())..=(*left.end()).min(*right.end())
            }
        }
    }
}

impl<T: AsRef<str>> RecordPredicate<T> {
    /// Evaluate the full predicate against a candidate, including any residual filter.
    pub fn matches(&self, id: u64, text: &str) -> bool {
        match self {
            Self::IdBetween(bounds) => bounds.contains(&id),
            Self::TextEq(expected) => text == expected.as_ref(),
            Self::And(left, right) => left.matches(id, text) && right.matches(id, text),
        }
    }
}

/// Produce candidates from this version in entry order. Each entry may be
/// yielded at most once and every match must be included. Extra candidates
/// are allowed. An index that cannot answer a predicate can scan instead.
pub trait SearchStrategy<C: Collection<Address = u64>, T>: Sized {
    fn candidates<'a>(
        self,
        collection: &'a C,
        predicate: &RecordPredicate<T>,
    ) -> impl Iterator<Item = (u64, &'a C::Item)> + use<'a, Self, C, T>;
}

/// Examine every entry.
#[derive(Clone, Copy, Debug)]
pub struct FullScan;

/// Seek the predicate's inclusive ID interval using the collection's index.
#[derive(Clone, Copy, Debug)]
pub struct OrderedRange;

impl<C: Collection<Address = u64>, T> SearchStrategy<C, T> for FullScan {
    fn candidates<'a>(
        self,
        c: &'a C,
        _: &RecordPredicate<T>,
    ) -> impl Iterator<Item = (u64, &'a C::Item)> + use<'a, C, T> {
        c.entries()
    }
}

impl<C: OrderedAddresses<Address = u64>, T> SearchStrategy<C, T> for OrderedRange {
    fn candidates<'a>(
        self,
        c: &'a C,
        p: &RecordPredicate<T>,
    ) -> impl Iterator<Item = (u64, &'a C::Item)> + use<'a, C, T> {
        c.entries_in(p.id_bounds())
    }
}

/// A predicate with an explicit candidate source.
pub struct Search<T, S>(RecordPredicate<T>, S);

impl<T> RecordPredicate<T> {
    pub fn using<S>(self, strategy: S) -> Search<T, S> {
        Search(self, strategy)
    }
}

impl AsRef<str> for IdRecord {
    fn as_ref(&self) -> &str {
        self.text()
    }
}

impl<C, T, S> Selection<C> for Search<T, S>
where
    C: Collection<Address = u64>,
    C::Item: AsRef<str>,
    T: AsRef<str>,
    S: SearchStrategy<C, T>,
{
    fn select(self, collection: &C) -> impl Iterator<Item = (u64, &C::Item)> {
        let Self(predicate, strategy) = self;
        strategy
            .candidates(collection, &predicate)
            .filter(move |(id, value)| predicate.matches(*id, value.as_ref()))
    }
}

impl<T: AsRef<str>> Selection<IdRecords> for RecordPredicate<T> {
    fn select(self, collection: &IdRecords) -> impl Iterator<Item = (u64, &IdRecord)> {
        self.using(OrderedRange).select(collection)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{All, restrict};

    #[test]
    fn composed_restriction_agrees_with_sequential_filters() -> std::io::Result<()> {
        let mut records = IdRecords::empty();
        for text in ["note", "other", "note", "note", "other"] {
            records.apply(records.prepare_insert(text.into())?)?;
        }
        let left = RecordPredicate::IdBetween(2..=5);
        let right = RecordPredicate::TextEq("note");
        let combined = left.clone().and(right.clone());
        assert_eq!(combined.id_bounds(), 2..=5);

        let sequential: Vec<_> = restrict(&records, All)
            .filter(|(id, record)| left.matches(*id, record.text()))
            .filter(|(id, record)| right.matches(*id, record.text()))
            .map(|(id, _)| id)
            .collect();
        assert_eq!(
            restrict(&records, combined)
                .map(|(id, _)| id)
                .collect::<Vec<_>>(),
            sequential
        );
        assert_eq!(sequential, [3, 4]);

        let disjoint = left.and(RecordPredicate::IdBetween(8..=10));
        assert!(disjoint.id_bounds().is_empty());
        assert!(restrict(&records, disjoint).next().is_none());
        Ok(())
    }
}
