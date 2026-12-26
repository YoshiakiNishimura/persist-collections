//! Pull-based projections and predicate restrictions over the fold source.
use crate::folding::Source;

pub trait Project<T> {
    type Output;
    fn project(&self, item: T) -> Self::Output;
}

pub struct Mapped<S, F> {
    pub input: S,
    pub function: F,
}

impl<S: Source, F: Project<S::Item>> Source for Mapped<S, F> {
    type Item = F::Output;

    fn next_item(&mut self) -> Option<Self::Item> {
        match self.input.next_item() {
            Some(item) => Some(self.function.project(item)),
            None => None,
        }
    }
}

pub trait Test<T> {
    fn accepts(&mut self, item: &T) -> bool;
}

pub struct Restricted<S, P> {
    pub input: S,
    pub predicate: P,
}

impl<S: Source, P: Test<S::Item>> Source for Restricted<S, P> {
    type Item = S::Item;

    fn next_item(&mut self) -> Option<Self::Item> {
        while let Some(item) = self.input.next_item() {
            if self.predicate.accepts(&item) {
                return Some(item);
            }
        }
        None
    }
}
