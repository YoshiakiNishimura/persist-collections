//! Lazy transformations over the same pull interface as left folds.
use crate::folding::Input;
use persist_collections_proof_kernel::{folding::Source, mapping as kernel};

struct Project<F>(F);
impl<T, U, F: Fn(T) -> U> kernel::Project<T> for Project<F> {
    type Output = U;
    fn project(&self, item: T) -> U {
        (self.0)(item)
    }
}

struct Projection<I, F>(kernel::Mapped<Input<I>, Project<F>>);
impl<I: Iterator, U, F: Fn(I::Item) -> U> Iterator for Projection<I, F> {
    type Item = U;
    fn next(&mut self) -> Option<U> {
        self.0.next_item()
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.input.0.size_hint()
    }
}

/// Transform each occurrence on demand, in iteration order. Equal results
/// remain separate. Include the address in the output to retain identity.
pub fn map<T, U>(
    values: impl IntoIterator<Item = T>,
    function: impl Fn(T) -> U,
) -> impl Iterator<Item = U> {
    Projection(kernel::Mapped {
        input: Input(values.into_iter()),
        function: Project(function),
    })
}

pub(crate) struct Test<P>(pub(crate) P);
impl<T, P: FnMut(&T) -> bool> kernel::Test<T> for Test<P> {
    fn accepts(&mut self, item: &T) -> bool {
        (self.0)(item)
    }
}

pub(crate) fn matching<T>(
    values: impl Iterator<Item = T>,
    predicate: impl FnMut(&T) -> bool,
) -> impl Iterator<Item = T> {
    let mut stream = kernel::Restricted {
        input: Input(values),
        predicate: Test(predicate),
    };
    std::iter::from_fn(move || stream.next_item())
}
