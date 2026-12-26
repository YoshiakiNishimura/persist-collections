//! Finite left fold, with the iterator and reducer supplied by the caller.
pub trait Source {
    type Item;
    fn next_item(&mut self) -> Option<Self::Item>;
}

pub trait Step<T, A> {
    fn apply(&self, acc: A, item: T) -> A;
}

pub fn fold<S: Source, A, F: Step<S::Item, A>>(mut input: S, mut acc: A, f: F) -> A {
    while let Some(item) = input.next_item() {
        acc = f.apply(acc, item);
    }
    acc
}

pub struct Count;
pub struct Sum;

fn add(acc: Option<u64>, n: u64) -> Option<u64> {
    match acc {
        Some(a) => a.checked_add(n),
        None => None,
    }
}

impl<T> Step<T, Option<u64>> for Count {
    fn apply(&self, acc: Option<u64>, _: T) -> Option<u64> {
        add(acc, 1)
    }
}

impl Step<u64, Option<u64>> for Sum {
    fn apply(&self, acc: Option<u64>, item: u64) -> Option<u64> {
        add(acc, item)
    }
}

pub fn count<S: Source>(input: S) -> Option<u64> {
    fold(input, Some(0), Count)
}

pub fn sum<S: Source<Item = u64>>(input: S) -> Option<u64> {
    fold(input, Some(0), Sum)
}

pub trait Compare<T> {
    fn less(&self, a: &T, b: &T) -> bool;
}

pub struct Extreme<C> {
    order: C,
    greatest: bool,
}

impl<T, C: Compare<T>> Step<T, Option<T>> for Extreme<C> {
    fn apply(&self, acc: Option<T>, item: T) -> Option<T> {
        match acc {
            None => Some(item),
            Some(old) => {
                let replace = if self.greatest {
                    self.order.less(&old, &item)
                } else {
                    self.order.less(&item, &old)
                };
                if replace {
                    Some(item)
                } else {
                    Some(old)
                }
            }
        }
    }
}

pub fn min<S: Source, C: Compare<S::Item>>(input: S, order: C) -> Option<S::Item> {
    fold(
        input,
        None,
        Extreme {
            order,
            greatest: false,
        },
    )
}

pub fn max<S: Source, C: Compare<S::Item>>(input: S, order: C) -> Option<S::Item> {
    fold(
        input,
        None,
        Extreme {
            order,
            greatest: true,
        },
    )
}
