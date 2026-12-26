//! Run counting and bounded ranking over storage adapters.

/// The input is sorted. Starting a run consumes its first key.
pub trait Runs {
    fn start(&mut self) -> bool;
    fn consume_equal(&mut self) -> bool;
    fn emit(&mut self, count: u64);
}

fn count_run<S: Runs>(s: &mut S) {
    let mut count = 1u64;
    while s.consume_equal() {
        count += 1;
    }
    s.emit(count);
}

pub fn count_runs<S: Runs>(s: &mut S) {
    while s.start() {
        count_run(s);
    }
}

/// The cursor starts at the best ranked item. The flag breaks score ties
/// by comparing the incoming key with the current key.
pub trait Ranking {
    fn current(&self) -> Option<(u64, bool)>;
    fn advance(&mut self);
    fn insert(&mut self);
    fn remove_last(&mut self);
}

pub fn offer<R: Ranking>(r: &mut R, score: u64, len: usize, k: usize) {
    while let Some((other, key_le)) = r.current() {
        if score > other || (score == other && key_le) {
            break;
        }
        r.advance();
    }
    r.insert();
    if len == k {
        r.remove_last();
    }
}

/// Project a sorted sequence of key-value pairs into aligned keys and values.
pub trait Keyed: crate::sorting::Sequence {
    type Keys: Runs;
    type Values;
    fn separate(self) -> (Self::Keys, Self::Values);
}

/// The counted runs delimit contiguous slices of the stable payload.
pub fn group_by<S: Keyed>(input: S, len: usize) -> (S::Keys, S::Values) {
    let sorted = crate::sorting::sort(input, len);
    let (mut keys, values) = sorted.separate();
    count_runs(&mut keys);
    (keys, values)
}
