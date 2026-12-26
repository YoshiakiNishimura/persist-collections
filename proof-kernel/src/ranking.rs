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

pub fn frequencies<S: Runs>(s: &mut S) {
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
