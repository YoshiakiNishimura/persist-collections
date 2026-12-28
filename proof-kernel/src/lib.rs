#![forbid(unsafe_code)]

/// Errors produced by the generation rules used at the database ROOT boundary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GenerationError {
    CandidateNewerThanRoot,
    StaleCandidate,
    RootOverflow,
}

/// A candidate belongs to the admitted state set only when it was derived from
/// the current ROOT or an earlier ROOT.
pub const fn candidate_generation_valid(root: u64, candidate: u64) -> bool {
    candidate <= root
}

/// Return the generation published by a commit.
///
/// Only a candidate based on the current ROOT may commit, and ROOT cannot wrap.
pub fn committed_generation(root: u64, candidate: u64) -> Result<u64, GenerationError> {
    if candidate > root {
        return Err(GenerationError::CandidateNewerThanRoot);
    }
    if candidate < root {
        return Err(GenerationError::StaleCandidate);
    }
    root.checked_add(1).ok_or(GenerationError::RootOverflow)
}

/// Integer division rounded toward positive infinity.
#[allow(
    clippy::manual_checked_ops,
    clippy::manual_is_multiple_of,
    reason = "the explicit zero branch and remainder are directly reducible in the Aeneas proof"
)]
pub fn ceil_div(numerator: u64, denominator: u64) -> Option<u64> {
    if denominator == 0 {
        None
    } else {
        Some(numerator / denominator + u64::from(numerator % denominator != 0))
    }
}

/// The decision made after evaluating every rule affected by a change.
pub const fn incremental_constraint_valid(affected_rules_valid: bool) -> bool {
    affected_rules_valid
}

/// The corresponding full constraint decision, partitioned into affected and
/// unaffected rules.
pub const fn full_constraint_valid(
    affected_rules_valid: bool,
    unaffected_rules_valid: bool,
) -> bool {
    affected_rules_valid && unaffected_rules_valid
}

/// Emit one gap between consecutive live frames, subject to the manifest limit.
pub fn reclaim_gap(cursor: u64, start: u64, count: u64) -> Option<(u64, u64)> {
    if cursor < start && count < 4096 {
        Some((cursor, start))
    } else {
        None
    }
}

/// A successful allocation returns its address and the new free cursor.
pub fn reuse_gap(start: u64, end: u64, lower: u64, size: u64) -> Option<(u64, u64)> {
    if start < lower {
        return None;
    }
    match start.checked_add(size) {
        Some(next) if next <= end => Some((start, next)),
        _ => None,
    }
}

/// Keep the fence key, and require a mapped, strictly earlier destination.
pub fn relocate_link(first: u64, mapped: Option<u64>, limit: u64) -> Option<(u64, u64)> {
    match mapped {
        Some(address) if address < limit => Some((first, address)),
        _ => None,
    }
}

/// The compacted layout must occupy the other file.
pub fn compact_target(alternate: bool) -> bool {
    !alternate
}

/// Queue a branch's bounded prefix in reverse, so DFS visits left to right.
/// The page reader limits children to FANOUT (16).
pub fn queue_children<T: Copy>(stack: &mut Vec<T>, children: &[T], count: usize) {
    if count != 0 {
        let last = count - 1;
        stack.push(children[last]);
        queue_children(stack, children, last);
    }
}

/// The reader has consumed the frame, including its length prefix.
pub fn live_frame(start: u64, end: u64, limit: u64) -> Option<(u64, u64)> {
    if start < end && end <= limit {
        Some((start, end))
    } else {
        None
    }
}

/// Page storage supplies the stack and one checked expansion.
pub trait PageWalk {
    type Link;
    type Error;
    fn pop(&mut self) -> Option<Self::Link>;
    fn visit(&mut self, link: Self::Link) -> Result<(), Self::Error>;
}

/// Drain the frontier, stopping immediately on a failed page read or check.
#[allow(clippy::question_mark, reason = "extract the explicit error branch")]
pub fn walk_pages<W: PageWalk>(walk: &mut W) -> Result<(), W::Error> {
    while let Some(link) = walk.pop() {
        if let Err(error) = walk.visit(link) {
            return Err(error);
        }
    }
    Ok(())
}

/// The storage boundary for the extracted DFS adapter. The two collection
/// primitives delegate directly to their standard-library counterparts.
pub trait WalkStorage {
    type Link: Copy;
    type Map;
    type Error;
    fn pop(stack: &mut Vec<Self::Link>) -> Option<Self::Link>;
    fn insert(map: &mut Self::Map, start: u64, end: u64) -> Option<u64>;
    fn duplicate() -> Self::Error;
    fn read(&mut self, link: Self::Link) -> Result<Frame<Self::Link>, Self::Error>;
}

pub struct Frame<L> {
    pub start: u64,
    pub end: u64,
    pub children: Option<Vec<L>>,
}

pub struct Frontier<R: WalkStorage> {
    pub source: R,
    pub stack: Vec<R::Link>,
    pub live: R::Map,
}

impl<R: WalkStorage> PageWalk for Frontier<R> {
    type Link = R::Link;
    type Error = R::Error;

    fn pop(&mut self) -> Option<Self::Link> {
        R::pop(&mut self.stack)
    }

    fn visit(&mut self, link: Self::Link) -> Result<(), Self::Error> {
        match self.source.read(link) {
            Err(e) => Err(e),
            Ok(frame) => {
                if R::insert(&mut self.live, frame.start, frame.end).is_some() {
                    return Err(R::duplicate());
                }
                if let Some(children) = frame.children {
                    queue_children(&mut self.stack, &children, children.len());
                }
                Ok(())
            }
        }
    }
}

/// Seek and decode are the only format-specific operations in a frame read.
pub trait FrameInput {
    type Page;
    type Error;
    fn header(&mut self, offset: u64) -> Result<u64, Self::Error>;
    fn decode(&mut self, size: u64) -> Result<Self::Page, Self::Error>;
    fn bad_header() -> Self::Error;
    fn bad_length() -> Self::Error;
}

/// End of a nonempty, bounded read. Arithmetic never wraps.
pub fn frame_end(start: u64, size: u64, limit: u64) -> Option<u64> {
    if size == 0 || size > 16_777_216 {
        return None;
    }
    match start.checked_add(size) {
        Some(end) if end <= limit => Some(end),
        _ => None,
    }
}

/// Check the published boundary before each I/O, including before allocation.
pub fn read_frame<I: FrameInput>(
    input: &mut I,
    offset: u64,
    limit: u64,
) -> Result<(I::Page, u64), I::Error> {
    let Some(body) = frame_end(offset, 4, limit) else {
        return Err(I::bad_header());
    };
    match input.header(offset) {
        Err(e) => Err(e),
        Ok(size) => {
            let Some(end) = frame_end(body, size, limit) else {
                return Err(I::bad_length());
            };
            match input.decode(size) {
                Err(e) => Err(e),
                Ok(page) => Ok((page, end)),
            }
        }
    }
}

pub fn valid_child(child: u64, parent: u64) -> bool {
    child < parent
}

pub fn valid_row(last: u64, id: u64, next: u64) -> bool {
    last < id && id < next
}

/// External codec boundary. A parsed value also reports whether all bytes
/// were consumed. The caller computes the checksum over the exact body.
pub trait DecodeBody: Sized {
    type Value;
    type Error;
    fn parse(self) -> Result<(Self::Value, bool), Self::Error>;
    fn mismatch() -> Self::Error;
    fn trailing() -> Self::Error;
}

pub fn decode_body<D: DecodeBody>(body: D, checksum_ok: bool) -> Result<D::Value, D::Error> {
    if !checksum_ok {
        return Err(D::mismatch());
    }
    match body.parse() {
        Err(e) => Err(e),
        Ok((value, true)) => Ok(value),
        Ok((_, false)) => Err(D::trailing()),
    }
}

/// The checksum covers only bytes accepted during the body stage.
pub trait EncodeOutput {
    type Digest;
    type Error;
    fn magic(&mut self) -> Result<(), Self::Error>;
    fn body(&mut self) -> Result<Self::Digest, Self::Error>;
    fn trailer(&mut self, digest: Self::Digest) -> Result<(), Self::Error>;
}

pub fn encode_checked<O: EncodeOutput>(out: &mut O) -> Result<(), O::Error> {
    match out.magic() {
        Err(e) => Err(e),
        Ok(()) => match out.body() {
            Err(e) => Err(e),
            Ok(digest) => out.trailer(digest),
        },
    }
}

/// Storage selects the location and writes the length and body in order.
pub trait FrameOutput {
    type Error;
    fn bad_size() -> Self::Error;
    fn reserve(&mut self, bytes: u64) -> Result<u64, Self::Error>;
    fn header(&mut self, offset: u64, size: u64) -> Result<(), Self::Error>;
    fn payload(&mut self) -> Result<(), Self::Error>;
}

pub fn write_frame<O: FrameOutput>(out: &mut O, size: u64) -> Result<u64, O::Error> {
    let Some(bytes) = frame_end(4, size, u64::MAX) else {
        return Err(O::bad_size());
    };
    match out.reserve(bytes) {
        Err(e) => Err(e),
        Ok(offset) => match out.header(offset, size) {
            Err(e) => Err(e),
            Ok(()) => match out.payload() {
                Err(e) => Err(e),
                Ok(()) => Ok(offset),
            },
        },
    }
}

/// Forward-only cursor. Consume updates the most recently inspected gap.
pub trait GapCursor {
    fn advance(&mut self) -> Option<(u64, u64)>;
    fn consume(&mut self, remaining_start: Option<u64>);
}

/// Return the reserved offset and the new high-water mark.
#[allow(clippy::manual_map, reason = "extract the explicit overflow branch")]
pub fn allocate<C: GapCursor>(
    cursor: &mut C,
    tail: u64,
    lower: u64,
    size: u64,
) -> Option<(u64, u64)> {
    while let Some((start, end)) = cursor.advance() {
        if let Some((offset, next)) = reuse_gap(start, end, lower, size) {
            if next == end {
                cursor.consume(None);
            } else {
                cursor.consume(Some(next));
            }
            return Some((offset, tail));
        }
    }
    match tail.checked_add(size) {
        Some(next) => Some((tail, next)),
        None => None,
    }
}

pub const FANOUT: usize = 16;

/// Shared by leaf and branch insertion.
pub fn insert_split(len: usize) -> Option<usize> {
    if len > FANOUT {
        Some(len / 2)
    } else {
        None
    }
}

pub fn promote_child(root: bool, len: usize) -> bool {
    root && len == 1
}

/// One page inspection. A branch retains its siblings and replacement slot.
pub enum Descent<L, B, R> {
    Missing,
    Leaf(R),
    Branch(B, L),
}

pub trait TreeEdit {
    type Link;
    type Branch;
    type Output;
    type Error;
    #[allow(clippy::type_complexity)]
    fn enter(
        &mut self,
        link: Self::Link,
    ) -> Result<Descent<Self::Link, Self::Branch, Self::Output>, Self::Error>;
    fn rebuild(
        &mut self,
        branch: Self::Branch,
        child: Self::Output,
        root: bool,
    ) -> Result<Self::Output, Self::Error>;
}

/// Descend one path and rebuild only successful edits, bottom up.
/// None is a miss. A successful deletion can itself carry an empty root.
pub fn rewrite<T: TreeEdit>(
    tree: &mut T,
    link: T::Link,
    root: bool,
) -> Result<Option<T::Output>, T::Error> {
    match tree.enter(link) {
        Err(e) => Err(e),
        Ok(Descent::Missing) => Ok(None),
        Ok(Descent::Leaf(out)) => Ok(Some(out)),
        Ok(Descent::Branch(branch, child)) => match rewrite(tree, child, false) {
            Err(e) => Err(e),
            Ok(None) => Ok(None),
            Ok(Some(out)) => match tree.rebuild(branch, out, root) {
                Err(e) => Err(e),
                Ok(result) => Ok(Some(result)),
            },
        },
    }
}

/// Compare a branch fence against the current search key.
pub trait Fences {
    fn at_or_before(&self, slot: usize) -> bool;
}

/// On a nonempty validated branch, slot zero is also the fallback for
/// keys below the first fence. Only slots strictly above zero need probing.
pub fn child_index<F: Fences>(fences: &F, len: usize) -> usize {
    let mut lo = 0;
    let mut hi = len;
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if fences.at_or_before(mid) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

/// Compare the key of a valid leaf slot to the requested key.
pub trait LeafKeys {
    fn less(&self, slot: usize) -> bool;
    fn equal(&self, slot: usize) -> bool;
}

/// Same result contract as slice::binary_search_by_key for unique keys.
/// The half-open interval can be empty, including at the end of the leaf.
pub fn leaf_search<K: LeafKeys>(keys: &K, len: usize) -> Result<usize, usize> {
    let mut lo = 0;
    let mut hi = len;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if keys.less(mid) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo < len && keys.equal(lo) {
        Ok(lo)
    } else {
        Err(lo)
    }
}

/// A validated page and its entry count. Search keys live in the adapters.
pub enum LookupPage<B, R> {
    Branch(B, usize),
    Leaf(R, usize),
}

pub trait PointRead {
    type Link;
    type Branch: Fences;
    type Rows: LeafKeys;
    type Value;
    type Error;
    fn below(&self, root: &Self::Link) -> bool;
    #[allow(clippy::type_complexity)]
    fn read(
        &mut self,
        link: Self::Link,
    ) -> Result<LookupPage<Self::Branch, Self::Rows>, Self::Error>;
    fn child(branch: Self::Branch, index: usize) -> Self::Link;
    fn value(rows: Self::Rows, index: usize) -> Self::Value;
}

/// Follow one path. A failed read must never be reported as an absent key.
pub fn point_get<P: PointRead>(
    pages: &mut P,
    root: Option<P::Link>,
) -> Result<Option<P::Value>, P::Error> {
    let Some(mut link) = root else {
        return Ok(None);
    };
    if pages.below(&link) {
        return Ok(None);
    }
    loop {
        match pages.read(link) {
            Err(e) => return Err(e),
            Ok(LookupPage::Branch(branch, len)) => {
                let slot = child_index(&branch, len);
                link = P::child(branch, slot);
            }
            Ok(LookupPage::Leaf(rows, len)) => {
                return match leaf_search(&rows, len) {
                    Ok(slot) => Ok(Some(P::value(rows, slot))),
                    Err(_) => Ok(None),
                }
            }
        }
    }
}

/// Range adapters pin one version and expose indexed access to owned pages.
pub trait RangeRead {
    type Link;
    type Branch: Fences;
    type Rows: LeafKeys;
    type Error;
    #[allow(clippy::type_complexity)]
    fn read(
        &mut self,
        link: Self::Link,
    ) -> Result<LookupPage<Self::Branch, Self::Rows>, Self::Error>;
    fn child(&self, branch: &Self::Branch, index: usize) -> Option<Self::Link>;
    fn within(&self, rows: &Self::Rows, index: usize) -> bool;
    fn emit(&mut self, rows: &Self::Rows, index: usize) -> Result<(), Self::Error>;
}

#[allow(
    clippy::question_mark,
    reason = "extract the explicit callback error branch"
)]
fn visit_rows<P: RangeRead>(pages: &mut P, rows: P::Rows, len: usize) -> Result<(), P::Error> {
    let mut i = match leaf_search(&rows, len) {
        Ok(i) | Err(i) => i,
    };
    loop {
        if i >= len {
            return Ok(());
        }
        if !pages.within(&rows, i) {
            return Ok(());
        }
        if let Err(e) = pages.emit(&rows, i) {
            return Err(e);
        }
        i += 1;
    }
}

fn visit_page<P: RangeRead>(pages: &mut P, link: P::Link) -> Result<(), P::Error> {
    match pages.read(link) {
        Err(e) => Err(e),
        Ok(LookupPage::Leaf(rows, len)) => visit_rows(pages, rows, len),
        Ok(LookupPage::Branch(branch, len)) => {
            let i = child_index(&branch, len);
            visit_children(pages, &branch, len, i)
        }
    }
}

// Each validated branch has at most FANOUT children. Pass the same branch
// by reference while processing the remaining siblings in key order.
fn visit_children<P: RangeRead>(
    pages: &mut P,
    branch: &P::Branch,
    len: usize,
    i: usize,
) -> Result<(), P::Error> {
    if i >= len {
        return Ok(());
    }
    let Some(child) = pages.child(branch, i) else {
        return Ok(());
    };
    match visit_page(pages, child) {
        Err(e) => Err(e),
        Ok(()) => visit_children(pages, branch, len, i + 1),
    }
}

pub fn range_visit<P: RangeRead>(
    pages: &mut P,
    root: Option<P::Link>,
    ordered: bool,
) -> Result<(), P::Error> {
    if ordered {
        if let Some(link) = root {
            return visit_page(pages, link);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recursive_edit_distinguishes_absence_removal_and_failure() {
        #[derive(Default)]
        struct Probe {
            miss: bool,
            fail_read: Option<u8>,
            fail_write: Option<u8>,
            unwind: Vec<(u8, bool)>,
        }
        impl TreeEdit for Probe {
            type Link = u8;
            type Branch = u8;
            type Output = Option<u8>;
            type Error = u8;
            fn enter(&mut self, n: u8) -> Result<Descent<u8, u8, Option<u8>>, u8> {
                if self.fail_read == Some(n) {
                    return Err(n);
                }
                if n > 0 {
                    return Ok(Descent::Branch(n, n - 1));
                }
                if self.miss {
                    Ok(Descent::Missing)
                } else {
                    Ok(Descent::Leaf(None))
                }
            }
            fn rebuild(&mut self, n: u8, out: Option<u8>, root: bool) -> Result<Option<u8>, u8> {
                self.unwind.push((n, root));
                assert_eq!(out, if n == 1 { None } else { Some(n - 1) });
                if self.fail_write == Some(n) {
                    Err(n)
                } else {
                    Ok(Some(n))
                }
            }
        }
        let mut p = Probe {
            miss: true,
            ..Probe::default()
        };
        assert_eq!(rewrite(&mut p, 3, true), Ok(None));
        assert!(p.unwind.is_empty());
        p.miss = false;
        p.fail_read = Some(1);
        assert_eq!(rewrite(&mut p, 3, true), Err(1));
        assert!(p.unwind.is_empty());
        p.fail_read = None;
        assert_eq!(rewrite(&mut p, 0, true), Ok(Some(None)));
        p.fail_write = Some(2);
        assert_eq!(rewrite(&mut p, 3, true), Err(2));
        assert_eq!(p.unwind, [(1, false), (2, false)]);
        p.fail_write = None;
        p.unwind.clear();
        assert_eq!(rewrite(&mut p, 3, true), Ok(Some(Some(3))));
        assert_eq!(p.unwind, [(1, false), (2, false), (3, true)]);
    }

    #[test]
    fn frame_stops_at_first_error() {
        struct Sink {
            calls: u8,
            fail: u8,
        }
        impl Sink {
            fn step(&mut self, n: u8) -> Result<(), u8> {
                self.calls += 1;
                assert_eq!(self.calls, n);
                if n == self.fail {
                    Err(n)
                } else {
                    Ok(())
                }
            }
        }
        impl FrameOutput for Sink {
            type Error = u8;
            fn bad_size() -> u8 {
                0
            }
            fn reserve(&mut self, bytes: u64) -> Result<u64, u8> {
                assert_eq!(bytes, 13);
                self.step(1)?;
                Ok(42)
            }
            fn header(&mut self, offset: u64, size: u64) -> Result<(), u8> {
                assert_eq!((offset, size), (42, 9));
                self.step(2)
            }
            fn payload(&mut self) -> Result<(), u8> {
                self.step(3)
            }
        }
        for fail in 1..=4 {
            let mut sink = Sink { calls: 0, fail };
            for size in [0, 16 * 1024 * 1024 + 1, u64::MAX] {
                assert_eq!(write_frame(&mut sink, size), Err(0));
            }
            assert_eq!(
                write_frame(&mut sink, 9),
                if fail == 4 { Ok(42) } else { Err(fail) }
            );
            assert_eq!(sink.calls, fail.min(3));
        }
    }

    #[test]
    fn frame_arithmetic_rejects_overflow_and_invalid_sizes() {
        assert_eq!(frame_end(0, 0, u64::MAX), None);
        assert_eq!(frame_end(0, 16_777_216, 16_777_216), Some(16_777_216));
        assert_eq!(frame_end(0, 16_777_217, u64::MAX), None);
        assert_eq!(frame_end(u64::MAX - 4, 4, u64::MAX), Some(u64::MAX));
        assert_eq!(frame_end(u64::MAX - 3, 4, u64::MAX), None);
        assert_eq!(frame_end(10, 4, 13), None);
        assert!(!valid_child(8, 8));
        assert!(!valid_row(1, 1, 3));
        assert!(!valid_row(1, 3, 3));
        assert!(valid_row(1, 2, 3));
    }

    #[test]
    fn checksum_failure_skips_parse_and_trailing_input_is_rejected() {
        struct Body(bool);
        impl DecodeBody for Body {
            type Value = ();
            type Error = &'static str;
            fn parse(self) -> Result<((), bool), Self::Error> {
                assert!(self.0, "parser called before checksum validation");
                Ok(((), false))
            }
            fn mismatch() -> Self::Error {
                "checksum"
            }
            fn trailing() -> Self::Error {
                "trailing"
            }
        }
        assert_eq!(decode_body(Body(false), false), Err("checksum"));
        assert_eq!(decode_body(Body(true), true), Err("trailing"));
    }

    #[derive(Default)]
    struct TestWalk {
        stack: Vec<u64>,
        visited: Vec<u64>,
        fail: Option<u64>,
    }

    impl PageWalk for TestWalk {
        type Link = u64;
        type Error = u64;

        fn pop(&mut self) -> Option<u64> {
            self.stack.pop()
        }

        fn visit(&mut self, link: u64) -> Result<(), u64> {
            self.visited.push(link);
            if self.fail == Some(link) {
                return Err(link);
            }
            if link > 1 {
                let children = [link - 1, link - 2];
                queue_children(&mut self.stack, &children, children.len());
            }
            Ok(())
        }
    }

    #[test]
    fn outer_loop_drains_or_returns_the_first_error() {
        let mut walk = TestWalk::default();
        assert_eq!(walk_pages(&mut walk), Ok(()));
        assert!(walk.visited.is_empty());
        walk.stack.push(2);
        assert_eq!(walk_pages(&mut walk), Ok(()));
        assert_eq!(walk.visited, [2, 1, 0]);
        assert!(walk.stack.is_empty());

        walk.visited.clear();
        walk.stack.push(2);
        walk.fail = Some(1);
        assert_eq!(walk_pages(&mut walk), Err(1));
        assert_eq!(walk.visited, [2, 1]);
        assert_eq!(walk.stack, [0]);
    }

    #[test]
    fn bounded_branch_and_frame_checks() {
        let mut stack = vec![99];
        let children = std::array::from_fn::<_, 16, _>(|i| i);
        queue_children(&mut stack, &children, children.len());
        for child in children {
            assert_eq!(stack.pop(), Some(child));
        }
        assert_eq!(stack, [99]);
        assert_eq!(live_frame(8, 13, 13), Some((8, 13)));
        assert_eq!(live_frame(8, 8, 13), None);
        assert_eq!(live_frame(8, 14, 13), None);
    }

    #[test]
    fn maintenance_boundary_cases() {
        assert_eq!(reclaim_gap(1, 2, 4095), Some((1, 2)));
        assert_eq!(reclaim_gap(1, 2, 4096), None);
        assert_eq!(reclaim_gap(2, 2, 0), None);
        assert_eq!(reuse_gap(3, 9, 4, 1), None);
        assert_eq!(reuse_gap(3, 9, 3, 6), Some((3, 9)));
        assert_eq!(reuse_gap(3, u64::MAX, 0, u64::MAX), None);
        assert_eq!(relocate_link(7, Some(4), 5), Some((7, 4)));
        assert_eq!(relocate_link(7, Some(5), 5), None);
        assert_eq!(relocate_link(7, None, 5), None);
        for active in [false, true] {
            assert_ne!(compact_target(active), active);
        }
    }

    #[test]
    fn generation_rules_reject_future_stale_and_overflowing_commits() {
        assert!(candidate_generation_valid(7, 6));
        assert!(!candidate_generation_valid(7, 8));
        assert_eq!(committed_generation(7, 7), Ok(8));
        assert_eq!(
            committed_generation(7, 8),
            Err(GenerationError::CandidateNewerThanRoot)
        );
        assert_eq!(
            committed_generation(7, 6),
            Err(GenerationError::StaleCandidate)
        );
        assert_eq!(
            committed_generation(u64::MAX, u64::MAX),
            Err(GenerationError::RootOverflow)
        );
    }

    #[test]
    fn integer_cost_primitives_have_explicit_invalid_inputs() {
        assert_eq!(ceil_div(10, 3), Some(4));
        assert_eq!(ceil_div(10, 0), None);
    }

    #[test]
    fn incremental_and_full_decisions_agree_when_unaffected_rules_stay_valid() {
        for affected in [false, true] {
            assert_eq!(
                incremental_constraint_valid(affected),
                full_constraint_valid(affected, true)
            );
        }
    }
}

pub mod controller;
pub mod filesystem;
pub mod folding;
pub mod history_gc;
pub mod joining;
pub mod mapping;
pub mod migration;
pub mod planner;
pub mod ranking;
pub mod replica;
pub mod sorting;
pub mod writing;

/// Install staged state and return its output together. On failure the caller
/// keeps the current state and receives the original error.
pub fn publish_staged<T, R, E>(current: &mut T, result: Result<(T, R), E>) -> Result<R, E> {
    match result {
        Ok((next, output)) => {
            *current = next;
            Ok(output)
        }
        Err(error) => Err(error),
    }
}

/// A recycled arena can repeat an earlier byte extent. Require the physical
/// generation as well before dereferencing an unpinned handle under the lock.
pub fn same_snapshot(
    generation: u64,
    arena: u32,
    end: u64,
    current_generation: u64,
    current_arena: u32,
    current_end: u64,
) -> bool {
    generation == current_generation && arena == current_arena && end == current_end
}

/// Validate an empty publication without consuming a generation, including
/// when the last representable generation is already in use.
pub fn observe_generation(current: u64, expected: u64) -> Option<u64> {
    if current == expected {
        Some(current)
    } else {
        None
    }
}

/// One FIFO admission decision for a page eligible under the cache policy.
pub enum CacheAction {
    Bypass,
    Evict,
    Admit,
}

#[inline]
pub fn cache_action(
    pages: usize,
    bytes: usize,
    resident: usize,
    used: usize,
    charge: usize,
) -> CacheAction {
    if pages == 0 || charge > bytes {
        CacheAction::Bypass
    } else if resident >= pages || used > bytes - charge {
        CacheAction::Evict
    } else {
        CacheAction::Admit
    }
}

/// Cumulative session events saturate; current occupancy stays exact.
#[inline]
pub fn cache_event(count: u64) -> u64 {
    count.saturating_add(1)
}

#[inline]
pub fn cache_release(used: usize, oldest: usize) -> usize {
    used - oldest
}

#[inline]
pub fn cache_reserve(used: usize, incoming: usize) -> usize {
    used + incoming
}

/// Count the lookup before any fallible page read or routing.
#[inline]
pub fn cache_probe(hits: u64, misses: u64, resident: bool) -> (u64, u64) {
    if resident {
        (cache_event(hits), misses)
    } else {
        (hits, cache_event(misses))
    }
}
