//! Pure replication forecast and order, shared with Aeneas.
pub fn fits(bytes: u64, budget: u64) -> bool {
    bytes <= budget
}
pub fn prefer(score: u64, old: u64, active: bool) -> bool {
    score < old || (score == old && active)
}
pub fn hold(valid: bool, changed: bool, confirmed: bool) -> bool {
    valid && changed && !confirmed
}
pub fn scale(a: u64, b: u64) -> u64 {
    let p = a as u128 * b as u128;
    if p > 18446744073709551615 {
        u64::MAX
    } else {
        p as u64
    }
}
pub fn score(io: u64, sync: u64, recovery: u64, weight: u64) -> u64 {
    io.saturating_add(scale(sync, 4096))
        .saturating_add(scale(recovery, weight))
}

/// One forecast step. Replay counts exclude the base object.
pub struct Parts {
    pub payload: u64,
    pub created: u64,
    pub parts: u64,
    pub retained: u64,
    pub replay: u64,
}
pub fn page(fresh: bool, n: u64, pages: u64, touched: u64) -> Parts {
    let (payload, created) = if fresh {
        (n, pages)
    } else {
        (scale(touched, 4096), touched)
    };
    Parts {
        payload,
        created,
        parts: pages,
        retained: n,
        replay: 0,
    }
}
pub fn log(n: u64, depth: u64, history: u64, span: u64) -> Parts {
    if depth == 0 || depth > 32 {
        base(n)
    } else {
        Parts {
            payload: span,
            created: 1,
            parts: depth.saturating_add(1),
            retained: history.saturating_add(span),
            replay: depth,
        }
    }
}
pub fn base(n: u64) -> Parts {
    Parts {
        payload: n,
        created: 1,
        parts: 1,
        retained: n,
        replay: 0,
    }
}
pub fn patch(n: u64, reset: bool, base_size: u64, delta: u64) -> Parts {
    if reset {
        base(n)
    } else {
        Parts {
            payload: delta,
            created: 1,
            parts: 2,
            retained: base_size.saturating_add(delta),
            replay: 1,
        }
    }
}
pub fn whole(n: u64) -> Parts {
    Parts {
        payload: n,
        created: 0,
        parts: 0,
        retained: n,
        replay: 0,
    }
}
pub fn charge(p: &Parts, whole: bool, n: u64, w: u64) -> (u64, u64, u64, u64) {
    let envelope = if whole {
        32
    } else {
        128u64.saturating_add(scale(p.parts, 128))
    };
    let written = p
        .payload
        .saturating_add(scale(p.created, 16))
        .saturating_add(envelope);
    let traffic = scale(w, written.saturating_add(scale(p.parts, 256)));
    let sync = scale(w, p.created.saturating_add(1));
    let blocks = written.div_ceil(4096).saturating_add(p.created);
    let space = 4096u64.saturating_add(scale(
        w,
        scale(blocks, 4096).saturating_add(scale(p.parts, 256)),
    ));
    let recovery = scale(
        w,
        p.retained
            .saturating_add(envelope)
            .saturating_add(scale(p.parts, 1024)),
    )
    .saturating_add(scale(n, p.replay));
    (traffic, sync, space, recovery)
}

/// Left-to-right reduction. Keep the first minimum unless tied by the incumbent.
pub fn offer<T>(
    best: Option<(T, u64)>,
    x: T,
    score: u64,
    active: bool,
    bytes: u64,
    budget: u64,
) -> Option<(T, u64)> {
    if !fits(bytes, budget) {
        return best;
    }
    if let Some((old, cost)) = best {
        if !prefer(score, cost, active) {
            return Some((old, cost));
        }
    }
    Some((x, score))
}

pub type Bill = (u64, u64, u64, u64);
pub fn accrue(prior: Bill, item: Bill, first: bool) -> Bill {
    (
        prior.0.saturating_add(item.0),
        prior.1.saturating_add(item.1),
        if first { item.2 } else { prior.2 },
        item.3,
    )
}

use crate::folding::{fold, Source, Step};

pub fn smooth(old: Option<u64>, elapsed: u64) -> u64 {
    let sample = if elapsed == 0 { 1 } else { elapsed };
    match old {
        None => sample,
        Some(x) => scale(x, 3).saturating_add(sample).div_ceil(4),
    }
}
pub fn predict(horizon: u64, interval: u64) -> u64 {
    let k = horizon.div_ceil(interval);
    if k == 0 {
        1
    } else if k > 32 {
        32
    } else {
        k
    }
}
pub fn budget(blocks: u64, size: u64, reserve: u64, limit: u64) -> u64 {
    let free = scale(blocks, size);
    if free <= reserve {
        return 0;
    }
    let remaining = free - reserve;
    if remaining < limit {
        remaining
    } else {
        limit
    }
}

/// Count the common prefix of a stream of aligned byte comparisons.
pub fn common<S: Source<Item = bool>>(mut input: S) -> u64 {
    let mut n = 0u64;
    while let Some(true) = input.next_item() {
        n = n.saturating_add(1);
    }
    n
}
pub struct Changed;
impl Step<bool, u64> for Changed {
    fn apply(&self, n: u64, same: bool) -> u64 {
        if same {
            n
        } else {
            n.saturating_add(1)
        }
    }
}
pub fn touched<S: Source<Item = bool>>(input: S) -> u64 {
    fold(input, 0, Changed)
}

pub enum Layout {
    Whole,
    Page,
    Log,
    Differential,
}
pub struct Projection {
    pub layout: Layout,
    pub switch: bool,
    pub n: u64,
    pub w: u64,
    pub touched: u64,
    pub span: u64,
    pub base: u64,
    pub delta: u64,
    pub missing: bool,
    pub later: u64,
}
pub type Running = (Bill, u64, u64, bool);
impl Step<(), Running> for Projection {
    fn apply(&self, state: Running, _: ()) -> Running {
        let (bill, depth, retained, first) = state;
        let fresh = self.switch && first;
        let (p, is_whole) = match self.layout {
            Layout::Whole => (whole(self.n), true),
            Layout::Page => (
                page(fresh, self.n, self.n.div_ceil(4096), self.touched),
                false,
            ),
            Layout::Log => (log(self.n, depth, retained, self.span), false),
            Layout::Differential => (
                patch(
                    self.n,
                    fresh || (first && self.missing),
                    self.base,
                    if first { self.delta } else { self.later },
                ),
                false,
            ),
        };
        (
            accrue(bill, charge(&p, is_whole, self.n, self.w), first),
            p.parts,
            p.retained,
            false,
        )
    }
}
pub fn estimate<S: Source<Item = ()>>(input: S, p: Projection, depth: u64, history: u64) -> Bill {
    let d = if p.switch { 0 } else { depth };
    fold(input, ((0, 0, 0, 0), d, history, true), p).0
}
pub struct Select {
    pub space: u64,
    pub weight: u64,
}
pub type Decision<T> = (Option<(T, u64)>, bool);
impl<T> Step<(T, bool, Bill), Decision<T>> for Select {
    fn apply(&self, acc: Decision<T>, item: (T, bool, Bill)) -> Decision<T> {
        let (unit, active, (io, sync, bytes, recovery)) = item;
        let best = offer(
            acc.0,
            unit,
            score(io, sync, recovery, self.weight),
            active,
            bytes,
            self.space,
        );
        (best, acc.1 || (active && fits(bytes, self.space)))
    }
}
pub fn select<T, S: Source<Item = (T, bool, Bill)>>(input: S, policy: Select) -> Decision<T> {
    fold(input, (None, false), policy)
}
/// Only publish trial control state after the installer reports success.
pub fn finish<T>(old: T, next: T, success: bool) -> T {
    if success {
        next
    } else {
        old
    }
}

/// Zip in forward or reverse slice order, stopping on the first mismatch.
pub fn matched<S: Source<Item = (u8, u8)>>(mut pairs: S) -> usize {
    let mut n = 0;
    while let Some((a, b)) = pairs.next_item() {
        if a != b {
            break;
        }
        n += 1;
    }
    n
}
pub fn equal_len(a: usize, b: usize, matched: usize) -> bool {
    a == b && matched == a
}
/// Reject overlapping prefix and suffix even on malformed adapter input.
pub fn bounds(old: usize, new: usize, left: usize, right: usize) -> Option<(usize, usize)> {
    if right > old || right > new {
        return None;
    }
    let end = new - right;
    if left > old - right || left > end {
        return None;
    }
    Some((left, end))
}
pub fn drift(size: usize, left: usize, end: usize, prev: Option<(usize, usize)>) -> usize {
    let (lo, hi) = match prev {
        None => (left, end),
        Some((a, b)) => (
            if a < left { a } else { left },
            if b > end { b } else { end },
        ),
    };
    if hi < lo {
        return 0;
    }
    let distance = hi - lo;
    if distance > size {
        size
    } else {
        distance
    }
}

pub enum Barrier {
    Stage,
    Slot(usize),
    SyncStage,
    Rename,
    SyncParent,
    Retire,
}
pub trait Publication {
    fn run(&mut self, op: Barrier) -> bool;
}
pub enum Outcome {
    Rejected,
    Uncertain,
    Published,
}
pub fn publish<P: Publication>(p: &mut P, five: bool) -> Outcome {
    use Barrier::*;
    if !p.run(Stage) || !p.run(Slot(0)) || !p.run(Slot(1)) || !p.run(Slot(2)) {
        return Outcome::Rejected;
    }
    if five && (!p.run(Slot(3)) || !p.run(Slot(4))) {
        return Outcome::Rejected;
    }
    if !p.run(SyncStage) || !p.run(Rename) {
        return Outcome::Rejected;
    }
    if !p.run(SyncParent) {
        return Outcome::Uncertain;
    }
    // Cleanup is best-effort after durable publication.
    p.run(Retire);
    Outcome::Published
}

struct Pairs<'a> {
    a: &'a [u8],
    b: &'a [u8],
    reverse: bool,
}

fn peel(bytes: &[u8], reverse: bool) -> (u8, &[u8]) {
    if reverse {
        let i = bytes.len() - 1;
        (bytes[i], &bytes[..i])
    } else {
        (bytes[0], &bytes[1..])
    }
}

impl Source for Pairs<'_> {
    type Item = (u8, u8);
    fn next_item(&mut self) -> Option<Self::Item> {
        if self.a.is_empty() || self.b.is_empty() {
            return None;
        }
        let (x, a) = peel(self.a, self.reverse);
        let (y, b) = peel(self.b, self.reverse);
        self.a = a;
        self.b = b;
        Some((x, y))
    }
}

pub fn edges(a: &[u8], b: &[u8]) -> (usize, usize) {
    let left = matched(Pairs {
        a,
        b,
        reverse: false,
    });
    let right = matched(Pairs {
        a: &a[left..],
        b: &b[left..],
        reverse: true,
    });
    (left, right)
}

struct Pages<'a> {
    old: &'a [u8],
    new: &'a [u8],
}
fn split_page(s: &[u8]) -> (&[u8], &[u8]) {
    let n = if s.len() < 4096 { s.len() } else { 4096 };
    s.split_at(n)
}
impl Source for Pages<'_> {
    type Item = bool;
    fn next_item(&mut self) -> Option<bool> {
        if self.new.is_empty() {
            return None;
        }
        let (a, old) = split_page(self.old);
        let (b, new) = split_page(self.new);
        self.old = old;
        self.new = new;
        let n = matched(Pairs {
            a,
            b,
            reverse: false,
        });
        Some(equal_len(a.len(), b.len(), n))
    }
}
pub fn changed_pages(old: &[u8], new: &[u8]) -> u64 {
    touched(Pages { old, new })
}

/// The replacement keeps both ends of the previous image. Only edits
/// strictly newer than their predecessor may extend the chain.
pub fn replay_window(
    size: usize,
    left: usize,
    right: usize,
    prior: u64,
    origin: u64,
    head: u64,
) -> Option<usize> {
    if origin <= prior || origin > head || right > size {
        return None;
    }
    let end = size - right;
    if left > end {
        None
    } else {
        Some(end)
    }
}

pub fn base_delta(base: &[u8], next: &[u8]) -> Option<(usize, usize)> {
    if base.is_empty() {
        return None;
    }
    let (l, r) = edges(base, next);
    Some((base.len(), next.len() - r - l))
}

pub trait SlotFile: crate::writing::Sink {
    fn sync(&mut self) -> bool;
}
pub fn write_slot<F: SlotFile>(f: &mut F, name: &[u8], payload: &[u8], trailer: &[u8]) -> bool {
    crate::writing::complete(f, name)
        && crate::writing::complete(f, payload)
        && crate::writing::complete(f, trailer)
        && f.sync()
}

pub struct Newest;
impl<T> Step<(u64, T), Option<(u64, T)>> for Newest {
    fn apply(&self, prev: Option<(u64, T)>, next: (u64, T)) -> Option<(u64, T)> {
        if let Some((number, _)) = prev {
            if number >= next.0 {
                return prev;
            }
        }
        Some(next)
    }
}
/// The directory adapter checks canonical names, policy and uniqueness.
pub fn newest<T, S: Source<Item = (u64, T)>>(entries: S) -> Option<(u64, T)> {
    fold(entries, None, Newest)
}

/// A failed exclusive create cannot advance to a write or sync.
pub trait PrivateSlot: SlotFile {
    fn create(&mut self) -> bool;
}
pub fn stage_slot<F: PrivateSlot>(f: &mut F, name: &[u8], payload: &[u8], trailer: &[u8]) -> bool {
    f.create() && write_slot(f, name, payload, trailer)
}

/// Directory adapters supply results of OS type checks and canonical parsing.
pub enum EntryKind {
    Skip,
    Reject,
    Admit,
}
pub fn classify(
    lock: bool,
    staging: bool,
    directory: bool,
    canonical: bool,
    same_width: bool,
    unique: bool,
) -> EntryKind {
    if lock || staging {
        EntryKind::Skip
    } else if directory && canonical && same_width && unique {
        EntryKind::Admit
    } else {
        EntryKind::Reject
    }
}

/// Missing copies occupy their original slots in the denominator.
fn agrees(slot: &Option<Vec<u8>>, candidate: &[u8]) -> bool {
    match slot {
        None => false,
        Some(other) => {
            let n = matched(Pairs {
                a: candidate,
                b: other,
                reverse: false,
            });
            equal_len(candidate.len(), other.len(), n)
        }
    }
}
fn votes(slots: &[Option<Vec<u8>>], candidate: &[u8]) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < slots.len() {
        if agrees(&slots[i], candidate) {
            count += 1;
        }
        i += 1;
    }
    count
}
pub fn majority(slots: &[Option<Vec<u8>>], five: bool) -> Option<usize> {
    let width = if five { 5 } else { 3 };
    if slots.len() != width {
        return None;
    }
    let mut i = 0;
    while i < width {
        if let Some(candidate) = &slots[i] {
            if votes(slots, candidate) > width / 2 {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

/// Private replay buffer. A rejected replay is discarded by the caller.
pub trait ReplayBuffer<B> {
    fn size(&self) -> usize;
    fn replace(&mut self, left: usize, end: usize, body: B) -> bool;
}

pub fn replay_edits<B, S: Source<Item = (usize, usize, u64, B)>, V: ReplayBuffer<B>>(
    mut edits: S,
    image: &mut V,
    mut prior: u64,
    head: u64,
) -> bool {
    while let Some((left, right, origin, body)) = edits.next_item() {
        let Some(end) = replay_window(image.size(), left, right, prior, origin, head) else {
            return false;
        };
        if !image.replace(left, end, body) {
            return false;
        }
        prior = origin;
    }
    true
}

/// The first part is the base. A differential has at most one edit.
pub fn replay_count(parts: usize, differential: bool) -> bool {
    parts != 0 && parts <= if differential { 2 } else { 33 }
}

pub fn valid_origin(origin: u64, head: u64) -> bool {
    origin != 0 && origin <= head
}

/// Match the entire frame tag before exposing the borrowed payload.
pub fn strip_frame<'a>(bytes: &'a [u8], tag: &[u8], length: usize) -> Option<&'a [u8]> {
    let n = matched(Pairs {
        a: tag,
        b: bytes,
        reverse: false,
    });
    if n != tag.len() {
        return None;
    }
    let body = &bytes[n..];
    if body.len() != length {
        return None;
    }
    Some(body)
}

/// Fixed-width little-endian origin and logical part index.
pub fn frame_tag(origin: u64, index: usize) -> [u8; 16] {
    let index = index as u64;
    [
        origin as u8,
        (origin >> 8) as u8,
        (origin >> 16) as u8,
        (origin >> 24) as u8,
        (origin >> 32) as u8,
        (origin >> 40) as u8,
        (origin >> 48) as u8,
        (origin >> 56) as u8,
        index as u8,
        (index >> 8) as u8,
        (index >> 16) as u8,
        (index >> 24) as u8,
        (index >> 32) as u8,
        (index >> 40) as u8,
        (index >> 48) as u8,
        (index >> 56) as u8,
    ]
}

/// The on-disk envelope includes two little-endian u64 fields.
pub fn frame_len(payload: usize) -> Option<usize> {
    payload.checked_add(16)
}

/// A complete page or replay base must not retain any previous bytes.
pub fn valid_base(left: usize, right: usize) -> bool {
    left == 0 && right == 0
}

/// Avoid rounding up by adding to a possibly maximal image size.
pub fn valid_page_count(total: usize, count: usize) -> bool {
    if total == 0 {
        return count == 0;
    }
    count != 0 && count - 1 == (total - 1) / 4096
}

/// Reject out-of-range indices without forming an unchecked byte offset.
pub fn valid_page_len(total: usize, index: usize, length: usize) -> bool {
    let full = total / 4096;
    if index < full {
        return length == 4096;
    }
    let tail = total % 4096;
    index == full && tail != 0 && length == tail
}

pub fn final_len(actual: usize, expected: usize) -> bool {
    actual == expected
}

fn size_agrees(slot: &Option<u64>, candidate: u64) -> bool {
    matches!(slot, Some(n) if *n == candidate)
}

fn size_votes(slots: &[Option<u64>], candidate: u64) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < slots.len() {
        if size_agrees(&slots[i], candidate) {
            count += 1;
        }
        i += 1;
    }
    count
}

/// Missing metadata retains its place in the configured quorum.
pub fn majority_size(slots: &[Option<u64>], five: bool) -> Option<u64> {
    let width = if five { 5 } else { 3 };
    if slots.len() != width {
        return None;
    }
    let mut i = 0;
    while i < width {
        if let Some(candidate) = &slots[i] {
            if size_votes(slots, *candidate) > width / 2 {
                return Some(*candidate);
            }
        }
        i += 1;
    }
    None
}

pub trait Checksum {
    fn digest(&self, content: &[u8]) -> u32;
}

pub fn trailer(sum: u32) -> [u8; 4] {
    [
        sum as u8,
        (sum >> 8) as u8,
        (sum >> 16) as u8,
        (sum >> 24) as u8,
    ]
}

/// Verify the checksum over the entire tagged content before returning its body.
pub fn open_envelope<'a, C: Checksum>(
    bytes: &'a [u8],
    name: &[u8],
    checksum: &C,
) -> Option<&'a [u8]> {
    if bytes.len() < 4 {
        return None;
    }
    let end = bytes.len() - 4;
    let content = &bytes[..end];
    let expected = trailer(checksum.digest(content));
    if strip_frame(&bytes[end..], &expected, 0).is_none() {
        return None;
    }
    if end < name.len() {
        return None;
    }
    strip_frame(content, name, end - name.len())
}

/// Reproduce the writer's two checksum inputs, even on short content.
pub fn checksum_parts(content: &[u8], header: usize) -> (&[u8], &[u8]) {
    let at = if header > content.len() {
        content.len()
    } else {
        header
    };
    content.split_at(at)
}

pub trait PairChecksum {
    fn pair(&self, header: &[u8], body: &[u8]) -> u32;
}

pub fn seal_trailer<C: PairChecksum>(checksum: &C, header: &[u8], body: &[u8]) -> [u8; 4] {
    trailer(checksum.pair(header, body))
}

struct SplitDigest<C> {
    checksum: C,
    header: usize,
}

impl<C: PairChecksum> Checksum for SplitDigest<C> {
    fn digest(&self, content: &[u8]) -> u32 {
        let (header, body) = checksum_parts(content, self.header);
        self.checksum.pair(header, body)
    }
}

pub fn open_sealed<'a, C: PairChecksum>(
    checksum: C,
    bytes: &'a [u8],
    header: &[u8],
) -> Option<&'a [u8]> {
    let split = SplitDigest {
        checksum,
        header: header.len(),
    };
    open_envelope(bytes, header, &split)
}

/// The file adapter stages one literal block or returns the original I/O error.
pub trait PageSink<E> {
    fn emit(&mut self, block: &[u8]) -> Result<(), E>;
}

/// Emit the entire image in order, stopping at the first failed block.
pub fn emit_pages<E, S: PageSink<E>>(sink: &mut S, mut bytes: &[u8]) -> Result<(), E> {
    while !bytes.is_empty() {
        let (page, rest) = split_page(bytes);
        if let Err(error) = sink.emit(page) {
            return Err(error);
        }
        bytes = rest;
    }
    Ok(())
}

/// One destination per slot. A failed link leaves no new destination.
pub trait UnitSink<E> {
    fn link(&mut self, slot: usize) -> bool;
    fn matches(&mut self, slot: usize) -> bool;
    fn remove(&mut self, slot: usize) -> Result<(), E>;
    fn write_sync(&mut self, slot: usize) -> Result<(), E>;
}

pub fn emit_unit<E, S: UnitSink<E>>(sink: &mut S, slot: usize) -> Result<(), E> {
    if sink.link(slot) {
        if sink.matches(slot) {
            return Ok(());
        }
        if let Err(error) = sink.remove(slot) {
            return Err(error);
        }
    }
    sink.write_sync(slot)
}

/// Complete the whole configured width before the caller records the part.
pub fn emit_slots<E, S: UnitSink<E>>(sink: &mut S, five: bool) -> Result<(), E> {
    let width = if five { 5 } else { 3 };
    let mut slot = 0;
    while slot < width {
        if let Err(error) = emit_unit(sink, slot) {
            return Err(error);
        }
        slot += 1;
    }
    Ok(())
}

/// One retained or newly computed edit. Literal bases use zero boundaries.
pub trait EditSink<B, E> {
    fn emit(&mut self, left: usize, right: usize, body: B) -> Result<(), E>;
}

/// Record edits in source order, without pulling another item after failure.
pub fn emit_edits<B, E, S: Source<Item = (usize, usize, B)>, T: EditSink<B, E>>(
    mut edits: S,
    sink: &mut T,
) -> Result<(), E> {
    while let Some((left, right, body)) = edits.next_item() {
        if let Err(error) = sink.emit(left, right, body) {
            return Err(error);
        }
    }
    Ok(())
}

/// Reuse requires the whole positional edit, including both splice bounds.
pub fn reuse_edit(
    prior: Option<(&[u8], usize, usize)>,
    body: &[u8],
    left: usize,
    right: usize,
) -> bool {
    match prior {
        Some((old, l, r)) if l == left && r == right => {
            let n = matched(Pairs {
                a: old,
                b: body,
                reverse: false,
            });
            equal_len(old.len(), body.len(), n)
        }
        _ => false,
    }
}

/// The replica reader must be able to buffer the name, payload and CRC trailer together.
pub fn fits_envelope(header: usize, body: usize, limit: usize) -> bool {
    match header.checked_add(body) {
        Some(content) => match content.checked_add(4) {
            Some(total) => total <= limit,
            None => false,
        },
        None => false,
    }
}

/// A directory error invalidates any candidate found before it.
pub fn try_newest<T, E, S>(mut entries: S) -> Result<Option<(u64, T)>, E>
where
    S: Source<Item = Result<Option<(u64, T)>, E>>,
{
    let mut best = None;
    while let Some(event) = entries.next_item() {
        match event {
            Ok(Some(entry)) => best = Newest.apply(best, entry),
            Ok(None) => (),
            Err(error) => return Err(error),
        }
    }
    Ok(best)
}

/// True exactly on the first insertion of a generation number.
pub trait SeenNumbers {
    fn insert_number(&mut self, number: u64) -> bool;
}

pub type DirectoryRecord<T> = (u64, (bool, T));

/// The outer None rejects the scan. Some(None) skips a private entry.
pub fn directory_step<T, S: SeenNumbers>(
    seen: &mut S,
    policy: Option<bool>,
    lock: bool,
    staging: bool,
    directory: bool,
    parsed: Option<DirectoryRecord<T>>,
) -> (Option<bool>, Option<Option<DirectoryRecord<T>>>) {
    if lock || staging {
        return (policy, Some(None));
    }
    if !directory {
        return (policy, None);
    }
    match parsed {
        None => (policy, None),
        Some((number, (five, unit))) => {
            let same = match policy {
                None => true,
                Some(old) => old == five,
            };
            let unique = seen.insert_number(number);
            match classify(false, false, true, true, same, unique) {
                EntryKind::Admit => (Some(five), Some(Some((number, (five, unit))))),
                _ => (policy, None),
            }
        }
    }
}

pub struct DecimalDigit;
impl Step<u8, Option<u64>> for DecimalDigit {
    fn apply(&self, acc: Option<u64>, byte: u8) -> Option<u64> {
        if byte < b'0' || byte > b'9' {
            return None;
        }
        match acc {
            None => None,
            Some(n) => match n.checked_mul(10) {
                None => None,
                Some(base) => base.checked_add((byte - b'0') as u64),
            },
        }
    }
}

/// The caller supplies the byte length of the same finite input.
pub fn generation_number<S: Source<Item = u8>>(digits: S, length: usize) -> Option<u64> {
    if length != 20 {
        return None;
    }
    match fold(digits, Some(0), DecimalDigit) {
        Some(0) => None,
        other => other,
    }
}

/// One right-to-left digit of the fixed-width generation field, including zero padding.
pub fn generation_digit(number: u64) -> (u64, u8) {
    (number / 10, b'0' + (number % 10) as u8)
}

pub enum Reply {
    Acknowledged,
    Rejected,
    Lost,
}

pub trait Perform {
    fn perform(&mut self, op: Barrier) -> Reply;
}

pub enum Latch {
    Clear,
    Uncertain,
    Failed,
}

pub struct Latched<P> {
    pub inner: P,
    pub state: Latch,
}

impl<P: Perform> Publication for Latched<P> {
    fn run(&mut self, op: Barrier) -> bool {
        if !matches!(self.state, Latch::Clear) {
            return false;
        }
        let rename = matches!(op, Barrier::Rename);
        match self.inner.perform(op) {
            Reply::Acknowledged => true,
            Reply::Lost if rename => {
                // The next barrier fails without issuing a parent sync.
                self.state = Latch::Uncertain;
                true
            }
            _ => {
                self.state = Latch::Failed;
                false
            }
        }
    }
}

/// The Linux adapter supplies identities from successful stat calls.
pub fn same_object(held: (u64, u64), named: (u64, u64)) -> bool {
    held.0 == named.0 && held.1 == named.1
}

pub fn stage_permissions(device: u64, parent: u64, uid: u32, owner: u32, mode: u32) -> bool {
    device == parent && uid == owner && mode % 0o1000 == 0o700
}

pub fn stable_permissions(uid: u32, mode: u32, later_uid: u32, later_mode: u32) -> bool {
    uid == later_uid && mode == later_mode
}

/// Only the two navigation entries are skipped, even for non-UTF-8 names.
pub fn navigation_entry(name: &[u8]) -> bool {
    match name.len() {
        1 => name[0] == b'.',
        2 => name[0] == b'.' && name[1] == b'.',
        _ => false,
    }
}

/// None means success. On error the flag records SaveOutcomeUnknown.
pub fn classify_reply(error: Option<bool>) -> Reply {
    match error {
        None => Reply::Acknowledged,
        Some(true) => Reply::Lost,
        Some(false) => Reply::Rejected,
    }
}

/// An uncertain rename may not have updated the inner handle yet.
pub fn finish_failed(failed: bool, state: Latch) -> bool {
    failed || matches!(state, Latch::Uncertain)
}

pub fn handle_open(failed: bool) -> bool {
    !failed
}

/// Preserve the barrier's decision independently of the public error payload.
#[derive(Debug)]
pub enum BarrierError<E> {
    Ordinary(E),
    Lost(E),
}

pub fn decode_failure<E>(failure: Option<BarrierError<E>>) -> (Reply, Option<E>) {
    match failure {
        None => (classify_reply(None), None),
        Some(BarrierError::Ordinary(e)) => (classify_reply(Some(false)), Some(e)),
        Some(BarrierError::Lost(e)) => (classify_reply(Some(true)), Some(e)),
    }
}

/// The rename syscall itself is distinct from its fallible preflight.
pub enum FailureSite {
    Stage,
    Slot,
    SyncStage,
    Preflight,
    Rename,
    VerifyParent,
    SyncParent,
    Retire,
}

/// Ordinary retirement errors occur *after* publication.
pub fn failure_at<E>(site: FailureSite, cause: E) -> BarrierError<E> {
    use FailureSite::*;
    match site {
        Rename | VerifyParent | SyncParent => BarrierError::Lost(cause),
        Stage | Slot | SyncStage | Preflight | Retire => BarrierError::Ordinary(cause),
    }
}

/// Only Accepted authorizes loading the selected generation.
pub enum OpenDecision<T> {
    Missing,
    Stale(u64),
    Accepted(u64, T),
}

pub fn check_generation<T>(minimum: u64, selected: Option<(u64, T)>) -> OpenDecision<T> {
    match selected {
        None => OpenDecision::Missing,
        Some((number, value)) => {
            if valid_origin(minimum, number) {
                OpenDecision::Accepted(number, value)
            } else {
                OpenDecision::Stale(number)
            }
        }
    }
}

/// Only ordinary updates of an existing, matching layout may consult prior parts.
pub fn use_prior(fresh: bool, generation: u64, same_unit: bool) -> bool {
    !fresh && generation > 0 && same_unit
}

/// Update a trusted generation interval for one ordered publication attempt.
/// Some(n) must be the current acknowledged head, never a replayed receipt.
/// None covers at most one possible advance. Do not omit unconfirmed attempts.
pub fn receipt_window(window: (u64, u64), acknowledged: Option<u64>) -> (u64, u64) {
    match acknowledged {
        Some(head) => (head, head),
        None => (window.0, window.1.saturating_add(1)),
    }
}

/// Validate a receipt tag before consuming its payload or allocating a slot.
pub fn receipt_tag(tag: u8, tail: usize, full: bool) -> Option<u8> {
    if tag == 255 && tail == 0 {
        return Some(tag);
    }
    if full {
        return None;
    }
    if tag == 0 || (tag == 1 && tail >= 8) {
        Some(tag)
    } else {
        None
    }
}

/// Split a generation into its low byte and remaining higher bytes.
pub fn receipt_split(n: u64) -> (u8, u64) {
    ((n % 256) as u8, n / 256)
}

/// Prepend a low byte to at most seven decoded higher bytes.
pub fn receipt_prepend(byte: u8, higher: u64) -> Option<u64> {
    if higher > u64::MAX / 256 {
        None
    } else {
        Some(higher * 256 + byte as u64)
    }
}

/// Supply the next tag and number of bytes after it, read one little-endian
/// word, and append decoded slots. A failed append aborts the entire decode.
pub trait ReceiptCursor {
    fn next_tag(&mut self) -> Option<(u8, usize)>;
    fn word(&mut self) -> Option<u64>;
    fn push_slot(&mut self, slot: Option<u64>) -> bool;
}

/// Decode the receipt body after its version header. Discard output on failure.
pub fn receipt_body<C: ReceiptCursor>(cursor: &mut C, mut budget: usize) -> bool {
    loop {
        let Some((byte, tail)) = cursor.next_tag() else {
            return false;
        };
        let slot = match receipt_tag(byte, tail, budget == 0) {
            Some(255) => return true,
            Some(0) => None,
            Some(1) => match cursor.word() {
                Some(word) => Some(word),
                None => return false,
            },
            _ => return false,
        };
        if !cursor.push_slot(slot) {
            return false;
        }
        budget -= 1;
    }
}

/// Consume exactly the binary receipt magic and version.
pub fn receipt_header(input: &[u8]) -> Option<&[u8]> {
    if input.len() >= 2 && input[0] == b'R' && input[1] == 1 {
        Some(&input[2..])
    } else {
        None
    }
}

/// Consume one tag and report the exact length of the returned suffix.
pub fn receipt_next(input: &[u8]) -> Option<(u8, usize, &[u8])> {
    if input.is_empty() {
        None
    } else {
        let tail = &input[1..];
        Some((input[0], tail.len(), tail))
    }
}

/// Read exactly eight little-endian bytes without consuming the next tag.
pub fn receipt_word(input: &[u8]) -> Option<(u64, &[u8])> {
    if input.len() < 8 {
        return None;
    }
    let mut i = 8;
    let mut value = 0;
    while i > 0 {
        i -= 1;
        value = match receipt_prepend(input[i], value) {
            Some(n) => n,
            None => return None,
        };
    }
    Some((value, &input[8..]))
}

/// A failed reservation leaves the decoded prefix intact.
pub fn receipt_append(out: &mut Vec<Option<u64>>, slot: Option<u64>, reserved: bool) -> bool {
    if reserved {
        out.push(slot);
    }
    reserved
}

/// Never deliver a partial prefix on rejection.
pub fn receipt_output(accepted: bool, out: Vec<Option<u64>>) -> Option<Vec<Option<u64>>> {
    if accepted {
        Some(out)
    } else {
        None
    }
}

/// Consume the reservation result, retaining the original error for the caller.
pub fn receipt_reserved<E>(
    out: &mut Vec<Option<u64>>,
    slot: Option<u64>,
    reservation: Result<(), E>,
) -> (bool, Option<E>) {
    match reservation {
        Ok(()) => (receipt_append(out, slot, true), None),
        Err(error) => (receipt_append(out, slot, false), Some(error)),
    }
}

fn write_receipt_word(out: &mut Vec<u8>, mut value: u64) {
    let mut remaining = 8usize;
    while remaining > 0 {
        let (byte, higher) = receipt_split(value);
        out.push(byte);
        value = higher;
        remaining -= 1;
    }
}

/// Emit a complete version-one receipt stream in slot order.
pub fn encode_receipts(mut slots: &[Option<u64>]) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(b'R');
    out.push(1);
    while !slots.is_empty() {
        let slot = slots[0];
        match slot {
            None => out.push(0),
            Some(value) => {
                out.push(1);
                write_receipt_word(&mut out, value);
            }
        }
        slots = &slots[1..];
    }
    out.push(255);
    out
}

fn receipt_fits(mut slots: &[Option<u64>], mut budget: usize) -> bool {
    while !slots.is_empty() {
        let slot = slots[0];
        let width = match slot {
            None => 1,
            Some(_) => 9,
        };
        if budget < width {
            return false;
        }
        budget -= width;
        slots = &slots[1..];
    }
    // Two header bytes and the terminator.
    budget >= 3
}

/// Reject oversized receipts before allocating the output.
pub fn encode_receipts_bounded(slots: &[Option<u64>], budget: usize) -> Option<Vec<u8>> {
    if receipt_fits(slots, budget) {
        Some(encode_receipts(slots))
    } else {
        None
    }
}

/// Validate the checkpoint and every publication attempt before store access.
pub fn replay_receipts(initial: u64, mut receipts: &[Option<u64>]) -> Option<(u64, u64)> {
    if initial == 0 {
        return None;
    }
    let mut window = (initial, initial);
    while !receipts.is_empty() {
        let receipt = receipts[0];
        if let Some(head) = receipt {
            if head <= window.0 || head > window.1.saturating_add(1) {
                return None;
            }
        }
        window = receipt_window(window, receipt);
        receipts = &receipts[1..];
    }
    Some(window)
}
