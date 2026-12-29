//! Pure decisions shared with the history worker and Aeneas.
//! Strategy slots are watermark, recount and trace, in that order.
use crate::replica::{prefer, scale};

pub fn cost(unit: u64, files: u64, incumbent: bool) -> u64 {
    scale(unit, files).saturating_add(if incumbent { 0 } else { 20 })
}

/// 0 = defer, 1 = trace only, 2 = unrestricted.
pub fn gate(eligible: u64, gaps: u64, pins: u64, files: u64) -> u64 {
    if eligible > 0 {
        2
    } else if gaps > 0 && pins > 0 && files > 0 {
        1
    } else {
        0
    }
}

/// Ties retain the incumbent, then prefer the earlier slot.
pub fn winner(active: u64, w: u64, r: u64, m: u64) -> u64 {
    if prefer(r, w, active == 1) {
        if prefer(m, r, active == 2) {
            2
        } else {
            1
        }
    } else if prefer(m, w, active == 2) {
        2
    } else {
        0
    }
}

/// 0 = eager, 1 = keep two generations, 2 = incremental.
pub fn policy(files: u64, bytes: u64, budget: u64, growth: u64, eligible: u64) -> u64 {
    if files > budget || bytes >= 67108864 {
        2
    } else if growth >= 4 && eligible > 2 {
        1
    } else {
        0
    }
}

pub fn budget(n: u64, removed: u64, elapsed_ns: u64) -> u64 {
    if elapsed_ns > 10000000 {
        if n < 2 {
            1
        } else {
            n / 2
        }
    } else if removed >= n && elapsed_ns < 5000000 {
        if n >= 128 {
            256
        } else {
            n + n
        }
    } else {
        n
    }
}

pub fn backoff(ms: u64, cap: u64) -> u64 {
    let doubled = ms.saturating_add(ms);
    if doubled > cap {
        cap
    } else {
        doubled
    }
}

pub fn delay(
    ms: u64,
    removed: u64,
    elapsed_ns: u64,
    eligible: u64,
    bytes: u64,
    growth: u64,
) -> u64 {
    if removed == 0 || elapsed_ns > 10000000 {
        backoff(ms, 30000)
    } else if eligible > removed || bytes >= 67108864 || growth >= 4 {
        250
    } else {
        2000
    }
}

fn clip(x: u128) -> u64 {
    if x > 18446744073709551615 {
        u64::MAX
    } else {
        x as u64
    }
}

/// Duration is sampled once. Divide before clipping the microsecond reading.
pub fn elapsed(ns: u128) -> (u64, u64) {
    (clip(ns), clip(ns / 1000))
}

pub fn per_file(micros: u64, files: u64) -> u64 {
    if files == 0 {
        micros
    } else {
        micros.div_ceil(files)
    }
}

pub fn smooth(old: Option<u64>, unit: u64) -> u64 {
    match old {
        None => unit,
        Some(x) => scale(x, 3).saturating_add(unit) / 4,
    }
}

/// One independent cell of the three-strategy predictor.
pub fn observe(old: Option<u64>, sampled: bool, micros: u64, files: u64) -> Option<u64> {
    if sampled {
        Some(smooth(old, per_file(micros, files)))
    } else {
        old
    }
}

pub fn estimate(old: Option<u64>, slot: u64) -> u64 {
    match old {
        Some(v) => v,
        None => {
            if slot == 0 {
                10
            } else if slot == 1 {
                15
            } else {
                40
            }
        }
    }
}

/// Used for both post-sweep inventory and growth over that baseline.
pub fn difference(now: u64, previous: u64) -> u64 {
    if now > previous {
        now - previous
    } else {
        0
    }
}

/// Stop before the next candidate. A soft time limit allows one removal.
pub fn stop(removed: u64, budget: u64, adaptive: bool, elapsed_ns: u128) -> bool {
    removed >= budget || (adaptive && removed > 0 && elapsed_ns >= 10_000_000)
}

/// Staging files have no committed generation. Only unpublished future
/// deltas with no pins may bypass the retention cutoff.
pub fn removable(
    generation: Option<u64>,
    protected: bool,
    cutoff: u64,
    current: u64,
    no_pins: bool,
) -> bool {
    if protected {
        return false;
    }
    match generation {
        None => true,
        Some(g) => g < cutoff || (no_pins && g >= current),
    }
}

pub fn account(removed: u64, bytes: u64, size: u64, success: bool) -> (u64, u64) {
    if success {
        (removed.saturating_add(1), bytes.saturating_add(size))
    } else {
        (removed, bytes)
    }
}

/// Each published link is a single generation step, except that switching
/// arenas may publish two consecutive anchors for the same manifest.
pub fn link_valid(
    generation: u64,
    stop: u64,
    previous: u64,
    source: u32,
    arena: u32,
    address: u64,
    end: u64,
) -> bool {
    if source > 1 || previous < stop || previous >= generation {
        return false;
    }
    let distance = generation - previous;
    if source == arena {
        distance == 1 && address < end
    } else {
        distance <= 2
    }
}

/// Fold one lock observation. Only an exclusive acquisition proves a pin
/// stale. A failed probe must abort discovery rather than report no readers.
pub fn pin_probe<E>(
    previous: Option<u64>,
    generation: u64,
    exclusive: Result<bool, E>,
) -> Result<(bool, Option<u64>), E> {
    match exclusive {
        Err(e) => Err(e),
        Ok(true) => Ok((false, previous)),
        Ok(false) => {
            let oldest = match previous {
                Some(x) if x < generation => x,
                _ => generation,
            };
            Ok((true, Some(oldest)))
        }
    }
}

/// History IDs use unpadded decimal, including zero. Supply the length and
/// first byte of the same input (the first byte is ignored for empty input).
pub fn history_number<S: crate::folding::Source<Item = u8>>(
    digits: S,
    length: usize,
    first: u8,
) -> Option<u64> {
    if length == 0 || length > 20 || (length != 1 && first == b'0') {
        return None;
    }
    crate::folding::fold(digits, Some(0), crate::replica::DecimalDigit)
}

struct PinFences<'a> {
    pins: &'a [u64],
    generation: u64,
}

impl crate::Fences for PinFences<'_> {
    fn at_or_before(&self, slot: usize) -> bool {
        self.pins[slot - 1] <= self.generation
    }
}

/// Count sorted live roots at or before this delta. Virtual slot zero
/// means no references. A valid u64 slice has room for the extra slot.
pub fn pin_count(pins: &[u64], generation: u64) -> usize {
    crate::child_index(&PinFences { pins, generation }, pins.len() + 1)
}

/// Compute protection only for a visited delta, after the sweep budget check.
pub fn pin_live(pins: &[u64], generation: u64) -> bool {
    pin_count(pins, generation) != 0
}

/// Staging files have no generation and never probe the sorted pin slice.
pub fn pin_removable(generation: Option<u64>, pins: &[u64], cutoff: u64, current: u64) -> bool {
    let live = match generation {
        Some(g) => pin_live(pins, g),
        None => false,
    };
    removable(generation, live, cutoff, current, pins.is_empty())
}

/// Streaming totals (files, logical bytes, eligible files, covered generations).
/// A missing generation denotes staging. The caller reads each length once.
pub fn sample_file(
    totals: (u64, u64, u64, u64),
    generation: Option<u64>,
    size: u64,
    oldest: u64,
    current: u64,
    empty: bool,
) -> (u64, u64, u64, u64) {
    let (files, bytes, eligible, covered) = totals;
    let (eligible, covered) = match generation {
        Some(g) if !empty && g >= oldest => {
            if g < current {
                (eligible, covered.saturating_add(1))
            } else {
                (eligible, covered)
            }
        }
        _ => (eligible.saturating_add(1), covered),
    };
    (
        files.saturating_add(1),
        bytes.saturating_add(size),
        eligible,
        covered,
    )
}

pub fn sample_gaps(current: u64, oldest: u64, covered: u64) -> u64 {
    difference(difference(current, oldest), covered)
}

/// Stale names may come from abandoned generations. Only a live subscription
/// beyond the durable state invalidates the observation.
pub fn valid_pin(live: bool, generation: u64, current: u64) -> bool {
    !live || generation <= current
}

/// Publish a complete maintenance tick only after all fallible work succeeds.
/// A failed sweep may have unlinked files, but it cannot publish partial feedback.
pub fn publish<T, E>(current: &mut T, candidate: Result<T, E>) -> Result<(), E> {
    match candidate {
        Ok(next) => {
            *current = next;
            Ok(())
        }
        Err(error) => Err(error),
    }
}

/// Raise short retry intervals up to two seconds, without shortening an
/// existing idle interval. Keep the same upper bound as normal scheduling.
pub fn busy_delay(ms: u64) -> u64 {
    if ms >= 30000 {
        30000
    } else if ms >= 2000 {
        ms
    } else {
        backoff(if ms < 250 { 250 } else { ms }, 2000)
    }
}

/// Update (remaining files, delay in ms, deletion budget) after a successful
/// tick. Sample fields are (files, eligible files, logical bytes).
pub fn feedback(
    state: (u64, u64, u64),
    sample: (u64, u64, u64),
    removed: u64,
    elapsed_ns: u64,
    measured: bool,
) -> (u64, u64, u64) {
    let (previous, ms, allowance) = state;
    let (files, eligible, bytes) = sample;
    let growth = difference(files, previous);
    let remaining = difference(files, removed);
    let wait = delay(ms, removed, elapsed_ns, eligible, bytes, growth);
    let next = if measured {
        budget(allowance, removed, elapsed_ns)
    } else {
        allowance
    };
    (remaining, wait, next)
}

/// Refresh only the sampled mode. No plan leaves the whole array unchanged.
pub fn observe_all(
    mut costs: [Option<u64>; 3],
    measured: Option<u64>,
    micros: u64,
    files: u64,
) -> [Option<u64>; 3] {
    if let Some(i) = measured {
        if i < 3 {
            let index = i as usize;
            costs[index] = observe(costs[index], true, micros, files);
        }
    }
    costs
}

/// Typed boundary between GC policy and the optimizer's numeric cost slots.
pub enum Mode {
    Watermark,
    ReferenceCounting,
    MarkAndSweep,
}

pub fn slot(mode: Mode) -> u64 {
    match mode {
        Mode::Watermark => 0,
        Mode::ReferenceCounting => 1,
        Mode::MarkAndSweep => 2,
    }
}

/// Called only after the zero gate has deferred the tick.
pub fn select_mode(active: Mode, gate: u64, scores: [u64; 3]) -> (Mode, bool) {
    let incumbent = slot(active);
    let best = if gate == 1 {
        Mode::MarkAndSweep
    } else {
        match winner(incumbent, scores[0], scores[1], scores[2]) {
            0 => Mode::Watermark,
            1 => Mode::ReferenceCounting,
            _ => Mode::MarkAndSweep,
        }
    };
    (best, gate == 2 || incumbent == 2)
}

/// Price all modes from the same immutable observation and incumbent.
#[inline]
pub fn scores(costs: &[Option<u64>; 3], files: u64, active: Mode) -> [u64; 3] {
    let incumbent = slot(active);
    [
        cost(estimate(costs[0], 0), files, incumbent == 0),
        cost(estimate(costs[1], 1), files, incumbent == 1),
        cost(estimate(costs[2], 2), files, incumbent == 2),
    ]
}

/// Retention is independent of the history protection strategy.
pub enum Retention {
    Eager,
    KeepRecent(u64),
    Incremental(u64),
}

pub fn retention(files: u64, bytes: u64, budget: u64, growth: u64, eligible: u64) -> Retention {
    match policy(files, bytes, budget, growth, eligible) {
        0 => Retention::Eager,
        1 => Retention::KeepRecent(2),
        _ => Retention::Incremental(budget),
    }
}

/// Exclusive generation cutoff, successful unlink budget, oldest-first flag.
pub fn limits(policy: Retention, current: u64) -> (u64, u64, bool) {
    match policy {
        Retention::Eager => (current, u64::MAX, false),
        Retention::KeepRecent(n) => (difference(current, n), u64::MAX, false),
        Retention::Incremental(n) => (current, n, true),
    }
}

/// Offset from the minimum generation, split into byte and bit positions.
pub fn bitmap_position(base: u64, generation: u64) -> (u64, u64) {
    let offset = difference(generation, base);
    (offset / 8, offset % 8)
}

/// Return the updated byte and whether this position was previously clear.
pub fn mark_byte(byte: u8, bit: u64) -> (u8, bool) {
    let mask = 1u8 << (bit % 8);
    (byte | mask, byte & mask == 0)
}

/// Membership in the ascending list of generations marked by a reverse walk.
pub fn marked(marks: &[u64], generation: u64) -> bool {
    let end = pin_count(marks, generation);
    end != 0 && marks[end - 1] == generation
}

/// A validated predecessor is either one or two generations earlier.
pub fn mark_gap(upper: u64, lower: u64) -> Option<u64> {
    if lower < upper && upper - lower == 2 {
        Some(upper - 1)
    } else {
        None
    }
}

/// Encode descending generation IDs as ascending in-memory search keys.
#[inline]
pub fn gap_key(generation: u64) -> u64 {
    u64::MAX - generation
}

/// A completed trace covers the half-open interval except for bridge gaps.
pub fn trace_contains(stop: u64, current: u64, gaps: &[u64], generation: u64) -> bool {
    stop <= generation && generation < current && !marked(gaps, gap_key(generation))
}

/// Reject a trace missing any active root except the current generation.
pub fn trace_accepts(stop: u64, current: u64, gaps: &[u64], pins: &[u64]) -> bool {
    let mut i = 0;
    while i < pins.len() {
        let g = pins[i];
        if g != current && !trace_contains(stop, current, gaps, g) {
            return false;
        }
        i += 1;
    }
    true
}

/// Record the skipped generation, if any, after validating the visited link.
#[inline]
pub fn record_gap(gaps: &mut Vec<u64>, upper: u64, lower: u64) {
    if let Some(gap) = mark_gap(upper, lower) {
        gaps.push(gap_key(gap));
    }
}

/// The caller reserves a slot only for an actual gap. Never publish a
/// partial mark set if that reservation failed.
#[inline]
pub fn try_record_gap(gaps: &mut Vec<u64>, upper: u64, lower: u64, ready: bool) -> bool {
    if !ready {
        return false;
    }
    record_gap(gaps, upper, lower);
    true
}

/// Append one scanned entry only after space has been reserved.
#[inline]
pub fn push_if_ready<T>(out: &mut Vec<T>, entry: T, ready: bool) -> bool {
    if !ready {
        return false;
    }
    out.push(entry);
    true
}

/// An already eligible entry, observed again immediately before removal.
pub trait Candidate {
    type Error;
    fn size(&self) -> Result<u64, Self::Error>;
    fn remove(self) -> Result<(), Self::Error>;
}

/// A failed observation cannot reach remove. Only a successful unlink counts.
pub fn unlink<C: Candidate>(entry: C, removed: u64, bytes: u64) -> Result<(u64, u64), C::Error> {
    let size = entry.size()?;
    entry.remove()?;
    Ok(account(removed, bytes, size, true))
}

/// The cursor supplies candidates in sweep order and observes the clock.
/// Protection is consulted only after checking the time and file budget.
pub trait SweepSource<C> {
    fn next(&mut self, removed: u64) -> Option<(Option<u64>, C, u128)>;
    fn eligible(&self, generation: Option<u64>) -> bool;
}

pub fn sweep<C: Candidate, S: SweepSource<C>>(
    source: &mut S,
    budget: u64,
    adaptive: bool,
) -> Result<(u64, u64), C::Error> {
    let mut counts = (0, 0);
    while let Some((generation, entry, elapsed)) = source.next(counts.0) {
        if stop(counts.0, budget, adaptive, elapsed) {
            break;
        }
        if source.eligible(generation) {
            counts = unlink(entry, counts.0, counts.1)?;
        }
    }
    Ok(counts)
}

/// Directory durability boundary after an active history sweep.
pub trait SweepBarrier<E> {
    fn sync(&mut self) -> Result<(), E>;
}

/// Propagate the first error. Prior unlinks are not rolled back.
pub fn finish_sweep<E, B: SweepBarrier<E>>(
    result: Result<(u64, u64), E>,
    barrier: &mut B,
) -> Result<(u64, u64), E> {
    let counts = result?;
    barrier.sync()?;
    Ok(counts)
}

/// Search an ascending prefix from the right for descending walk queries.
/// Start at keys.len() and thread the returned exclusive end through the walk.
pub fn probe_descending(keys: &[u64], mut end: usize, generation: u64) -> (bool, usize) {
    while end > 0 {
        let i = end - 1;
        let key = keys[i];
        if key <= generation {
            return (key == generation, end);
        }
        end = i;
    }
    (false, end)
}

/// Drain a quarter of the eligible backlog rounded up, bounded by the caller.
pub fn paced_budget(eligible: u64, cap: u64) -> u64 {
    if eligible == 0 {
        return 0;
    }
    let target = 1 + (eligible - 1) / 4;
    if target < cap {
        target
    } else {
        cap
    }
}
