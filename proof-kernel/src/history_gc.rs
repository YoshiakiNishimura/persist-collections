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
