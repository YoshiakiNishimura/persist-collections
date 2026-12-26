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
