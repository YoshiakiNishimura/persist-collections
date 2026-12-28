//! Generic controller state machine. Equality tests and the fallible installer
//! are supplied by the adapter. Only the returned state may be published.
pub fn prepare<P>(
    active: P,
    best: P,
    valid: bool,
    changed: bool,
    confirmed: bool,
) -> (P, Option<P>, bool) {
    if crate::replica::hold(valid, changed, confirmed) {
        (active, Some(best), false)
    } else {
        (best, None, changed)
    }
}

pub fn finish<P>(
    previous: (P, Option<P>, u64),
    proposal: (P, Option<P>, bool),
    success: bool,
) -> (P, Option<P>, u64) {
    if !success {
        return previous;
    }
    let count = if proposal.2 {
        previous.2.saturating_add(1)
    } else {
        previous.2
    };
    (proposal.0, proposal.1, count)
}
