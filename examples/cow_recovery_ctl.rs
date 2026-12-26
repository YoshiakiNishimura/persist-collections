//! Run with cargo run --example cow_recovery_ctl.
//! One publication window, including earlier unconfirmed roots.
use persist_collections::logical::typed::modal::recovery::RecoveryGraph;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Phase {
    Ready,
    Allocated,
    Writing,
    Written,
    Synced,
    Renamed,
    Confirmed,
}
use Phase::*;

#[derive(Clone, Copy, PartialEq)]
enum Fault {
    None,
    EarlyRoot,
    Rollback,
    MissingRecovery,
}

fn verify(pending: usize, fault: Fault) -> bool {
    let new = pending + 1;
    let phases = [
        Ready, Allocated, Writing, Written, Synced, Renamed, Confirmed,
    ];
    let cuts = phases.map(|phase| {
        if fault == Fault::MissingRecovery && phase == Allocated {
            return vec![];
        }
        // A rename can survive power loss even before directory sync.
        let first = if phase == Confirmed && fault != Fault::Rollback {
            new
        } else {
            0
        };
        let last = if phase >= Renamed || (fault == Fault::EarlyRoot && phase == Writing) {
            new
        } else {
            pending
        };
        (first..=last).collect()
    });
    RecoveryGraph::from_cuts(&cuts, |i, &v| {
        let phase = phases[i];
        let floor = if phase == Confirmed { new } else { 0 };
        v >= floor && (v < new || (v == new && phase >= Synced))
    })
    .unwrap()
    .verified()
}

fn main() {
    for pending in [0, 1, 3] {
        assert!(verify(pending, Fault::None));
        for fault in [Fault::EarlyRoot, Fault::Rollback, Fault::MissingRecovery] {
            assert!(!verify(pending, fault));
        }
    }
    println!("COW recovery CTL passed, including negative controls");
}

#[test]
fn publication_windows() {
    main()
}
