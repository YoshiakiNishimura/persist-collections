//! Run with cargo run --example cow_recovery_ctl.
//! One publication window, including earlier unconfirmed roots.
use persist_collections::logical::typed::modal::{Model, ctl::Formula::*};
use std::collections::BTreeSet;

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

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Mode {
    Running,
    Crashed,
    Recovered(usize),
}
use Mode::*;
type Node = (Phase, Mode);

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
    let mut edges = Vec::new();
    let mut states = BTreeSet::new();
    for (i, &phase) in phases.iter().enumerate() {
        let live = (phase, Running);
        let crash = (phase, Crashed);
        states.extend([live, crash]);
        edges.extend([(live, crash), (crash, crash)]);
        if let Some(&next) = phases.get(i + 1) {
            edges.push((live, (next, Running)));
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
        for generation in first..=last {
            let recovered = (phase, Recovered(generation));
            states.insert(recovered);
            if !(fault == Fault::MissingRecovery && phase == Allocated) {
                edges.push((crash, recovered));
            }
            edges.push((recovered, crash));
        }
    }
    let model = Model::new(states, edges).unwrap();
    let label = |test: fn(Node) -> bool| {
        Box::new(Atom(
            model
                .states()
                .iter()
                .copied()
                .filter(|&s| test(s))
                .collect(),
        ))
    };
    let crash = label(|(_, s)| s == Crashed);
    let recovered = label(|(_, s)| matches!(s, Recovered(_)));
    // Check the floor and page durability independently of the survivor edges.
    let good = Box::new(Atom(
        model
            .states()
            .iter()
            .copied()
            .filter(|&(phase, s)| {
                let Recovered(v) = s else { return false };
                let floor = if phase == Confirmed { new } else { 0 };
                v >= floor && (v < new || (v == new && phase >= Synced))
            })
            .collect(),
    ));
    let progress = Or(Box::new(Not(crash)), Box::new(EX(recovered.clone())));
    let safety = Or(Box::new(Not(recovered)), good);
    let property = AG(Box::new(And(Box::new(progress), Box::new(safety))));
    model.ctl(&property).unwrap().contains(&(Ready, Running))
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
