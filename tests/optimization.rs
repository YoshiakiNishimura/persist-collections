use persist_collections::{
    Constraints, CostEstimate, CostVector, Objective, Weights,
    adaptive::{Controller, SelectionError},
    argmin_by_key, map, pareto,
};

#[test]
fn generic_order_duplicates_and_empty() {
    let rows = [(5, 1), (2, 2), (2, 2), (4, 4), (1, 9)];
    let survivors = pareto(
        &rows[..],
        |x| x.1 <= 4,
        |x, y| x.0 <= y.0 && x.1 <= y.1 && x != y,
    );
    assert_eq!(map(survivors, |(i, _)| i).collect::<Vec<_>>(), [0, 1, 2]);
    let calls = std::cell::Cell::new(0);
    let best = argmin_by_key(
        pareto(
            &rows,
            |x| x.1 <= 4,
            |x, y| x.0 <= y.0 && x.1 <= y.1 && x != y,
        ),
        |(_, x)| {
            calls.set(calls.get() + 1);
            x.0
        },
    );
    assert_eq!(best, Some((1, &rows[1])));
    assert_eq!(calls.get(), 3);
    assert_eq!(argmin_by_key(Vec::<usize>::new(), |x| *x), None);
}

#[test]
fn compare_legacy_filter_and_minimum() {
    let estimates = [(1, 1, 8), (2, 1, 8), (1, 2, 1), (3, 3, 9), (u64::MAX, 0, 0)].map(
        |(work_units, peak_memory_bytes, latency_units)| CostEstimate {
            resources: CostVector {
                work_units,
                peak_memory_bytes,
                ..Default::default()
            },
            latency_units,
        },
    );
    // Every sequence of up to four cost vectors, with distinct path IDs.
    for n in 0..=4 {
        for mut code in 0..estimates.len().pow(n) {
            let paths = (0..n)
                .map(|i| {
                    let c = estimates[code % estimates.len()];
                    code /= estimates.len();
                    (i, c)
                })
                .collect::<Vec<_>>();
            for limit in [None, Some(0), Some(1)] {
                let limits = Constraints {
                    memory_bytes: limit,
                    ..Default::default()
                };
                let legacy = paths
                    .iter()
                    .copied()
                    .filter(|(_, c)| {
                        limits.allows(*c)
                            && !paths
                                .iter()
                                .any(|(_, x)| limits.allows(*x) && x.dominates(*c))
                    })
                    .collect::<Vec<_>>();
                assert_eq!(limits.frontier(&paths), legacy);
                for objective in [
                    Objective::Latency,
                    Objective::Weighted(Weights {
                        cpu: u64::MAX,
                        ..Default::default()
                    }),
                ] {
                    for old in 0..=n {
                        let mut control = Controller::new(old);
                        control.set_objective(objective);
                        let expected = legacy
                            .iter()
                            .min_by_key(|(p, c)| (objective.score(*c), *p != old))
                            .map(|x| x.0);
                        let step = |ctl: &mut Controller<u32>| {
                            ctl.step_constrained(limits, &paths, |_| Ok::<_, ()>(()))
                        };
                        let outcome = step(&mut control);
                        if let Some(winner) = expected {
                            outcome.unwrap();
                            let wait = winner != old && legacy.iter().any(|x| x.0 == old);
                            assert_eq!(control.pending(), wait.then_some(winner));
                            assert_eq!(control.active(), if wait { old } else { winner });
                            step(&mut control).unwrap();
                            assert_eq!(control.active(), winner);
                        } else {
                            assert_eq!(outcome, Err(SelectionError::Infeasible));
                            assert_eq!(control.active(), old);
                        }
                    }
                }
            }
        }
    }
}
