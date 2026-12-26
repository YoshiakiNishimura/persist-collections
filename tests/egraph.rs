use persist_collections::{
    Auto, Constraints, CostEstimate, CostVector, Objective,
    egraph::{Error, Limits, Rule, RuleSet, Test, all_rules},
    rewrite::PredicateCost,
};
use std::collections::BTreeSet;

fn hint(work: u32, rejects: u32) -> Test {
    Test::Independent(PredicateCost { work, rejects })
}

#[test]
fn every_subset_preserves_order_and_multiplicity() {
    let tests = [hint(10, 50), hint(1, 500), hint(2, 100)];
    let xs = [3, 1, 8, 3, 0, 2, 5, 7, 1];
    for bits in 0..8 {
        let rules: RuleSet = [Rule::Exchange, Rule::FuseRestrict, Rule::FuseMapFold]
            .into_iter()
            .enumerate()
            .filter_map(|(i, r)| (bits & (1 << i) != 0).then_some(r))
            .collect();
        let graph = Auto.saturate(&tests, &rules, Limits::default()).unwrap();
        let mut unique = BTreeSet::new();
        let count = graph
            .visit(|e| {
                assert!(unique.insert((e.groups().to_vec(), e.fused())));
                let out = e.execute(
                    &xs,
                    |i, &x| match i {
                        0 => x > 0,
                        1 => x % 2 == 1,
                        _ => x < 7,
                    },
                    |x| x.to_string(),
                    String::from(":"),
                    |acc, x| acc + &x,
                );
                assert_eq!(out, ":31351");
            })
            .unwrap();
        let expected = if bits & 1 != 0 { 6 } else { 1 }
            * if bits & 2 != 0 { 4 } else { 1 }
            * if bits & 4 != 0 { 2 } else { 1 };
        assert_eq!(count, expected);
        if bits == 7 {
            assert_eq!(graph.class_count(), 10);
            assert!(graph.node_count() < count);
            let best = graph
                .extract(1000, Objective::Cpu, Constraints::default())
                .unwrap();
            assert_eq!(best.evaluated, 48);
            assert!(best.expression.fused());
            assert_eq!(best.expression.groups(), [vec![1, 2, 0]]);
        }
    }
}

#[test]
fn constraints_and_nonlocal_scores() {
    let g = Auto
        .saturate(&[hint(1, 10); 3], &all_rules(), Limits::default())
        .unwrap();
    let model = |e: &persist_collections::egraph::Expression| {
        let special = e.groups() == [vec![2], vec![0, 1]];
        CostEstimate {
            resources: CostVector {
                peak_memory_bytes: if e.fused() { 100 } else { 10 },
                ..Default::default()
            },
            latency_units: if special { 0 } else { 5 },
        }
    };
    let p = g
        .extract_with(
            Objective::Latency,
            Constraints {
                memory_bytes: Some(10),
                ..Default::default()
            },
            model,
        )
        .unwrap();
    assert!(!p.expression.fused());
    assert_eq!(p.expression.groups(), [vec![2], vec![0, 1]]);
    assert_eq!(p.score, 0);
    assert_eq!(
        g.extract_with(
            Objective::Latency,
            Constraints {
                memory_bytes: Some(9),
                ..Default::default()
            },
            model
        )
        .unwrap_err(),
        Error::Infeasible
    );
    let tie = g
        .extract(20, Objective::DiskIo, Constraints::default())
        .unwrap();
    assert_eq!(tie.expression.groups(), [vec![0], vec![1], vec![2]]);
    assert!(!tie.expression.fused());
}

#[test]
fn guards_and_empty_input() {
    let guard = Test::Ordered(PredicateCost {
        work: 1,
        rejects: 10,
    });
    let g = Auto
        .saturate(
            &[guard, hint(10, 100), hint(1, 500)],
            &all_rules(),
            Limits::default(),
        )
        .unwrap();
    let n = g
        .visit(|e| {
            assert_eq!(e.groups()[0][0], 0);
            let test = |id, x: &i32| match id {
                0 => *x != 0,
                1 => 12 / x > 2,
                _ => *x < 4,
            };
            assert_eq!(
                e.execute(&[0, 3, 2, 4, 0], test, |x| *x, 10, |a, x| a - x),
                5
            );
            assert_eq!(e.execute(&[], test, |x| *x, 10, |a, x| a - x), 10);
        })
        .unwrap();
    assert_eq!(n, 16);
    let g = Auto.saturate(&[], &all_rules(), Limits::default()).unwrap();
    assert_eq!(
        g.visit(|e| assert_eq!(
            e.execute(&[1, 2], |_, _| panic!(), |x| *x, 0, |a, x| a + x),
            3
        ))
        .unwrap(),
        2
    );
}

#[test]
fn budgets_are_explicit() {
    let solve = |limits| Auto.saturate(&[hint(1, 10); 3], &all_rules(), limits);
    assert!(matches!(
        solve(Limits {
            nodes: 6,
            ..Default::default()
        }),
        Err(Error::NodeLimit)
    ));
    assert!(matches!(
        solve(Limits {
            rounds: 1,
            ..Default::default()
        }),
        Err(Error::RoundLimit)
    ));
    let g = solve(Limits {
        expressions: 47,
        ..Default::default()
    })
    .unwrap();
    assert_eq!(
        g.extract(1, Objective::Cpu, Constraints::default())
            .unwrap_err(),
        Error::ExpressionLimit
    );
    assert!(matches!(
        Auto.saturate(&[hint(1, 1); 65], &all_rules(), Limits::default()),
        Err(Error::TooManyTests)
    ));
}
