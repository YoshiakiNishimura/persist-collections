use persist_collections::{
    Auto, Constraints, CostEstimate, JoinTree, Objective,
    egraph::{Error, Limits, Rule, RuleSet, all_rules},
    logical::{
        Aggregate::{Count, Sum},
        Column,
        Compare::*,
        LogicalPlan as Q,
    },
};
fn source(rows: &[[i64; 2]]) -> Q {
    Q::source(2, rows.iter().map(|r| r.to_vec())).unwrap()
}
fn joined() -> Q {
    let a = source(&[[1, 5], [2, 7], [1, 5]]);
    let b = source(&[[1, 9], [2, 10], [1, 9]]);
    let c = source(&[[9, 11], [10, 12]]);
    a.join(b, 0, 0).unwrap().join(c, 3, 0).unwrap()
}

#[test]
fn trees_and_rule_sets() {
    let q = joined();
    let expected = q.execute();
    assert_eq!(expected.len(), 5);
    for (rules, count) in [
        (RuleSet::new(), 1),
        ([Rule::JoinAssociate].into(), 2),
        ([Rule::JoinCommute].into(), 4),
        (all_rules(), 12),
    ] {
        let g = Auto
            .saturate_relational(&q, &rules, Limits::default())
            .unwrap();
        let mut trees = Vec::new();
        let n = g
            .visit(|expr| {
                assert_eq!(expr.execute(), expected);
                let t = expr.joins().pop().unwrap();
                assert!(!trees.contains(&t));
                trees.push(t);
            })
            .unwrap();
        assert_eq!(n, count);
    }
    let q = q.join(source(&[[11, 50], [12, 60]]), 5, 0).unwrap();
    let g = Auto
        .saturate_relational(&q, &all_rules(), Limits::default())
        .unwrap();
    let expected = q.execute();
    let mut bushy = false;
    assert_eq!(
        g.visit(|expr| {
            assert_eq!(expr.execute(), expected);
            if let JoinTree::Branch(l, r) = expr.joins().pop().unwrap() {
                bushy |= matches!((*l, *r), (JoinTree::Branch(..), JoinTree::Branch(..)));
            }
        })
        .unwrap(),
        120
    );
    assert!(bushy);
}

#[test]
fn whole_query() {
    let q = joined()
        .map([Column::new(5), Column::new(1).affine(2, 1)])
        .unwrap()
        .map([Column::new(0), Column::new(1).affine(3, -1)])
        .unwrap()
        .restrict(1, Gt, 0)
        .unwrap()
        .group_by(0)
        .unwrap()
        .fold(Sum(1))
        .unwrap()
        .restrict(0, Ge, 11)
        .unwrap()
        .restrict(1, Gt, 100)
        .unwrap();
    let expected = q.execute();
    assert_eq!(expected, [vec![11, 128]]);
    let g = Auto
        .saturate_relational(&q, &all_rules(), Limits::default())
        .unwrap();
    let mut fused = false;
    let mut pushed = false;
    let mut best = u64::MAX;
    let n = g
        .visit(|expr| {
            let ops = expr.operators();
            fused |= ops.contains(&"map_accumulate");
            pushed |=
                ops.iter().position(|&s| s == "restrict") < ops.iter().position(|&s| s == "join");
            assert_eq!(expr.execute(), expected);
            best = best.min(expr.estimate().resources.work_units);
        })
        .unwrap();
    assert!(n > 12 && fused && pushed);
    let p = g.extract(Objective::Cpu, Constraints::default()).unwrap();
    assert_eq!((p.score, p.evaluated), (best, n));
    assert_eq!(p.expression.execute(), expected);
    let p = g
        .extract_with(Objective::Latency, Constraints::default(), |expr| {
            CostEstimate {
                latency_units: u64::from(!expr.operators().contains(&"map_accumulate")),
                ..Default::default()
            }
        })
        .unwrap();
    assert_eq!(p.score, 0);
}

#[test]
fn groups_empty_overflow_and_having() {
    for rows in [vec![], vec![[2, i64::MAX], [1, 4], [2, 1], [1, -4], [3, 1]]] {
        for agg in [Count, Sum(1)] {
            let input = source(&rows).map([Column::new(0), Column::new(1)]).unwrap();
            for q in [
                input.clone().fold(agg).unwrap(),
                input.clone().group_by(0).unwrap().fold(agg).unwrap(),
                input
                    .group_by(0)
                    .unwrap()
                    .fold(agg)
                    .unwrap()
                    .restrict(0, Ge, 2)
                    .unwrap()
                    .restrict(1, Ne, 1)
                    .unwrap(),
            ] {
                let expected = q.execute();
                let g = Auto
                    .saturate_relational(&q, &all_rules(), Limits::default())
                    .unwrap();
                assert!(
                    g.visit(|expr| assert_eq!(expr.execute(), expected))
                        .unwrap()
                        >= 3
                );
            }
        }
    }
}

#[test]
fn explicit_limits() {
    let g = Auto
        .saturate_relational(
            &joined(),
            &all_rules(),
            Limits {
                expressions: 11,
                ..Default::default()
            },
        )
        .unwrap();
    assert_eq!(g.visit(|_| panic!()), Err(Error::ExpressionLimit));
    assert!(matches!(
        Auto.saturate_relational(
            &joined(),
            &all_rules(),
            Limits {
                rounds: 1,
                ..Default::default()
            }
        ),
        Err(Error::RoundLimit)
    ));
    let g = Auto
        .saturate_relational(&joined(), &all_rules(), Limits::default())
        .unwrap();
    assert_eq!(
        g.extract(
            Objective::Latency,
            Constraints {
                memory_bytes: Some(0),
                ..Default::default()
            }
        )
        .unwrap_err(),
        Error::Infeasible
    );
}
