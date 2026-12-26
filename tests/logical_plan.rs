use persist_collections::{
    Auto,
    logical::{
        Aggregate::{Count, Sum},
        Column,
        Compare::*,
        JoinDecision, LogicalPlan as Q, PlanError,
    },
};

#[test]
fn all_operators_push_both_sides_and_preserve_fold_barrier() -> Result<(), PlanError> {
    let orders = Q::source(2, [vec![1, 3], vec![1, 4], vec![2, 0], vec![3, 7]])?;
    let products = Q::source(2, [vec![1, 10], vec![1, 10], vec![1, 20], vec![3, 9]])?;
    let q = orders
        .join(products, 0, 0)?
        .map([Column::new(3), Column::new(1).affine(2, 1)])?
        .map([Column::new(0), Column::new(1).affine(3, -1)])?
        .restrict(0, Ge, 10)?
        .restrict(1, Gt, 20)?
        .group_by(0)?
        .fold(Sum(1))?
        .restrict(1, Gt, 30)?;
    let expected = vec![vec![10, 52]];
    let plan = Auto.optimize(&q);
    assert_eq!(plan, Auto.optimize(plan.logical()));
    assert_eq!(q.execute(), expected);
    let (rows, trace) = plan.execute_with_trace();
    assert_eq!(rows, expected);
    let [JoinDecision::Binary(costs)] = trace.as_slice() else {
        panic!()
    };
    assert_eq!((costs.left, costs.right, costs.matches), (2, 3, 3));
    Ok(())
}

#[test]
fn bushy_columns_and_duplicated_occurrences() -> Result<(), PlanError> {
    let a = Q::source(2, [vec![1, 5], vec![2, 7], vec![1, 5]])?;
    let b = Q::source(2, [vec![1, 9], vec![2, 10], vec![1, 9]])?;
    let c = Q::source(2, [vec![9, 11], vec![10, 12]])?;
    let d = Q::source(2, [vec![11, 50], vec![12, 60]])?;
    let q = a
        .join(b, 0, 0)?
        .join(c.join(d, 1, 0)?, 3, 0)?
        .restrict(7, Eq, 50)?
        .map([Column::new(1), Column::new(7)])?;
    let (rows, trace) = Auto.optimize(&q).execute_with_trace();
    assert!(matches!(trace.as_slice(), [JoinDecision::Graph { .. }]));
    assert_eq!(rows, q.execute());
    assert_eq!(rows, vec![vec![5, 50]; 4]);
    Ok(())
}

#[test]
fn empty_validation_and_overflow() -> Result<(), PlanError> {
    let empty = Q::source(2, [])?;
    assert!(Q::source(2, [vec![1]]).is_err());
    assert!(empty.clone().restrict(2, Eq, 0).is_err());
    assert!(empty.clone().join(empty.clone(), 0, 2).is_err());
    assert!(empty.clone().map([Column::new(2)]).is_err());
    assert!(empty.clone().fold(Sum(2)).is_err());
    assert_eq!(
        Auto.optimize(&empty.clone().fold(Count)?).execute(),
        vec![vec![0]]
    );
    assert!(
        Auto.optimize(&empty.group_by(0)?.fold(Count)?)
            .execute()
            .is_empty()
    );
    let q = Q::source(1, [vec![i64::MAX], vec![i64::MIN], vec![0]])?
        .map([Column::new(0).affine(i64::MAX, 1)])?
        .map([Column::new(0).affine(-1, i64::MIN)])?
        .restrict(0, Ne, 0)?
        .fold(Sum(0))?;
    assert_eq!(Auto.optimize(&q).execute(), q.execute());
    Ok(())
}

#[test]
fn differential_column_remapping() -> Result<(), PlanError> {
    for n in 0..9 {
        let x = Q::source(2, (0..n).map(|i| vec![i % 3, i - 3]))?;
        let y = Q::source(2, (0..8).map(|i| vec![i - 4, i % 3]))?;
        let joined = x.join(y, 0, 1)?;
        for i in 0..4 {
            for j in 0..4 {
                for op in [Eq, Ne, Lt, Le, Gt, Ge] {
                    let q = joined
                        .clone()
                        .map([Column::new(i).affine(-2, 1), Column::new(j)])?
                        .restrict(0, op, 1)?
                        .restrict(1, Ge, -1)?;
                    assert_eq!(q.execute(), Auto.optimize(&q).execute());
                    let q = q.group_by(1)?.fold(Sum(0))?;
                    assert_eq!(q.execute(), Auto.optimize(&q).execute());
                }
            }
        }
    }
    Ok(())
}
