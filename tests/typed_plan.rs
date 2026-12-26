use persist_collections::{
    Auto, JoinStrategy,
    logical::{
        Aggregate, Column, Compare, LogicalPlan, PlanError,
        typed::{range, rows, scan},
    },
};

#[test]
fn heterogeneous_rows_and_stable_groups() {
    struct Sale {
        sku: u32,
        amount: u16,
    }
    struct Product {
        sku: u32,
        name: String,
    }
    let sales = vec![
        Sale { sku: 2, amount: 3 },
        Sale { sku: 1, amount: 4 },
        Sale { sku: 2, amount: 5 },
        Sale { sku: 1, amount: 0 },
    ];
    let products = [
        Product {
            sku: 1,
            name: "a".into(),
        },
        Product {
            sku: 2,
            name: "b".into(),
        },
        Product {
            sku: 2,
            name: "b".into(),
        },
    ];
    let q = scan(&sales)
        .restrict(|(_, s)| s.amount > 0)
        .map(|(_, s)| s)
        .join(rows(&products), |s| s.sku, |p| p.sku)
        .map(|(s, p)| (p.name.as_str(), s.amount))
        .group_by(|&(name, _)| name)
        .fold_groups(String::new(), |s, (_, n)| s + &n.to_string());
    let (actual, report) = Auto.optimize(&q).execute_with_trace();
    assert_eq!(actual, q.execute());
    assert_eq!(actual, [("a", "4".to_owned()), ("b", "3355".to_owned())]);
    assert_eq!(report.joins.len(), 1);
    assert!(report.fused_stages >= 3);
}

#[test]
fn different_key_capabilities() {
    #[derive(PartialEq, Eq)]
    struct Label(u32);
    #[derive(PartialEq, Eq, PartialOrd, Ord)]
    struct Rank(u32);
    let x: Vec<_> = (0u32..40).collect();
    let y: Vec<_> = (0u32..40).rev().collect();
    let equality = rows(&x).join_eq(rows(&x), |n| Label(**n), |n| Label(**n));
    let ordered = rows(&x).join_ordered(rows(&x), |n| Rank(**n), |n| Rank(**n));
    let hashed = rows(&x).join(rows(&y), |n| **n, |n| **n);
    let (e, et) = Auto.optimize(&equality).execute_with_trace();
    let (o, ot) = Auto.optimize(&ordered).execute_with_trace();
    let (h, ht) = Auto.optimize(&hashed).execute_with_trace();
    assert_eq!(e, equality.execute());
    assert_eq!(o, ordered.execute());
    assert_eq!(h, hashed.execute());
    assert_eq!(e, o);
    assert_eq!(o, h);
    assert_eq!(et.joins[0].0, JoinStrategy::NestedLoop);
    assert_eq!(ot.joins[0].0, JoinStrategy::Merge);
    assert!(ot.joins[0].1.unwrap().hash.is_none());
    assert_eq!(ht.joins[0].0, JoinStrategy::Hash);
}

#[test]
fn ordered_addresses_empty_input_and_left_fold() {
    let xs = ["zero", "one", "two", "three"];
    let q = range(&xs, 1..3)
        .map(|(i, v)| format!("{i}{v}"))
        .fold(String::new(), |s, v| s + &v);
    assert_eq!(Auto.optimize(&q).execute(), ["1one2two"]);
    let empty = rows::<bool>(&[]).count();
    assert_eq!(Auto.optimize(&empty).execute(), [0]);
    let grouped = rows::<bool>(&[])
        .group_by(|x| **x)
        .fold_groups(0, |n, _| n + 1);
    assert!(Auto.optimize(&grouped).execute().is_empty());
}

#[test]
fn agrees_with_integer_frontend() -> Result<(), PlanError> {
    for n in 0..12 {
        let a: Vec<_> = (0..n).map(|i| (i % 3, i - 3)).collect();
        let b = [(2, 8), (0, 9), (2, 8), (1, 9)];
        let q = rows(&a)
            .join(rows(&b), |x| x.0, |y| y.0)
            .map(|(x, y)| (y.1, x.1 * 2))
            .restrict(|x| x.1 > 0)
            .group_by(|x| x.0)
            .fold_groups(0, |s, x| s + x.1)
            .map(|(k, n)| vec![k, n]);
        let src = |xs: &[(i64, i64)]| LogicalPlan::source(2, xs.iter().map(|&(x, y)| vec![x, y]));
        let legacy = src(&a)?
            .join(src(&b)?, 0, 0)?
            .map([Column::new(3), Column::new(1).affine(2, 0)])?
            .restrict(1, Compare::Gt, 0)?
            .group_by(0)?
            .fold(Aggregate::Sum(1))?;
        let expected = legacy.execute();
        assert_eq!(Auto.optimize(&legacy).execute(), expected);
        assert_eq!(Auto.optimize(&q).execute(), expected);
        assert_eq!(q.execute(), expected);
    }
    Ok(())
}
