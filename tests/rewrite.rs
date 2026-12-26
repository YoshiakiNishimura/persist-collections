use persist_collections::{
    Auto, Constraints, CostEstimate, CostVector,
    logical::typed::{laws::Rewrite, rows},
    rewrite::{Order, PredicateCost},
};

#[test]
fn ordered_noncommutative_fold_and_rewrites() {
    let slow = PredicateCost {
        work: 10,
        rejects: 2,
    };
    let quick = PredicateCost {
        work: 1,
        rejects: 6,
    };
    let items = [3, 2, 0, 3, 5, 4, 2, 9];
    let q = rows(&items)
        .restrict(|&&x| x != 0)
        .restrict_independent(slow, |&&x| x % 2 == 1)
        .restrict_independent(quick, |&&x| x < 8)
        .map(|&x| x + 1)
        .map(|x| x.to_string())
        .fold(String::from(":"), |s, x| s + &x);
    let (out, report) = Auto.optimize(&q).execute_with_trace();
    assert_eq!(q.execute(), out);
    assert_eq!(out, [":446"]);
    let count = |r| report.rewrites.iter().filter(|&&x| x == r).count();
    assert_eq!(count(Rewrite::FuseRestrict), 2);
    assert_eq!(count(Rewrite::FuseMapFold), 2);
    assert_eq!(count(Rewrite::ReorderRestrict), 1);
}

#[test]
fn ordinary_guards_are_barriers() {
    let inputs = [0, 1, 2, 3, 4, 0];
    let q = rows(&inputs)
        .restrict_independent(
            PredicateCost {
                work: 5,
                rejects: 1,
            },
            |&&x| x != 0,
        )
        .restrict(|&&x| 12 / x > 4)
        .map(|&x| x * 3)
        .fold(9, |acc, x| acc - x);
    let (out, trace) = Auto.optimize(&q).execute_with_trace();
    assert_eq!(out, [0]);
    assert_eq!(out, q.execute());
    assert!(!trace.rewrites.contains(&Rewrite::ReorderRestrict));
    let empty = rows(&inputs)
        .restrict(|_| false)
        .restrict(|_| true)
        .map(|_| 1)
        .fold(7, |a, x| a + x);
    assert_eq!(Auto.optimize(&empty).execute(), [7]);
}

#[test]
fn reorder_cost_boundaries() {
    let x = PredicateCost {
        work: u32::MAX,
        rejects: u32::MAX,
    };
    assert!(!Order::Independent(x, x).swaps());
    let never = PredicateCost { rejects: 0, ..x };
    assert!(Order::Independent(never, x).swaps());
    assert!(!Order::Independent(x, never).swaps());
    assert!(!Order::Written.swaps());
}

#[test]
fn budget_matches_original_componentwise_test() {
    let values = [None, Some(0), Some(2), Some(u64::MAX)];
    for disk_bytes in values {
        for latency in values {
            for read in [0, 1, u64::MAX] {
                for delay in [0, 2, 3, u64::MAX] {
                    let c = CostEstimate {
                        resources: CostVector {
                            read_bytes: read,
                            written_bytes: 1,
                            ..Default::default()
                        },
                        latency_units: delay,
                    };
                    let b = Constraints {
                        disk_bytes,
                        latency,
                        ..Default::default()
                    };
                    assert_eq!(
                        b.allows(c),
                        disk_bytes.is_none_or(|n| read.saturating_add(1) <= n)
                            && latency.is_none_or(|n| delay <= n)
                    );
                }
            }
        }
    }
}
