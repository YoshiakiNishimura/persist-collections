use persist_collections::{
    AccessPath, AggregateStrategy, Auto, CostEstimate, CostVector, IdRecords, JoinStrategy,
    JoinTable, Maintenance, MappedSum, Objective, RecordPredicate, Weights, adaptive::Controller,
    logical::typed::laws::Scale, restrict,
};

fn cost(cpu: u64, memory: u64, read: u64, write: u64, latency_units: u64) -> CostEstimate {
    CostEstimate {
        resources: CostVector {
            work_units: cpu,
            peak_memory_bytes: memory,
            read_bytes: read,
            written_bytes: write,
            ..Default::default()
        },
        latency_units,
    }
}

#[test]
fn distinct_objectives_and_vote_reset() {
    use Objective::*;
    let options = [
        (0, cost(1, 20, 4, 4, 40)),
        (1, cost(2, 1, 1, 8, 30)),
        (2, cost(3, 10, 3, 1, 20)),
        (3, cost(4, 30, 5, 2, 10)),
    ];
    let mut c = Controller::new(0);
    let mut vote = |obj| {
        c.set_objective(obj);
        c.step_costs(
            options[0],
            options[1..].iter().copied(),
            |_| Ok::<_, ()>(()),
        )
        .unwrap();
        (c.active(), c.pending())
    };
    assert_eq!(vote(Memory), (0, Some(1)));
    let w = Weighted(Weights {
        memory: 2,
        cpu: 1,
        ..Default::default()
    });
    assert_eq!(vote(w), (0, Some(1)));
    for (o, p) in [(w, 1), (DiskIo, 2), (Latency, 3), (Cpu, 0)] {
        vote(o);
        assert_eq!(vote(o), (p, None));
    }
    assert_eq!(vote(Weighted(Weights::default())), (0, None));
    let max = cost(u64::MAX, 1, u64::MAX, 1, 1);
    assert_eq!(DiskIo.score(max), u64::MAX);
    assert_eq!(w.score(max), u64::MAX);
}

#[test]
fn same_aggregate_across_goals() -> std::io::Result<()> {
    use AggregateStrategy::*;
    use Objective::*;
    let mut v =
        Auto.adaptive_aggregate(vec![1u64; 128], MappedSum(Scale(2)), 8.try_into().unwrap());
    for (o, s) in [
        (DiskIo, Full),
        (Cpu, Delta),
        (Memory, Full),
        (Latency, Delta),
        (DiskIo, Delta),
    ] {
        v.set_objective(o);
        for _ in 0..16 {
            assert_eq!(v.total(), 256);
        }
        assert_eq!(v.plan().strategy, s);
    }
    v.replace(0, 2)?;
    assert_eq!(v.total(), 258);
    Ok(())
}

#[test]
fn index_search_and_join() -> std::io::Result<()> {
    use Objective::*;
    let mut db = Auto.adaptive_index(IdRecords::empty(), 8.try_into().unwrap());
    db.set_objective(Memory);
    for i in 0..16 {
        db.insert(i.to_string())?;
    }
    assert_eq!(db.controller().active(), Maintenance::Immediate);
    db.set_objective(Cpu);
    for i in 16..32 {
        db.insert(i.to_string())?;
    }
    assert_eq!(db.controller().active(), Maintenance::Deferred);
    let mut search = Auto.adaptive_search();
    let right = JoinTable::new(0..64, |x| *x);
    let mut join = Auto.adaptive_join();
    for o in [DiskIo, Cpu, Memory, Latency] {
        search.set_objective(o);
        join.set_objective(o);
        for _ in 0..3 {
            let p = RecordPredicate::<&str>::IdBetween(3..=4);
            assert_eq!(
                restrict(db.data(), p.using(&mut search))
                    .map(|x| x.0)
                    .collect::<Vec<_>>(),
                [3, 4]
            );
            let plan = right.plan_adaptive(0..64, |x| *x, &mut join);
            assert!(
                plan.iter()
                    .map(|(x, y)| (*x, *y))
                    .eq((0..64).map(|x| (x, x)))
            );
        }
        if o == Cpu {
            assert_eq!(search.controller().active(), AccessPath::OrderedRange);
            assert_eq!(join.controller().active(), JoinStrategy::Merge);
        }
        if o == Memory {
            assert_eq!(join.controller().active(), JoinStrategy::NestedLoop);
        }
    }
    Ok(())
}

#[test]
fn frontier_and_bounds() {
    use persist_collections::Constraints;
    let a = cost(2, 8, 1, 2, 6);
    let b = cost(3, 7, 1, 2, 5);
    let mut c = a;
    c.resources.sync_operations = 1;
    let paths = [(0, a), (1, b), (2, c), (3, a), (4, cost(2, 8, 1, 2, 7))];
    let limits = Constraints {
        cpu: Some(3),
        memory_bytes: Some(8),
        disk_bytes: Some(3),
        latency: Some(7),
        sync: Some(1),
    };
    assert!(limits.allows(c));
    assert_eq!(limits.frontier(&paths), [paths[0], paths[1], paths[3]]);
    assert!(!a.dominates(a));
    assert!(a.dominates(c));
    assert_eq!(
        Constraints {
            memory_bytes: Some(7),
            ..limits
        }
        .frontier(&paths),
        [paths[1]]
    );
    assert!(
        !Constraints {
            sync: Some(0),
            ..limits
        }
        .allows(c)
    );
    assert!(
        !Constraints {
            disk_bytes: Some(2),
            ..limits
        }
        .allows(a)
    );
    assert!(
        !Constraints {
            cpu: Some(1),
            ..limits
        }
        .allows(a)
    );
    assert!(
        !Constraints {
            latency: Some(5),
            ..limits
        }
        .allows(a)
    );
}

#[test]
fn hard_limits_preserve_controller_on_error() {
    use persist_collections::{Constraints, adaptive::SelectionError::*};
    let mut c = Controller::new(0);
    c.set_objective(Objective::Latency);
    let paths = [
        (0, cost(3, 4, 0, 0, 9)),
        (1, cost(2, 8, 0, 0, 3)),
        (2, cost(1, 16, 0, 0, 1)),
    ];
    let limits = Constraints {
        memory_bytes: Some(8),
        ..Default::default()
    };
    c.step_constrained(limits, &paths, |p| {
        assert_eq!(p, 0);
        Ok::<_, ()>(())
    })
    .unwrap();
    assert_eq!(c.pending(), Some(1));
    let none = Constraints {
        memory_bytes: Some(3),
        ..limits
    };
    assert_eq!(
        c.step_constrained::<()>(none, &paths, |_| panic!()),
        Err(Infeasible)
    );
    assert_eq!(
        c.step_constrained::<()>(limits, &[], |_| panic!()),
        Err(Infeasible)
    );
    assert_eq!(
        c.step_constrained::<()>(limits, &[paths[0]; 2], |_| panic!()),
        Err(DuplicatePath)
    );
    assert_eq!(
        c.step_constrained(limits, &paths, |_| Err(7)),
        Err(Migration(7))
    );
    assert_eq!((c.active(), c.pending(), c.switches()), (0, Some(1), 0));
    c.step_constrained(limits, &paths, |_| Ok::<_, ()>(()))
        .unwrap();
    assert_eq!(c.active(), 1);
    c.step_constrained(
        Constraints {
            memory_bytes: Some(4),
            ..limits
        },
        &paths,
        |_| Ok::<_, ()>(()),
    )
    .unwrap();
    assert_eq!(c.active(), 0);
    let dominated = [(0, cost(2, 4, 0, 0, 9)), (1, cost(1, 4, 0, 0, 9))];
    c.step_constrained(limits, &dominated, |_| Ok::<_, ()>(()))
        .unwrap();
    assert_eq!(c.active(), 1);
}

#[test]
fn pareto_adapters_recheck_on_limit_change() -> std::io::Result<()> {
    use persist_collections::PlanningMode::Pareto;
    let cap = |n| Pareto {
        memory_bytes: Some(n),
    };
    let mut v =
        Auto.adaptive_aggregate(vec![1u64; 128], MappedSum(Scale(2)), 8.try_into().unwrap());
    v.set_objective(Objective::Latency);
    v.set_mode(cap(8));
    for _ in 0..16 {
        assert_eq!(v.total(), 256);
    }
    assert_eq!(v.plan().strategy, AggregateStrategy::Delta);
    v.set_mode(cap(0));
    for _ in 0..8 {
        assert_eq!(v.total(), 256);
    }
    assert_eq!(v.plan().strategy, AggregateStrategy::Full);

    let mut db = Auto.adaptive_index(IdRecords::empty(), 8.try_into().unwrap());
    db.set_mode(cap(0));
    for i in 0..32 {
        db.insert(i.to_string())?;
    }
    assert_eq!(db.controller().active(), Maintenance::Immediate);
    for _ in 0..3 {
        assert_eq!(db.restrict(RecordPredicate::TextEq("7")).len(), 1);
    }
    assert_eq!(db.search().active(), AccessPath::HashLookup);
    let right = JoinTable::new(0..64, |x| *x);
    let mut join = Auto.adaptive_join();
    for limit in [1024, 1024, 0] {
        join.set_mode(cap(limit));
        let plan = right.plan_adaptive(0..64, |x| *x, &mut join);
        assert!(
            plan.iter()
                .map(|(x, y)| (*x, *y))
                .eq((0..64).map(|x| (x, x)))
        );
        if limit == 0 {
            assert_eq!(plan.strategy(), JoinStrategy::NestedLoop);
        }
    }
    assert_eq!(join.controller().switches(), 2);
    Ok(())
}
