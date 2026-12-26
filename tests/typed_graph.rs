use persist_collections::{
    Auto, Constraints, Objective,
    egraph::{Error, Limits},
    logical::typed::{Expression, Plan, graph::Action::*, laws::*, rows},
    rewrite::PredicateCost,
};

fn check<E: Expression>(q: &Plan<E>) -> usize
where
    E::Item: std::fmt::Debug + PartialEq,
{
    let reference = q.execute();
    let g = Auto.saturate_typed(q, 32, Limits::default()).unwrap();
    let mut min = u64::MAX;
    let n = g.visit(|e| {
        assert_eq!(e.execute(), reference, "{:?}", e.actions());
        min = min.min(e.estimate().resources.work_units);
    });
    let best = g.extract(Objective::Cpu, Constraints::default()).unwrap();
    assert_eq!((best.evaluated, best.score), (n, min));
    assert_eq!(best.expression.execute(), reference);
    n
}

#[test]
fn derive_and_forget() {
    let q = domain::<u8>()
        .map_with(Identity)
        .sort()
        .distinct()
        .covers_domain();
    let g = Auto.saturate_typed(&q, 256, Limits::default()).unwrap();
    assert_eq!(
        g.rules().collect::<Vec<_>>(),
        [SkipSort, SkipDistinct, KnownCoverage]
    );
    assert_eq!(check(&q), 5);
    let p = g.extract(Objective::Cpu, Constraints::default()).unwrap();
    assert_eq!(p.expression.actions(), [KnownCoverage]);
    let rev = Checked::<u8, u8, true, true, false>::verify(|x| 255 - x).unwrap();
    let q = domain::<u8>()
        .restrict(|&x| x < 40)
        .map_with(rev)
        .sort()
        .distinct()
        .covers_domain();
    assert_eq!(
        Auto.saturate_typed(&q, 40, Limits::default())
            .unwrap()
            .rules()
            .collect::<Vec<_>>(),
        [SkipDistinct]
    );
    assert_eq!(check(&q), 2);
    let q = domain::<u8>()
        .map(|x| x % 2)
        .distinct()
        .sort()
        .covers_domain();
    assert_eq!(check(&q), 1);
}

#[test]
fn exact_monoids_and_order() {
    let xs = [0u64, u64::MAX, 5, 8];
    let q = rows(&xs)
        .map(|&x| x)
        .map_with(Scale(3))
        .reduce_with(WrappingSum);
    assert_eq!(check(&q), 3);
    let g = Auto.saturate_typed(&q, 4, Limits::default()).unwrap();
    assert_eq!(g.rules().collect::<Vec<_>>(), [Interleaved, FoldBeforeMap]);
    let p = g.extract(Objective::Cpu, Constraints::default()).unwrap();
    assert_eq!(
        p.expression.execute_with_trace().1.map_folds[0].chosen,
        MapFoldOrder::FoldThenMap
    );
    let q = rows(&xs)
        .map(|&x| x)
        .map_with(Scale(3))
        .reduce_with(WrappingProduct);
    assert_eq!(check(&q), 2);
    let q = rows(&["ab", "β", "あ"])
        .map(|s| s.to_string())
        .reduce_with(Concat)
        .map_with(Utf8Bytes);
    assert_eq!(check(&q), 3);
    let g = Auto.saturate_typed(&q, 3, Limits::default()).unwrap();
    assert_eq!(
        g.rules().collect::<Vec<_>>(),
        [OrderedBlocks, MapBeforeFold]
    );
    let q = rows::<u64>(&[])
        .map(|&x| x)
        .map_with(Scale(0))
        .reduce_with(WrappingSum);
    check(&q);
}

#[test]
fn heterogeneous_join_group_and_fusion() {
    let xs = [(1, "a"), (2, "β"), (1, "a")];
    let ys = [(2, 10u64), (1, 11), (1, 12)];
    let hint = PredicateCost {
        work: 1,
        rejects: 200,
    };
    let q = rows(&xs)
        .restrict_independent(hint, |x| x.0 > 0)
        .restrict_independent(hint, |x| !x.1.is_empty())
        .join(rows(&ys), |x| x.0, |y| y.0)
        .group_by(|(x, _)| x.1)
        .fold_groups(String::new(), |a, (_, y)| a + &y.1.to_string());
    assert_eq!(check(&q), 18);
    let q = rows(&xs).join_eq(rows(&ys), |x| x.0, |y| y.0);
    assert_eq!(check(&q), 2);
    let q = rows(&xs)
        .restrict(|x| x.0 > 0)
        .restrict(|x| 10 / x.0 > 1)
        .map(|x| x.1)
        .fold(String::new(), |a, s| a + s);
    assert_eq!(check(&q), 4);
}

#[test]
fn budgets_and_planning_without_execution() {
    let calls = std::cell::Cell::new(0);
    let q = rows(&[1, 2, 3])
        .map(|x| {
            calls.set(calls.get() + 1);
            x * 2
        })
        .fold(0, |a, x| a + x);
    assert!(matches!(
        Auto.saturate_typed(
            &q,
            3,
            Limits {
                expressions: 1,
                ..Default::default()
            }
        ),
        Err(Error::ExpressionLimit)
    ));
    let g = Auto.saturate_typed(&q, 3, Limits::default()).unwrap();
    assert!(matches!(
        g.extract(
            Objective::Cpu,
            Constraints {
                cpu: Some(0),
                ..Default::default()
            }
        ),
        Err(Error::Infeasible)
    ));
    let p = g.extract(Objective::Cpu, Constraints::default()).unwrap();
    assert_eq!(calls.get(), 0);
    assert_eq!(p.expression.execute(), [12]);
    assert_eq!(calls.get(), 3);
}

#[test]
fn group_keys_and_singletons_prove_order_without_declaring_a_law() {
    let q = rows(&[3, 1, 3, 2, 1]).group_by(|x| **x).sort().distinct();
    assert_eq!(check(&q), 8);
    let q = rows(&[3, 1, 3, 2, 1]).count().sort().distinct();
    assert_eq!(check(&q), 4);
}

#[test]
fn dependency_edges() {
    let a = [2u8, 1, 2, 4];
    let b = [(1u8, "a"), (2, "b"), (2, "a"), (2, "b")];
    let c = ["b", "a", "b"];
    let ab = || rows(&a).join(rows(&b), |x| **x, |y| y.0);
    let l = ab().restrict_on(left(|x: &&u8| **x == 2));
    let r = ab().restrict_on(right(|x: &&(u8, &str)| x.1 == "b"));
    let chain = ab().join_on(rows(&c), right(|x: &&(u8, &str)| x.1.to_owned()), |z| {
        (**z).to_owned()
    });
    assert!(
        Auto.saturate_typed(&l, 4, Limits::default())
            .unwrap()
            .rules()
            .any(|x| x == PushLeft)
    );
    assert!(
        Auto.saturate_typed(&r, 4, Limits::default())
            .unwrap()
            .rules()
            .any(|x| x == PushRight)
    );
    assert!(
        Auto.saturate_typed(&chain, 4, Limits::default())
            .unwrap()
            .rules()
            .any(|x| x == Reassociate)
    );
    assert_eq!(check(&l), 4);
    assert_eq!(check(&r), 4);
    assert_eq!(check(&chain), 4);
    assert_eq!(chain.execute().len(), 11);
    let opaque = ab().restrict(|(a, b)| **a == b.0);
    assert_eq!(check(&opaque), 3);
}

#[test]
fn finite_dependencies() {
    use persist_collections::logical::typed::attributes::*;
    let a = [vec![1], vec![1], vec![2]];
    let b = [vec![2, 10, 4], vec![1, 3, 1], vec![1, 3, 2]];
    let c = [vec![4], vec![2], vec![1]];
    let eq = |i, j| column::<i32>(i).zip(column(j)).map(|(x, y)| x == y);
    let f = column::<i32>(1).zip(column(2)).map(|(x, y)| x + y);
    let p = column::<i32>(0).zip(column(1)).map(|(x, y)| x + y >= 8);
    let sub = p.compose(&[f.clone(), column(1)]).unwrap();
    assert_eq!(sub.dependencies(), &[1, 2].into());
    let bc = Relation::rows(3, &b)
        .unwrap()
        .join(Relation::rows(1, &c).unwrap(), eq(2, 3))
        .unwrap()
        .map(vec![column(0), f, column(1)])
        .unwrap();
    let base = Relation::rows(1, &a)
        .unwrap()
        .join(bc, eq(0, 1))
        .unwrap()
        .restrict(eq(0, 1))
        .unwrap()
        .map(vec![column(2), column(3)])
        .unwrap();
    let q = base.restrict(p).unwrap().plan();
    assert_eq!(q.execute(), vec![vec![5, 3], vec![5, 3], vec![14, 10]]);
    assert_eq!(check(&q), 6);
    let g = Auto.saturate_typed(&q, 3, Limits::default()).unwrap();
    assert!(g.rules().any(|r| r == PushThrough(5)));
    let blocked = Relation::rows(1, &a)
        .unwrap()
        .join(Relation::rows(1, &a).unwrap(), constant(true))
        .unwrap()
        .restrict(eq(0, 1))
        .unwrap()
        .plan();
    assert_eq!(check(&blocked), 1);
    assert!(matches!(
        Relation::rows(1, &a).unwrap().restrict(eq(0, 1)),
        Err(SchemaError::Column(1))
    ));
    let empty = Relation::rows(1, &a)
        .unwrap()
        .join(Relation::rows(1, &a).unwrap(), constant(true))
        .unwrap()
        .restrict(constant(false))
        .unwrap()
        .restrict(constant(true))
        .unwrap()
        .plan();
    assert_eq!(check(&empty), 6);
    assert!(empty.execute().is_empty());
}

#[test]
fn shifted_repeated_occurrences() {
    use persist_collections::logical::typed::attributes::*;
    let data = [vec![1u8], vec![2], vec![1]];
    let base = || Relation::rows(1, &data).unwrap();
    let branch = || {
        base()
            .map(vec![column(0)])
            .unwrap()
            .restrict(column(0).map(|x| x == 1))
            .unwrap()
    };
    let q = branch()
        .join(branch(), constant(true))
        .unwrap()
        .restrict(column(1).map(|x| x == 1))
        .unwrap()
        .restrict(column(0).map(|x| x == 1))
        .unwrap()
        .plan();
    assert_eq!(q.execute(), vec![vec![1, 1]; 4]);
    assert_eq!(check(&q), 80);
    let wide = [vec![3u8; 130]];
    let q = Relation::rows(130, &wide)
        .unwrap()
        .map(vec![column(129)])
        .unwrap()
        .restrict(column(0).map(|v| v > 1))
        .unwrap()
        .plan()
        .count();
    assert_eq!(check(&q), 2);
    assert_eq!(q.execute(), vec![1]);
    assert!(matches!(Relation::rows(2, &wide), Err(SchemaError::Width)));
}

#[test]
fn fd_closure_and_elimination() {
    use persist_collections::logical::typed::attributes::*;
    let data = [vec![2, 12, 102], vec![1, 11, 101]];
    let table = CheckedRows::new(3, &data)
        .unwrap()
        .with_fd(&[1], &[2])
        .unwrap()
        .with_fd(&[0], &[1])
        .unwrap()
        .with_key(&[2])
        .unwrap();
    assert!(table.is_unique(&[0]).unwrap());
    let projected = table.project(&[0]).unwrap().distinct();
    assert_eq!(check(&projected), 2);
    let groups = table.group_by(&[0]).unwrap();
    assert_eq!(check(&groups), 2);
    assert_eq!(groups.execute()[0].0, vec![1]);
    let ls = [vec![1], vec![2], vec![1]];
    let left = CheckedRows::new(1, &ls).unwrap();
    let j = left
        .join_project(&table, &[0], &[0], vec![column(0).map(|x: i32| x + 1)])
        .unwrap();
    assert_eq!(check(&j), 2);
    assert_eq!(j.execute(), vec![vec![2], vec![3], vec![2]]);
    assert!(
        Auto.saturate_typed(&j, 8, Limits::default())
            .unwrap()
            .rules()
            .any(|x| x == SkipJoin)
    );
    let right = left
        .join_project(&table, &[0], &[0], vec![column(2)])
        .unwrap();
    assert_eq!(check(&right), 1);
    let miss = [vec![3]];
    let missing = CheckedRows::new(1, &miss)
        .unwrap()
        .join_project(&table, &[0], &[0], vec![column(0)])
        .unwrap();
    assert_eq!(check(&missing), 1);
    assert!(missing.execute().is_empty());
    let dup = [vec![1, 2], vec![1, 2]];
    let raw = || CheckedRows::new(2, &dup).unwrap();
    assert!(matches!(
        raw().with_key(&[0]),
        Err(SchemaError::DuplicateKey)
    ));
    let repeated = raw().with_fd(&[0], &[1]).unwrap();
    assert_eq!(check(&repeated.project(&[0]).unwrap().distinct()), 1);
    assert_eq!(check(&repeated.group_by(&[0]).unwrap()), 1);
    let many = repeated
        .join_project(&repeated, &[0], &[0], vec![column(0)])
        .unwrap();
    assert_eq!(check(&many), 1);
    assert_eq!(many.execute().len(), 4);
    assert!(matches!(
        CheckedRows::new(3, &data).unwrap().with_fd(&[], &[1]),
        Err(SchemaError::InvalidDependency)
    ));
}

#[test]
fn catalog_inference() {
    use persist_collections::logical::typed::attributes::{
        Catalog, Columns, Constraint::*, SchemaError, column,
    };
    let x = [vec![2, 7, 22], vec![1, 7, 21]];
    let y = [vec![1, 7], vec![2, 7]];
    let z = [vec![1, 7, 11], vec![2, 7, 12]];
    let k = |i| Columns(i, vec![0, 1]);
    let c = Catalog::new(
        vec![(3, &x), (2, &y), (3, &z)],
        [
            Included(k(0), k(1)),
            Included(k(1), k(0)),
            Included(k(1), k(2)),
            Range {
                table: 2,
                column: 1,
                low: 6,
                high: 7,
            },
            Range {
                table: 1,
                column: 1,
                low: 7,
                high: 9,
            },
            Functional {
                table: 0,
                from: vec![0, 1],
                to: vec![2],
            },
            Unique(Columns(0, vec![2])),
            Unique(Columns(2, vec![2])),
            Functional {
                table: 2,
                from: vec![0, 1],
                to: vec![2],
            },
        ],
    )
    .unwrap();
    assert_eq!(c.bounds(0, 1).unwrap(), Some(&(7, 7)));
    assert!(c.table(0).unwrap().is_unique(&[0]).unwrap());
    assert_eq!(
        check(&c.table(0).unwrap().project(&[0]).unwrap().distinct()),
        2
    );
    assert_eq!(check(&c.table(0).unwrap().group_by(&[0]).unwrap()), 2);
    assert!(c.included(&k(0), &k(2)).unwrap());
    assert!(!c.included(&k(0), &Columns(2, vec![1, 0])).unwrap());
    assert_eq!(
        check(&c.join_project(&k(0), &k(2), vec![column(0)]).unwrap()),
        2
    );
    assert_eq!(
        check(&c.join_project(&k(0), &k(2), vec![column(4)]).unwrap()),
        1
    );
    assert_eq!(check(&c.restrict_range(0, 1, 7, 7).unwrap()), 2);
    assert_eq!(check(&c.restrict_range(0, 1, 8, 9).unwrap()), 2);
    assert_eq!(check(&c.restrict_range(2, 1, 7, 9).unwrap()), 1);
    assert_eq!(check(&c.restrict_range(0, 0, 2, 1).unwrap()), 2);
    assert!(matches!(
        Catalog::new(vec![(3, &x)], [Included(k(0), Columns(0, vec![1, 0]))]),
        Err(SchemaError::InvalidInclusion)
    ));
    assert!(matches!(
        Catalog::new(
            vec![(3, &x)],
            [Range {
                table: 0,
                column: 1,
                low: 8,
                high: 10
            }]
        ),
        Err(SchemaError::InvalidRange)
    ));
}

#[test]
fn independent_columns_do_not_prove_tuple_coverage() {
    use persist_collections::logical::typed::attributes::{
        Catalog, Columns, Constraint::*, column,
    };
    let x = [vec![1, 2], vec![2, 1]];
    let y = [vec![1, 1], vec![2, 2]];
    let pair = |i| Columns(i, vec![0, 1]);
    let c = Catalog::new(
        vec![(2, &x), (2, &y)],
        [
            Included(Columns(0, vec![0]), Columns(1, vec![0])),
            Included(Columns(0, vec![1]), Columns(1, vec![1])),
            Unique(pair(1)),
        ],
    )
    .unwrap();
    assert!(!c.included(&pair(0), &pair(1)).unwrap());
    let q = c.join_project(&pair(0), &pair(1), vec![column(0)]).unwrap();
    assert!(q.execute().is_empty());
    assert_eq!(check(&q), 1);
    let empty = Catalog::<i32>::new(
        vec![(1, &[])],
        [
            Range {
                table: 0,
                column: 0,
                low: 1,
                high: 2,
            },
            Range {
                table: 0,
                column: 0,
                low: 3,
                high: 4,
            },
        ],
    )
    .unwrap();
    assert_eq!(check(&empty.restrict_range(0, 0, 1, 4).unwrap()), 3);
}

#[test]
fn recursive_constraints() {
    use persist_collections::logical::typed::attributes::{
        Catalog, Columns, Constraint::*, column,
    };
    let x = [vec![2, 7, 12], vec![1, 7, 11], vec![1, 8, 11]];
    let y = [vec![11, 4], vec![12, 5]];
    let c = Catalog::new(
        vec![(3, &x), (2, &y)],
        [
            Unique(Columns(0, vec![0, 1])),
            Unique(Columns(1, vec![0])),
            Included(Columns(0, vec![2]), Columns(1, vec![0])),
            Range {
                table: 1,
                column: 1,
                low: 4,
                high: 5,
            },
        ],
    )
    .unwrap();
    let base = || {
        c.query(0)
            .unwrap()
            .restrict_range(1, 7, 7)
            .unwrap()
            .restrict(column(0).map(|v| v > 0))
            .unwrap()
            .map(vec![column(2), column(0), column(0).map(|x| x % 2)])
            .unwrap()
    };
    assert!(base().inferred().is_unique(&[1]).unwrap());
    assert!(!base().inferred().is_unique(&[2]).unwrap());
    assert!(base().inferred().determines(&[1], &[2]).unwrap());
    let join = || base().join(c.query(1).unwrap(), &[0], &[0]).unwrap();
    assert!(join().inferred().is_unique(&[1]).unwrap());
    let q = join()
        .restrict_range(4, 3, 5)
        .unwrap()
        .group_by(&[1], 0, |a, r| a + r[4])
        .unwrap()
        .distinct()
        .fold(0, |a, r| a + r[1])
        .distinct()
        .plan();
    assert_eq!(q.execute(), vec![vec![9]]);
    assert_eq!(check(&q), 16);
    let q = join().map(vec![column(1)]).unwrap().distinct().plan();
    assert_eq!(check(&q), 4);
    let filtered = base()
        .join(
            c.query(1).unwrap().restrict_range(1, 4, 4).unwrap(),
            &[0],
            &[0],
        )
        .unwrap()
        .map(vec![column(1)])
        .unwrap()
        .plan();
    assert_eq!(check(&filtered), 1);
    assert_eq!(filtered.execute(), vec![vec![1]]);
    let q = join()
        .distinct()
        .restrict_range(4, 8, 9)
        .unwrap()
        .group_by(&[1], 0, |a, _| a + 1)
        .unwrap()
        .fold(42, |a, _| a + 1)
        .distinct()
        .plan();
    assert_eq!(q.execute(), vec![vec![42]]);
    check(&q);
    let q = c
        .query(1)
        .unwrap()
        .join(c.query(0).unwrap(), &[0], &[2])
        .unwrap()
        .map(vec![column(0)])
        .unwrap()
        .distinct()
        .plan();
    assert_eq!(check(&q), 1);
    assert_eq!(q.execute(), vec![vec![11], vec![12]]);
}

#[test]
fn self_join_occurrences_and_empty_fold() {
    use persist_collections::logical::typed::attributes::{
        Catalog, Columns, Constraint::*, SchemaError, column,
    };
    let rows = [vec![1, 9], vec![2, 9]];
    let catalog = || Catalog::new(vec![(2, &rows)], [Unique(Columns(0, vec![0]))]).unwrap();
    let c = catalog();
    let other = catalog();
    let scan = || c.query(0).unwrap();
    assert!(matches!(
        scan().join(other.query(0).unwrap(), &[0], &[0]),
        Err(SchemaError::DifferentCatalog)
    ));
    let pairs = scan().join(scan(), &[1], &[1]).unwrap();
    assert!(pairs.inferred().is_unique(&[0, 2]).unwrap());
    assert!(!pairs.inferred().is_unique(&[0]).unwrap());
    let q = pairs
        .map(vec![column(0), column(2)])
        .unwrap()
        .distinct()
        .plan();
    assert_eq!(q.execute().len(), 4);
    assert_eq!(check(&q), 2);
    let empty = scan().restrict_range(0, 3, 1).unwrap();
    assert!(empty.inferred().known_empty());
    let folded = empty.fold(8, |a, _| a + 1);
    assert!(!folded.inferred().known_empty());
    assert!(folded.inferred().is_unique(&[]).unwrap());
    let q = folded.distinct().plan();
    assert_eq!(q.execute(), vec![vec![8]]);
    assert_eq!(check(&q), 4);
}

#[test]
fn abstract_composition() {
    use persist_collections::logical::typed::attributes::{
        Catalog, Inferred, SchemaError,
        analysis::{self as ai, Cardinality as C, Transfer},
        column,
    };
    let program = ai::range(1, 7, 7)
        .then(ai::map(&[column(1), column(0)]))
        .pair(ai::identity())
        .then(ai::join(&[0], &[0]))
        .then(ai::group_by(&[2]));
    let out = program
        .run((Inferred::unknown(2), Inferred::unknown(1)))
        .unwrap();
    assert_eq!(out.bounds(0).unwrap(), Some(&(7, 7)));
    assert_eq!(out.cardinality(), C::AT_MOST_ONE);
    assert!(out.is_unique(&[]).unwrap());
    assert!(matches!(
        program.run((Inferred::unknown(1), Inferred::unknown(1))),
        Err(SchemaError::Column(1))
    ));
    let empty = ai::range(0, 1, 2)
        .then(ai::range(0, 3, 4))
        .run(Inferred::unknown(1))
        .unwrap();
    assert_eq!(empty.cardinality(), C::EMPTY);
    assert_eq!(ai::fold().run(empty).unwrap().cardinality(), C::ONE);
    let data = [vec![1, 7], vec![2, 8]];
    let right = [vec![7]];
    let c = Catalog::new(vec![(2, &data), (1, &right)], []).unwrap();
    let l = c.query(0).unwrap();
    let r = c.query(1).unwrap();
    let expected = program
        .run((l.inferred().clone(), r.inferred().clone()))
        .unwrap();
    let q = l
        .restrict_range(1, 7, 7)
        .unwrap()
        .map(vec![column(1), column(0)])
        .unwrap()
        .join(r, &[0], &[0])
        .unwrap()
        .group_by(&[2], 0, |a, _| a + 1)
        .unwrap();
    assert_eq!(q.inferred().cardinality(), expected.cardinality());
    assert_eq!(q.inferred().bounds(0), expected.bounds(0));
    check(&q.distinct().plan());
    let q = c
        .query(1)
        .unwrap()
        .map(vec![column(0).map(|_| 0)])
        .unwrap()
        .distinct()
        .plan();
    assert_eq!(check(&q), 2);
}

#[test]
fn cardinality_lattice() {
    use persist_collections::logical::typed::attributes::analysis::Cardinality as C;
    let mut states = vec![C::BOTTOM];
    for v in [C::EMPTY, C::ONE, C::MANY] {
        states.extend(states.clone().into_iter().map(|x| x.join(v)))
    }
    for &a in &states {
        for &b in &states {
            assert_eq!(a.refines(b), a.join(b) == b);
            for &c in &states {
                assert_eq!(a.join(b).refines(c), a.refines(c) && b.refines(c));
                assert_eq!(c.refines(a.meet(b)), c.refines(a) && c.refines(b));
                if a.refines(b) {
                    assert!(a.filtered().refines(b.filtered()));
                    assert!(a.grouped().refines(b.grouped()));
                    assert!(a.folded().refines(b.folded()));
                    assert!(a.paired(c).refines(b.paired(c)));
                }
            }
        }
    }
}

#[test]
fn reduced_domains() {
    use persist_collections::logical::typed::attributes::{
        FunctionalDependency, analysis::Cardinality as C, domain::*,
    };
    fn laws<D: Lattice + std::fmt::Debug>(states: &[D]) {
        for a in states {
            for b in states {
                assert_eq!(a.meet(b), b.meet(a));
                assert_eq!(a.join(b), b.join(a));
                assert_eq!(a.join(&a.meet(b)), *a);
                assert_eq!(a.meet(&a.join(b)), *a);
                for c in states {
                    assert_eq!(a.meet(&b.meet(c)), a.meet(b).meet(c));
                    assert_eq!(a.join(&b.join(c)), a.join(b).join(c));
                }
            }
        }
    }
    laws(&[
        Interval::any(),
        Interval::empty(),
        Interval::closed(-1, 2),
        Interval::closed(1, 4),
        Interval::closed(5, 5),
    ]);
    let mut p = Product::<i32>::top();
    p.supports.0.insert(Reads {
        inputs: [0].into(),
        output: 1,
    });
    p.fds.0.insert(FunctionalDependency {
        determinant: [1].into(),
        dependent: [2].into(),
    });
    p.keys.0.insert([2].into());
    let mut q = Product::top();
    q.inclusions.0.insert(Inclusion(vec![(0, 3)]));
    q.inclusions.0.insert(Inclusion(vec![(3, 4)]));
    q.ranges.constrain(4, Interval::closed(7, 7));
    let raw = p.meet(&q);
    let reduced = raw.clone().reduce();
    let facts = reduced.facts();
    assert_eq!(facts.card, C::AT_MOST_ONE);
    assert!(facts.refines(&raw));
    assert_eq!(facts.ranges.get(0), Interval::closed(7, 7));
    assert_eq!(facts.clone().reduce(), reduced);
    assert_eq!(p.clone().reduce().meet(&q.clone().reduce()), reduced);
    let mut impossible = raw.clone();
    impossible.card = C::MANY;
    assert_eq!(impossible.clone().reduce().facts().card, C::BOTTOM);
    let mut empty = Product::top();
    empty.ranges.constrain(4, Interval::closed(4, 3));
    assert_eq!(empty.clone().reduce().facts().card, C::EMPTY);
    let a = [Product::top(), p, q, raw, impossible, empty];
    laws(&a);
    laws(&a.map(Product::reduce));
}
#[test]
fn repeated_equality_reaches_fixed_point() {
    use persist_collections::logical::typed::attributes::{
        Catalog, Constraint::*, analysis::Cardinality as C,
    };
    let a = [vec![7, 1], vec![7, 2]];
    let b = [vec![7, 7], vec![8, 7]];
    let c = Catalog::new(
        vec![(2, &a), (2, &b)],
        [Range {
            table: 1,
            column: 1,
            low: 7,
            high: 7,
        }],
    )
    .unwrap();
    for right in [[0, 1], [1, 0]] {
        let j = c
            .query(0)
            .unwrap()
            .join(c.query(1).unwrap(), &[0, 0], &right)
            .unwrap();
        assert_eq!(j.inferred().bounds(2).unwrap(), Some(&(7, 7)));
        let q = j.restrict_range(2, 8, 9).unwrap();
        assert_eq!(q.inferred().cardinality(), C::EMPTY);
        assert_eq!(check(&q.plan()), 2);
    }
}

#[test]
fn inductive_solver() {
    use persist_collections::logical::typed::attributes::{domain::*, fixed::*};
    let point = |n: i32| {
        let mut p = Product::top();
        p.ranges.constrain(0, Interval::closed(0, n));
        p.reduce()
    };
    let policy = Policy {
        delay: 0,
        ascending: 4,
        narrowing: 5,
    };
    let unbounded = solve(
        point(0),
        |a| match a.facts().ranges.get(0).endpoints() {
            Some((_, n)) => point(n.saturating_add(1)),
            None => Product::top().reduce(),
        },
        policy,
    );
    assert_eq!(unbounded.invariant.facts().ranges.get(0), Interval::any());
    assert_eq!(unbounded.report.widenings, 1);
    assert!(!unbounded.report.fallback);
    // A non-monotone callback suggests [0,1] from top but escapes on recheck.
    let rejected = solve(
        point(0),
        |a| {
            if a.facts().ranges.get(0) == Interval::any() {
                point(1)
            } else {
                point(2)
            }
        },
        policy,
    );
    assert_eq!(rejected.report.narrowings, 0);
    assert_eq!(rejected.invariant.facts().ranges.get(0), Interval::any());
    let fallback = solve(
        point(0),
        |_| point(1),
        Policy {
            ascending: 1,
            ..policy
        },
    );
    assert!(fallback.report.fallback);
    assert_eq!(fallback.invariant, Product::top().reduce());
}

#[test]
fn recursive_reachability() {
    use persist_collections::logical::typed::attributes::{Catalog, fixed::Policy};
    let edges = [vec![0, 1], vec![1, 2], vec![2, 0], vec![0, 1], vec![2, 2]];
    let c = Catalog::new(vec![(2, &edges)], []).unwrap();
    let p = Policy {
        delay: 0,
        ..Policy::default()
    };
    let (flow, report) = c.reachable(0, 0, 1, 0, p).unwrap();
    assert_eq!(report.widenings, 1);
    assert_eq!(report.narrowings, 1);
    assert_eq!(flow.inferred().bounds(0).unwrap(), Some(&(0, 2)));
    let q = flow.restrict_range(0, 0, 2).unwrap().distinct().plan();
    assert_eq!(q.execute(), vec![vec![0], vec![1], vec![2]]);
    assert_eq!(check(&q), 8);
    let (flow, report) = c
        .reachable(0, 0, 1, 0, Policy { ascending: 0, ..p })
        .unwrap();
    assert!(report.fallback);
    let q = flow.restrict_range(0, 2, 4).unwrap().plan();
    assert_eq!(check(&q), 2);
    assert_eq!(q.execute(), vec![vec![2]]);
    let empty = Catalog::<i32>::new(vec![(2, &[])], []).unwrap();
    assert_eq!(
        empty.reachable(0, 0, 1, 42, p).unwrap().0.plan().execute(),
        vec![vec![42]]
    );
}

#[test]
fn all_three_vertex_graphs() {
    use persist_collections::logical::typed::attributes::{Catalog, fixed::Policy};
    for bits in 0..512 {
        let edges: Vec<_> = (0..9)
            .filter(|i| bits & (1 << i) != 0)
            .map(|i| vec![i / 3, i % 3])
            .collect();
        let c = Catalog::new(vec![(2, &edges)], []).unwrap();
        for seed in 0..3 {
            let mut vertices = vec![seed];
            for _ in 0..3 {
                for edge in &edges {
                    if vertices.contains(&edge[0]) && !vertices.contains(&edge[1]) {
                        vertices.push(edge[1])
                    }
                }
            }
            vertices.sort();
            let expected: Vec<_> = vertices.into_iter().map(|v| vec![v]).collect();
            for delay in [0, 3] {
                let (flow, r) = c
                    .reachable(
                        0,
                        0,
                        1,
                        seed,
                        Policy {
                            delay,
                            ..Policy::default()
                        },
                    )
                    .unwrap();
                assert!(!r.fallback);
                let &(l, h) = flow.inferred().bounds(0).unwrap().unwrap();
                assert!(expected.iter().all(|v| (l..=h).contains(&v[0])));
                let q = flow.restrict_range(0, l, h).unwrap().plan();
                assert_eq!(q.execute(), expected);
                Auto.saturate_typed(&q, 3, Limits::default())
                    .unwrap()
                    .visit(|e| assert_eq!(e.execute(), expected));
            }
        }
    }
}

#[test]
fn feedback_through_cyclic_inclusions() {
    use persist_collections::logical::typed::attributes::{domain::*, fixed::*};
    let bounds = |hi| {
        let mut p = Product::top();
        p.inclusions.0.insert(Inclusion(vec![(0, 1)]));
        p.inclusions.0.insert(Inclusion(vec![(1, 0)]));
        if let Some(h) = hi {
            p.ranges.constrain(0, Interval::closed(0u32, h));
        }
        p.reduce()
    };
    let solution = solve(
        bounds(Some(0)),
        |a| {
            let upper = a
                .facts()
                .ranges
                .get(1)
                .endpoints()
                .map_or(50, |(_, v)| v.saturating_add(1).min(50));
            bounds(Some(upper))
        },
        Policy::default(),
    );
    assert!(!solution.report.fallback);
    assert!(solution.report.widenings > 0 && solution.report.narrowings > 0);
    for i in [0, 1] {
        assert_eq!(
            solution.invariant.facts().ranges.get(i),
            Interval::closed(0, 50)
        );
    }
}

#[test]
fn compositional_mu() {
    use persist_collections::logical::typed::{mu, recursion::variable};
    let inc = variable::<u8>()
        .restrict(|x| *x < 8)
        .map(|x| u16::from(x) + 1)
        .then(variable::<u16>().map(|x| x as u8));
    let branch = variable::<u8>().expand(|x| vec![x, 99, x]);
    let q = mu((0..=5).collect(), [1, 3].into(), inc.union(branch)).unwrap();
    assert_eq!(q.execute(), vec![1, 2, 3, 4, 5]);
    assert_eq!(check(&q), 2);
    assert_eq!(check(&q.distinct().sort()), 8);
    assert!(mu([0].into(), [1].into(), variable::<u8>()).is_err());
    let empty = mu([0].into(), [].into(), variable::<u8>()).unwrap();
    assert!(empty.execute().is_empty());
    assert_eq!(check(&empty), 2);
}

#[test]
fn nonlinear_mu_keeps_old_new_pairs() {
    use persist_collections::logical::typed::{mu, recursion::variable};
    let x = || variable::<(u8, u8)>();
    let compose = x().join(x(), |&(a, b), &(c, d)| (b == c).then_some((a, d)));
    let domain = (0..4).flat_map(|a| (0..4).map(move |b| (a, b))).collect();
    let q = mu(domain, [(0, 1), (1, 2), (2, 3)].into(), compose).unwrap();
    assert_eq!(
        q.execute(),
        vec![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    );
    assert_eq!(check(&q), 1);
    assert!(
        !Auto
            .saturate_typed(&q, 4, Limits::default())
            .unwrap()
            .rules()
            .any(|x| x == DeltaMu)
    );
}

#[test]
fn nu_cycles_and_invariants() {
    use persist_collections::logical::typed::{nu, recursion::variable};
    use std::collections::BTreeSet;
    let u: BTreeSet<usize> = (0..3).collect();
    let pairs: BTreeSet<_> = (0..3).flat_map(|a| (0..3).map(move |b| (a, b))).collect();
    for bits in 0..512 {
        let edge = |a: usize, b: usize| bits & (1 << (3 * a + b)) != 0;
        let mut paths = [[false; 3]; 3];
        for (i, row) in paths.iter_mut().enumerate() {
            for (j, v) in row.iter_mut().enumerate() {
                *v = edge(i, j)
            }
        }
        for k in 0..3 {
            for i in 0..3 {
                for j in 0..3 {
                    paths[i][j] |= paths[i][k] && paths[k][j];
                }
            }
        }
        let next = |i| {
            (0..3)
                .filter(|&j| edge(i, j))
                .map(|j| (i, j))
                .collect::<Vec<_>>()
        };
        let start = variable::<usize>().expand(next);
        let extend = variable::<(usize, usize)>()
            .expand(|(i, j)| next(j).into_iter().map(|(_, k)| (i, k)).collect());
        let cycles = nu(
            u.clone(),
            start
                .least(pairs.clone(), extend)
                .restrict(|(a, b)| a == b)
                .map(|(a, _)| a),
        );
        let expected: Vec<_> = (0..3).filter(|&i| paths[i][i]).collect();
        assert_eq!(cycles.execute(), expected);
        assert_eq!(check(&cycles), 2);
        let pre = || variable::<usize>().expand(|v| (0..3).filter(|&x| edge(x, v)).collect());
        let live = nu(u.clone(), pre());
        let reaches: Vec<_> = (0..3)
            .filter(|&i| expected.iter().any(|&j| paths[i][j]))
            .collect();
        assert_eq!(live.execute(), reaches);
        assert_eq!(check(&live), 2);
        // All successors stay safe. A safe sink satisfies this vacuously.
        let safe = nu(u.clone(), pre().dual(u.clone()).restrict(|&x| x != 2));
        let invariant: Vec<_> = (0..2).filter(|&i| !paths[i][2]).collect();
        assert_eq!(safe.execute(), invariant);
        assert_eq!(check(&safe), 2);
    }
}

#[test]
fn nested_greatest_in_mu() {
    use persist_collections::logical::typed::{mu, nu, recursion::variable};
    let step = variable::<u8>()
        .greatest([1, 2, 3].into(), variable().restrict(|&v| v < 3))
        .map(|v| v + 1);
    let q = mu([1, 2, 3, 4].into(), [1].into(), step).unwrap();
    assert_eq!(q.execute(), vec![1, 2, 3]);
    assert_eq!(check(&q), 1);
    let q = nu([1u8, 2].into(), variable().map(|x| x + 1));
    assert!(q.execute().is_empty());
    assert!(
        Auto.saturate_typed(&q, 2, Limits::default())
            .unwrap()
            .rules()
            .any(|x| x == DualNu)
    );
    assert_eq!(check(&q), 2);
    assert_eq!(check(&nu([].into(), variable::<u8>())), 2);
    let q = nu([3, 2, 1].into(), variable::<u8>()).distinct().sort();
    assert_eq!(q.execute(), vec![1, 2, 3]);
    assert_eq!(check(&q), 8);
}

#[test]
fn modal_truth_tables() {
    use persist_collections::logical::typed::modal::Model;
    use std::collections::BTreeSet;
    fn closure(mut a: [[bool; 3]; 3]) -> [[bool; 3]; 3] {
        for k in 0..3 {
            for i in 0..3 {
                for j in 0..3 {
                    a[i][j] |= a[i][k] && a[k][j]
                }
            }
        }
        a
    }
    fn compare<E: Expression<Item = usize>>(q: &Plan<E>, test: impl Fn(usize) -> bool) {
        let expected: Vec<_> = (0..3).filter(|&i| test(i)).collect();
        assert_eq!(q.execute(), expected);
        Auto.saturate_typed(q, 3, Limits::default())
            .unwrap()
            .visit(|e| assert_eq!(e.execute(), expected));
    }
    for bits in 0..512 {
        let edge = |i: usize, j: usize| bits & (1 << (3 * i + j)) != 0;
        let edges = (0..9).map(|i| (i / 3, i % 3)).filter(|&(i, j)| edge(i, j));
        let model = Model::new((0..3).collect(), edges).unwrap();
        let path = closure(std::array::from_fn(|i| std::array::from_fn(|j| edge(i, j))));
        for mask in 0..8 {
            let p = |i: usize| mask & (1 << i) != 0;
            let goal: BTreeSet<_> = (0..3).filter(|&i| p(i)).collect();
            let avoid = closure(std::array::from_fn(|i| {
                std::array::from_fn(|j| edge(i, j) && !p(i) && !p(j))
            }));
            let dia = model.diamond().apply(&goal);
            let all = model.box_all().apply(&goal);
            assert_eq!(
                model.diamond().intersection(model.box_all()).apply(&goal),
                &dia & &all
            );
            for i in 0..3 {
                assert_eq!(dia.contains(&i), (0..3).any(|j| edge(i, j) && p(j)));
                assert_eq!(all.contains(&i), (0..3).all(|j| !edge(i, j) || p(j)));
            }
            compare(&model.reachable(goal.clone()).unwrap(), |i| {
                (0..3).any(|j| p(j) && (i == j || path[i][j]))
            });
            compare(&model.safe(goal.clone()).unwrap(), |i| {
                p(i) && (0..3).all(|j| !path[i][j] || p(j))
            });
            compare(&model.live(goal.clone()).unwrap(), |i| {
                p(i) || !(0..3).any(|j| {
                    (i == j || avoid[i][j]) && (avoid[j][j] || !(0..3).any(|k| edge(j, k)))
                })
            });
            compare(&model.fair(goal).unwrap(), |i| {
                (0..3).any(|j| p(j) && path[i][j] && path[j][j])
            });
        }
    }
}
#[test]
fn modal_boundaries() {
    use persist_collections::logical::typed::{modal::Model, mu};
    assert!(Model::new([0].into(), [(0, 1)]).is_err());
    let m = Model::new([0, 1].into(), [(0, 1)]).unwrap();
    assert!(m.fair([2].into()).is_err());
    assert!(m.safe([2].into()).is_err());
    assert!(m.live([2].into()).is_err());
    assert!(m.reachable([2].into()).is_err());
    let q = mu(m.states().clone(), [].into(), m.box_all()).unwrap();
    assert_eq!(q.execute(), vec![0, 1]);
    assert_eq!(check(&q), 1);
    assert!(m.live([0].into()).unwrap().execute() == vec![0]);
    assert_eq!(check(&m.fair([1].into()).unwrap()), 2);
}

#[test]
fn ctl_maximal_paths() {
    use persist_collections::logical::typed::modal::{Model, ctl::Formula::*};
    use std::collections::BTreeSet;
    let u: BTreeSet<usize> = (0..3).collect();
    let set = |mask: usize| {
        (0..3)
            .filter(|i| mask & (1 << i) != 0)
            .collect::<BTreeSet<usize>>()
    };
    let atom = |s: &BTreeSet<usize>| Box::new(Atom(s.clone()));
    for bits in 0usize..512 {
        let edges = (0..9)
            .filter(|k| bits & (1 << k) != 0)
            .map(|k| (k / 3, k % 3));
        let m = Model::new(u.clone(), edges).unwrap();
        let successors = |i: usize| set(bits >> (3 * i));
        for pm in 0..8 {
            let p = set(pm);
            let eval = |f| m.ctl(&f).unwrap();
            assert_eq!(eval(EX(atom(&p))), m.diamond().apply(&p));
            assert_eq!(
                eval(AX(atom(&p))),
                eval(Not(Box::new(EX(atom(&(&u - &p))))))
            );
            assert_eq!(
                eval(EG(atom(&p))),
                eval(Not(Box::new(AF(atom(&(&u - &p))))))
            );
            assert_eq!(
                eval(AG(atom(&p))),
                eval(Not(Box::new(EF(atom(&(&u - &p))))))
            );
            assert_eq!(eval(EF(atom(&p))), eval(EU(atom(&u), atom(&p))));
            assert_eq!(eval(AF(atom(&p))), eval(AU(atom(&u), atom(&p))));
            for qm in 0..8 {
                let q = set(qm);
                // Enumerate paths until success, dead end, or a repeated state.
                fn witness(
                    i: usize,
                    seen: usize,
                    p: usize,
                    q: usize,
                    all: bool,
                    succ: &impl Fn(usize) -> BTreeSet<usize>,
                ) -> bool {
                    let bit = 1 << i;
                    if q & bit != 0 {
                        return true;
                    }
                    if p & bit == 0 || seen & bit != 0 {
                        return false;
                    }
                    let next = succ(i);
                    let visit = |j| witness(j, seen | bit, p, q, all, succ);
                    if all {
                        !next.is_empty() && next.into_iter().all(visit)
                    } else {
                        next.into_iter().any(visit)
                    }
                }
                for (all, f) in [
                    (true, AU(atom(&p), atom(&q))),
                    (false, EU(atom(&p), atom(&q))),
                ] {
                    assert_eq!(
                        eval(f),
                        (0..3)
                            .filter(|&i| witness(i, 0, pm, qm, all, &successors))
                            .collect()
                    );
                }
            }
        }
    }
}

#[test]
fn ctl_nested_and_plans() {
    use persist_collections::logical::typed::modal::{Model, ctl::Formula::*};
    let m = Model::new([0, 1, 2].into(), [(0, 1), (0, 2), (1, 1)]).unwrap();
    let p = || Box::new(Atom([1].into()));
    assert_eq!(m.ctl(&AG(Box::new(EF(p())))).unwrap(), [1].into());
    assert_eq!(
        m.ctl(&And(
            Box::new(Or(p(), Box::new(Not(p())))),
            Box::new(AX(p()))
        ))
        .unwrap(),
        [1, 2].into()
    );
    assert!(m.ctl(&Not(Box::new(Atom([3].into())))).is_err());
    assert!(m.eu([3].into(), [].into()).is_err());
    assert!(m.au([0].into(), [3].into()).is_err());
    assert_eq!(check(&m.eg([0, 2].into()).unwrap()), 2);
    assert_eq!(check(&m.eu([0].into(), [1].into()).unwrap()), 2);
    assert_eq!(check(&m.au([0].into(), [1].into()).unwrap()), 1);
}
