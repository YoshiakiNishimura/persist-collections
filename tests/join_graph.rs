use persist_collections::{
    Auto, GraphError, JoinGraph, JoinStrategy,
    JoinTree::{self, Branch, Leaf},
};

fn trees(mask: usize) -> Vec<JoinTree> {
    if mask.is_power_of_two() {
        return vec![Leaf(mask.trailing_zeros() as usize)];
    }
    let mut out = vec![];
    let mut l = (mask - 1) & mask;
    while l != 0 {
        for a in trees(l) {
            for b in trees(mask ^ l) {
                out.push(a.clone().join(b));
            }
        }
        l = (l - 1) & mask;
    }
    out
}

#[test]
fn cycles_parallel_edges_and_isolated_vertex() -> Result<(), GraphError> {
    let a = [(1, "N", 3), (2, "S", 4), (1, "N", 3), (1, "X", 3)];
    let b = [(1, "N", true), (1, "N", false), (2, "S", true)];
    let c = [(true, 3), (false, 4), (true, 4)];
    let mut g = JoinGraph::new([a.len(), b.len(), c.len(), 2])?;
    g.connect(0, a.map(|x| x.0), 1, b.map(|x| x.0))?;
    g.connect(1, b.map(|x| x.1), 0, a.map(|x| x.1))?;
    g.connect(1, b.map(|x| x.2), 2, c.map(|x| x.0))?;
    g.connect(2, c.map(|x| x.1), 0, a.map(|x| x.2))?;
    let mut expected = vec![];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            for (k, z) in c.iter().enumerate() {
                if x.0 == y.0 && x.1 == y.1 && y.2 == z.0 && z.1 == x.2 {
                    for t in 0..2 {
                        expected.push(vec![i, j, k, t]);
                    }
                }
            }
        }
    }
    assert_eq!(expected.len(), 6);
    let plans = trees(15);
    assert_eq!(plans.len(), 120);
    let mut min = u64::MAX;
    for tree in plans {
        let plan = Auto.graph_with_tree(&g, tree)?;
        min = min.min(plan.estimated_work());
        assert_eq!(plan.positions(), expected);
    }
    let plan = Auto.plan_graph(&g);
    assert_eq!(plan.estimated_work(), min);
    assert_eq!(plan.positions(), expected);
    Ok(())
}

#[test]
fn two_selective_pairs_favor_a_bushy_plan() -> Result<(), GraphError> {
    let mut g = JoinGraph::new([20; 4])?;
    g.connect(0, 0..20, 1, 16..36)?;
    g.connect(1, [true; 20], 2, [true; 20])?;
    g.connect(2, 0..20, 3, 16..36)?;
    let optimal = Auto.plan_graph(&g);
    let chain = Auto.graph_with_tree(&g, Leaf(0).join(Leaf(1)).join(Leaf(2)).join(Leaf(3)))?;
    assert!(
        matches!(optimal.tree(),Branch(l,r) if matches!(**l,Branch(..)) && matches!(**r,Branch(..)))
    );
    assert!(optimal.estimated_work() < chain.estimated_work());
    assert_eq!(optimal.positions(), chain.positions());
    assert_eq!(optimal.positions().len(), 16);
    assert_eq!(optimal.steps()[0].cheapest(), JoinStrategy::Hash);
    Ok(())
}

#[test]
fn malformed_graphs_and_empty_inputs() -> Result<(), GraphError> {
    for n in [0, 1, 11] {
        assert!(matches!(
            JoinGraph::new(vec![1; n]),
            Err(GraphError::InputCount)
        ));
    }
    let mut g = JoinGraph::new([2, 0])?;
    assert_eq!(g.connect(0, [1, 2], 1, [1]), Err(GraphError::ColumnLength));
    assert_eq!(g.connect(0, [1, 2], 0, [1, 2]), Err(GraphError::Endpoint));
    assert_eq!(g.connect(2, [1], 1, []), Err(GraphError::Endpoint));
    for t in [Leaf(0), Leaf(0).join(Leaf(0)), Leaf(0).join(Leaf(2))] {
        assert!(matches!(
            Auto.graph_with_tree(&g, t),
            Err(GraphError::InvalidTree)
        ));
    }
    g.connect(0, [1, 2], 1, [])?;
    assert!(Auto.plan_graph(&g).positions().is_empty());
    Ok(())
}
