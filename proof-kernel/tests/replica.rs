use persist_collections_proof_kernel::replica::*;

#[test]
fn selection_matches_feasible_minimum() {
    for mask in 0..16 {
        for active in 0..4 {
            for scores in [
                [7, 7, 7, 7],
                [9, 5, 5, 8],
                [u64::MAX, 1, 0, 4],
                [u64::MAX; 4],
            ] {
                let fits = |i: usize| mask & (1 << i) != 0;
                let got = (0..4).fold(None, |best, i| {
                    offer(
                        best,
                        i,
                        scores[i],
                        i == active,
                        if fits(i) { 5 } else { 6 },
                        5,
                    )
                });
                let expected = (0..4)
                    .filter(|&i| fits(i))
                    .min_by_key(|&i| (scores[i], i != active))
                    .map(|i| (i, scores[i]));
                assert_eq!(got, expected);
            }
        }
    }
}

#[test]
fn rebase_rollover_and_saturation() {
    let size = 4096 * 8;
    assert_eq!(page(true, size, 8, 1).payload, size);
    assert_eq!(page(false, size, 8, 1).payload, 4096);
    let last = log(size, 32, size, 1);
    assert_eq!(last.parts, 33);
    let next = log(size, last.parts, last.retained, 1);
    assert_eq!((next.parts, next.retained), (1, size));
    assert_eq!(patch(size, true, size, 1).payload, size);
    assert_eq!(patch(size, false, size, 1).payload, 1);
    for x in [0, 1, 4096, u64::MAX] {
        for y in [0, 1, 4096, u64::MAX] {
            assert_eq!(scale(x, y), x.saturating_mul(y));
            assert_eq!(
                score(x, y, x, y),
                x.saturating_add(y.saturating_mul(4096))
                    .saturating_add(x.saturating_mul(y))
            );
        }
    }
}

struct Input<I>(I);
impl<I: Iterator> persist_collections_proof_kernel::folding::Source for Input<I> {
    type Item = I::Item;
    fn next_item(&mut self) -> Option<Self::Item> {
        self.0.next()
    }
}

#[test]
fn observation_prediction_and_capacity_edges() {
    for elapsed in [0, 1, 2, 3, 4, 999, u64::MAX] {
        for prior in [None, Some(0), Some(1), Some(u64::MAX)] {
            let d = smooth(prior, elapsed);
            assert_eq!(
                d,
                prior.map_or(elapsed.max(1), |v| v
                    .saturating_mul(3)
                    .saturating_add(elapsed.max(1))
                    .div_ceil(4))
            );
            for h in [0, 1, 31, 32, 33, u64::MAX] {
                assert_eq!(predict(h, d), h.div_ceil(d).clamp(1, 32));
                assert_eq!(
                    budget(h, 4096, elapsed, d),
                    h.saturating_mul(4096).saturating_sub(elapsed).min(d)
                );
            }
        }
    }
    for mask in 0..256 {
        let bits = (0..8).map(|i| mask & (1 << i) != 0);
        assert_eq!(
            common(Input(bits.clone())),
            bits.clone().take_while(|&b| b).count() as u64
        );
        assert_eq!(
            touched(Input(bits.clone())),
            bits.filter(|b| !*b).count() as u64
        );
    }
}

#[test]
fn every_publication_cut() {
    struct Device {
        calls: Vec<usize>,
        fail: usize,
    }
    impl Publication for Device {
        fn run(&mut self, op: Barrier) -> bool {
            use Barrier::*;
            self.calls.push(match op {
                Stage => 0,
                Slot(i) => i + 1,
                SyncStage => 6,
                Rename => 7,
                SyncParent => 8,
                Retire => 9,
            });
            self.calls.len() != self.fail
        }
    }
    for five in [false, true] {
        let trace = if five {
            vec![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
        } else {
            vec![0, 1, 2, 3, 6, 7, 8, 9]
        };
        for fail in 1..=trace.len() + 1 {
            let mut d = Device {
                calls: vec![],
                fail,
            };
            let result = publish(&mut d, five);
            assert_eq!(d.calls, trace[..fail.min(trace.len())]);
            assert!(match result {
                Outcome::Rejected => fail < trace.len() - 1,
                Outcome::Uncertain => fail == trace.len() - 1,
                Outcome::Published => fail >= trace.len(),
            });
        }
    }
}

#[test]
fn ranges_and_drift() {
    for a in 0..9 {
        for b in 0..9 {
            for l in 0..10 {
                for r in 0..10 {
                    assert_eq!(bounds(a, b, l, r), (l + r <= a.min(b)).then(|| (l, b - r)));
                }
            }
        }
    }
    assert_eq!(drift(10, 4, 7, Some((2, usize::MAX))), 10);
    assert_eq!(drift(10, 4, 7, None), 3);
}

#[test]
fn compare_slice_sources_to_standard_iterators() {
    for len in [0, 1, 4095, 4096, 4097, 8192, 8193] {
        let old = vec![7; len];
        for n in [0, 1, 4095, 4096, 4097, 8192, 8193] {
            for pos in [0, 1, 4095, 4096, 8191, n] {
                let mut new = vec![7; n];
                if pos < n {
                    new[pos] = 9;
                }
                let l = old.iter().zip(&new).take_while(|(a, b)| a == b).count();
                let r = old[l..]
                    .iter()
                    .rev()
                    .zip(new[l..].iter().rev())
                    .take_while(|(a, b)| a == b)
                    .count();
                assert_eq!(edges(&old, &new), (l, r));
                let expected = new
                    .chunks(4096)
                    .enumerate()
                    .filter(|(i, p)| old.chunks(4096).nth(*i) != Some(*p))
                    .count();
                assert_eq!(changed_pages(&old, &new), expected as u64);
            }
        }
    }
}
