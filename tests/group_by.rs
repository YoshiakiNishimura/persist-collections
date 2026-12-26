use persist_collections::{frequencies, group_by};
use std::{cell::Cell, collections::BTreeMap};

#[test]
fn classes_match_stable_filter_and_identity_counts() {
    for len in 0..=8 {
        for mut code in 0..3usize.pow(len) {
            let input: Vec<_> = (0..len)
                .map(|i| {
                    let key = code % 3;
                    code /= 3;
                    (key, i % 4)
                })
                .collect();
            let mut reference = BTreeMap::<_, Vec<_>>::new();
            for value in &input {
                reference.entry(value.0).or_default().push(*value);
            }
            let grouped = group_by(input.iter().copied(), |x| x.0);
            assert_eq!(grouped.iter().len(), reference.len());
            assert!(
                grouped
                    .iter()
                    .eq(reference.iter().map(|(k, v)| (k, v.as_slice())))
            );
            assert_eq!(grouped.counts(), frequencies(input.iter().map(|x| x.0)));
            assert_eq!(
                grouped.into_values(),
                reference.into_values().flatten().collect::<Vec<_>>()
            );
            assert_eq!(
                group_by(input.iter().copied(), |x| *x).counts(),
                frequencies(input)
            );
        }
    }
}

#[test]
fn non_clone_keys_and_records_project_once() {
    struct Row(&'static str);
    #[derive(PartialOrd, Ord, PartialEq, Eq)]
    struct Initial(char);
    let calls = Cell::new(0);
    let groups = group_by([Row("赤"), Row("青"), Row("赤い"), Row("赤")], |r| {
        calls.set(calls.get() + 1);
        Initial(r.0.chars().next().unwrap())
    });
    assert_eq!(calls.get(), 4);
    let mut classes = groups.iter();
    let (k, rows) = classes.next().unwrap();
    assert_eq!(k.0, '赤');
    assert_eq!(
        rows.iter().map(|r| r.0).collect::<Vec<_>>(),
        ["赤", "赤い", "赤"]
    );
    assert_eq!(classes.next().unwrap().1[0].0, "青");
    assert_eq!(groups.iter().len(), 2);
}

#[test]
fn skipping_groups_keeps_payload_aligned() {
    let groups = group_by([3, 1, 1, 2, 3], |x| *x);
    assert_eq!(groups.iter().nth(1), Some((&2, &[2][..])));
    assert_eq!(groups.iter().last(), Some((&3, &[3, 3][..])));
}
