//! Charts that were drawn for several experiments must rebuild every
//! archived SVG, not only the one their registry entry names.
use persist_bench::{
    charts::{self, Entry},
    table::Table,
};
use std::{fs, path::Path};

/// Each chart with the further archived pairs it lists.
const EXTRA: &[(&Entry, &[(&str, &str)])] = &[
    (&charts::five::ENTRY, charts::five::ARCHIVE),
    (
        &charts::layout_sample::ENTRY,
        charts::layout_sample::ARCHIVE,
    ),
];

#[test]
fn further_archived_pairs_are_reproducible() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for (entry, pairs) in EXTRA {
        for (input, output) in *pairs {
            let table = Table::read(root.join(input)).unwrap_or_else(|e| panic!("{input}: {e}"));
            let chart = (entry.build)(&[table]).unwrap_or_else(|e| panic!("{input}: {e}"));
            let archived = fs::read_to_string(root.join(output)).unwrap();
            assert!(
                chart.svg == archived,
                "{} differs from {output}",
                entry.name
            );
        }
    }
}
