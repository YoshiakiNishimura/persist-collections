//! Charts that were used for several archived experiments must rebuild every
//! archived SVG, not only the one named in the registry.
use persist_bench::{charts, table::Table};
use std::{fs, path::Path};

#[test]
fn every_archived_pair_is_reproducible() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let series = [
        charts::preload_sweep::ARCHIVED,
        charts::ram_io::ARCHIVED,
        charts::startup::ARCHIVED,
    ];
    for [name, input, output] in series.into_iter().flatten() {
        let entry = charts::find(name).unwrap_or_else(|| panic!("no chart {name}"));
        let table = Table::read(root.join(input)).unwrap_or_else(|e| panic!("{input}: {e}"));
        let chart = (entry.build)(&[table]).unwrap_or_else(|e| panic!("{input}: {e}"));
        let archived = fs::read_to_string(root.join(output)).unwrap();
        assert!(
            chart.svg == archived,
            "{name} of {input} differs from {output}"
        );
    }
}
