//! Every chart whose inputs are archived must rebuild its archived SVG byte
//! for byte: same values, series, axes, labels and units.
use persist_bench::{charts, table::Table};
use std::{fs, path::Path};

#[test]
fn archived_charts_are_reproducible() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for entry in charts::ALL {
        let tables: Vec<Table> = entry
            .inputs
            .iter()
            .map(|path| Table::read(root.join(path)).unwrap_or_else(|e| panic!("{path}: {e}")))
            .collect();
        let chart = (entry.build)(&tables).unwrap_or_else(|e| panic!("{}: {e}", entry.name));
        let archived = fs::read_to_string(root.join(entry.output)).unwrap();
        assert!(
            chart.svg == archived,
            "{} differs from {}",
            entry.name,
            entry.output
        );
    }
}
