//! The hand-maintained link between each model in `lean/` and production code.

/// One model: the stem of `lean/<stem>.lean` and the Rust files it describes.
pub(crate) type Model = (&'static str, &'static [&'static str]);

/// What each handwritten model in `lean/` describes.
///
/// Lean cannot check this link, so it is maintained here by hand and merged
/// with the files that `lean/README.md` or the model itself names. An empty
/// entry means the model has no production code. A model in `lean/` that is
/// absent from this table stops the tool, so a new model must be added here.
pub(crate) const MODELS: &[Model] = &[
    ("AdjacentTrace", &[]),
    ("BPlusTree", &["src/bptree.rs"]),
    ("BPlusUpdate", &["src/bptree.rs"]),
    (
        "ByteMaintenance",
        &["src/cow_btree.rs", "src/cow_btree/maintenance.rs"],
    ),
    ("ByteRecovery", &["src/cow_btree.rs"]),
    ("ConcurrencyContract", &["src/concurrency.rs"]),
    ("CowCompact", &["src/cow_btree/maintenance.rs"]),
    ("CowHistory", &["src/cow_btree.rs"]),
    ("CowReclaim", &["src/cow_btree/maintenance.rs"]),
    ("CowRecovery", &["src/cow_btree.rs"]),
    ("CowReuse", &["src/cow_btree/maintenance.rs"]),
    (
        "DurableSessions",
        &[
            "src/durable_bplus_tree.rs",
            "src/durable_bplus_tree/session.rs",
            "src/durable_bplus_tree/redo.rs",
            "src/durable_bplus_tree/history.rs",
            "src/durable_bplus_tree/session/group.rs",
            "src/durable_bplus_tree/session/group/transactions.rs",
            "src/durable_bplus_tree/session/borrowed.rs",
            "src/durable_bplus_tree/session/capacity.rs",
            "src/durable_bplus_tree/session/capacity/ranges.rs",
            "src/durable_bplus_tree/session/capacity/calibration.rs",
        ],
    ),
    (
        "Integrated",
        &["src/cow_btree.rs", "src/cow_btree/maintenance.rs"],
    ),
    (
        "KeyEvidence",
        &[
            "src/logical/typed/keys.rs",
            "src/logical/typed/fallible.rs",
            "src/durable_bplus_tree/session.rs",
        ],
    ),
    ("Model", &["src/operations.rs", "src/restricted_apply.rs"]),
    ("Physical", &["src/cow_btree.rs", "src/checksum.rs"]),
    ("RestrictedApply", &["src/restricted_apply.rs"]),
    ("SnapshotCapture", &["src/byte_writer.rs", "src/lib.rs"]),
    ("ValueRepresentation", &["src/representation.rs"]),
];

/// The source file that holds [`MODELS`], named in error messages.
pub(crate) const MODELS_HOME: &str = "tools/proof-map/src/models.rs";
