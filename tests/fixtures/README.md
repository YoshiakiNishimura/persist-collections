# Format fixtures

Files in these directories were written by earlier versions of this crate.
[`tests/format_compatibility.rs`](../format_compatibility.rs) checks that the
current version reads them, accepts further changes to them, and writes the
same bytes for the same operations.

Do not edit or regenerate a directory. When a format changes on purpose, keep
the old directory so the reader test still covers it, and add a directory named
after the commit that wrote the new files.

Each directory is named after the commit that wrote it. Lock files are left out.

## e787f40 (2026-11-29): command-line stores

Three strategies in six formats: `json`, `msgpack`, `postcard`, `json-crc32`,
`msgpack-crc32` and `postcard-crc32`. `$BIN` is the tool built at that commit
with `cargo build --release --all-features`, and `$f` is the format.

| Fixture | Commands |
| --- | --- |
| `snapshot.$f` | insert `first`, `second`, `third`; delete 2 |
| `wal-log.$f` | the same, with `--strategy wal` |
| `wal-checkpoint.$f` | `--strategy wal`: insert `first`, `second`; checkpoint; insert `third`; delete 1 |
| `cow.$f` | `--strategy cow-btree`: insert `row 1` to `row 40`; delete 2, 17 and 40 |

```sh
for t in first second third; do "$BIN" --format "$f" "snapshot.$f" insert "$t"; done
"$BIN" --format "$f" "snapshot.$f" delete 2
```

## cc86a31 (2026-12-27): durable B+ trees

`DurableBPlusTree<u64, String, F>` with schema 7 for `Json`, `MessagePack` and
`Postcard`. Three publications produce generation 3:

1. Associate keys 1 to 90 with `value <key>`.
2. Remove every multiple of 7, then associate keys 1, 41 and 81 with `updated <key>`.
3. Associate keys 1000 to 1010 with `late <key>`.

`durable_history` in the test file holds the same changes. The files came from
an example program that called `open` and `publish` at that commit.

Besides reading them and publishing to them, the test updates a copy of each
tree through the current `WriteBatch`, with `commit`, `commit_buffered` and
`commit_inline_history` in turn, and compares the rows after every restart.

## Not covered

- The redo log (`RedoTree`, Linux only), history deltas and pin files of the
  durable tree, and replicated stores have no fixtures.
- On Windows the log of `wal-checkpoint` keeps its entries from before the
  checkpoint, so the test compares only the end of that file there.
- Keys and values are `u64` and `String` only.
- Both commits are from the first month of the project. A fixture from each
  release will say more once releases exist.
