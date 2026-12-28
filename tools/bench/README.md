# Durable ordered-map trial

For a local, single-store application, start with a sorted import when possible. At ten million rows, importing the sorted data took 782 ms. Reading ten thousand individual keys took 54.5 ms. The per-key open and page traversal in `DurableBPlusTree::get` are candidates for profiling. The test does not isolate the cost of either operation.

## Measurements

Medians of three separate release processes per configuration on WSL Linux storage under the home directory, Intel i7-1355U, 15 GiB RAM, Rust 1.102.0-nightly. [Raw measurements](results.csv) include exact byte counts and peak resident memory. Times are milliseconds. Disk is the total logical file length after updates and close. MiB uses 1,048,576 bytes.

| Store | Rows | Load | 10k reads | 10k updates | Reopen + get | Disk MiB | Peak RSS MiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| pc-row | 10,000 | 91.789 | 39.828 | 85.216 | 0.039 | 5.16 | 3.40 |
| pc | 10,000 | 4.370 | 35.715 | 76.793 | 0.062 | 2.90 | 3.35 |
| pc | 1,000,000 | 82.492 | 47.347 | 103.903 | 0.046 | 13.49 | 4.11 |
| pc | 10,000,000 | 782.397 | 54.546 | 133.517 | 0.042 | 94.70 | 13.33 |
| sqlite | 10,000 | 5.811 | 2.420 | 6.479 | 0.110 | 0.11 | 5.00 |
| sqlite | 1,000,000 | 248.555 | 11.815 | 68.749 | 0.113 | 12.21 | 6.83 |
| sqlite | 10,000,000 | 2586.315 | 13.291 | 201.298 | 0.107 | 131.91 | 6.82 |
| redb | 10,000 | 6.418 | 1.509 | 5.961 | 0.496 | 0.54 | 4.37 |
| redb | 1,000,000 | 352.635 | 6.236 | 40.950 | 0.575 | 34.00 | 36.88 |
| redb | 10,000,000 | 4005.578 | 10.218 | 96.373 | 0.770 | 272.00 | 211.52 |

Each process uses a new temporary directory. The keys run from zero up to the row count minus one. Values are 31 times the key plus seven. One durable batch loads the data. A deterministic stride of 7,919 selects ten thousand distinct keys. Reads verify the expected values. A second durable batch increments these values. After reopening, the program verifies every updated key. The timer for reopen includes the first lookup and excludes the remaining verification. OS caches are warm. This measures clean restart, not recovery time after a crash.

* **pc** uses `DurableBPlusTree<u64, u64, Postcard>` with `load_sorted` and then `publish`. **pc-row** uses ordinary `publish` for both batches at ten thousand rows. Its intermediate pages increase disk usage. Neither case compacts.
* **sqlite** uses bundled SQLite 3.54.1 through rusqlite 0.43, DELETE journaling, FULL synchronization, an integer primary key, prepared statements and a single read transaction.
* **redb** uses 5.0.1 with immediate durability, a u64 table and a single read transaction.
* Database handles and SQL or redb tables are created before timing. The first pc publication also creates the anchor and page file. The pc bulk builder takes advantage of sorted input. SQLite and redb receive the same ordered pairs through their normal APIs. Peak RSS includes caches, mapped pages and verification. These timings do not predict performance on random inserts, large values or other machines.

## Reproduction on Linux

Run from the repository root with GNU time and Python 3. Pick a directory on the filesystem being evaluated. The comparison dependencies are isolated from the library crate.

```sh
export TMPDIR="$(mktemp -d "$HOME/pc-trial.XXXXXX")"
sh tools/bench/run.sh
cargo test --locked --test durable_load --example inventory
cargo build --locked --release --example inventory
python3 tools/bench/soak.py 10000
rmdir "$TMPDIR"
```

Repeat the benchmark three times to compute the medians above. The inventory example stores both balances and an idempotency record in a single publication. Each process reopens the file. The test limits file growth to five extra bytes for one update and checks recovery. Next it races 100 moves against process termination. It checks the old or new balances, retries each request ID and verifies a single effect. The final loop completes 10,000 further moves. In the recorded run 55 writers were killed and 66 moves were visible before retries. Thus 21 killed writers had already published. Counts depend on scheduling.

The Rust tests also kill a child deterministically after a leaf write during initial import and between two changes to an existing store. They inject a StorageFull error through the codec. These checks do not simulate a power cut or an actual exhausted filesystem.

## Scope

One physical tree and one generation are the atomic boundary here. Writers coordinate through the store lock and stale generations fail with WouldBlock. The example retries only observed generation conflicts. Do not treat an arbitrary I/O error as proof that nothing committed. Request receipts grow with use. Retention, compaction during concurrent reads, cross-store transactions, long-duration fault testing and a stable on-disk upgrade policy require further work. The benchmark and the new bulk loader are outside the existing Lean proof scope.
