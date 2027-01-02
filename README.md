# persist-collections

[日本語](README.ja.md) · [Performance charts (Japanese)](tools/bench/performance.ja.md) · [Value representation](docs/value-representation.md) · [Concurrency contracts](docs/concurrency-contract.md)

## Why this project exists

**Model persistence as mappings between sets. Extend the available operations according to the properties of those sets.**

If we retain orders, a restart must preserve each purchase, including duplicates. If we retain only customer totals, recovering those totals suffices. First specify the set, the properties to preserve and the failures they must survive.

### 1. Which operations does a set admit?

Let `A` be the set of finite order sequences. Each order contains a customer ID and an amount. The current sequence is one element `a ∈ A`. Two identical purchases count twice.

The starting form is a self-map `A → A`. Closure alone gives us no reason to implement one. Appending an order matters because the next report must include that purchase. A variable-length sequence supports append. A fixed-length array supports replacement at an existing position while preserving its length.

### 2. What useful result can a mapping produce?

When the properties permit it, we can map `A → B`. Let `B` be the set of finite maps from customers with orders to their totals. Group orders by customer ID and add the amounts in each group.

```rust
use persist_collections::{Auto, PushBack, apply, logical::typed::scan};

let mut orders = vec![(7_u32, 300_u32), (2, 500)];
apply(&mut orders, PushBack((7, 300)))?;

let totals = scan(&orders)
    .map(|(_, order)| *order)
    .group_by(|order| order.0)
    .fold_groups(0_u64, |sum, (_, amount)| sum + u64::from(amount));

let result = Auto.optimize(&totals).execute_ordered();
assert_eq!(result.get(&7), Some(&600));
assert_eq!(result.as_slice(), [(2, 500), (7, 600)]);
assert_eq!(result.as_slice(), totals.execute());
# Ok::<(), std::io::Error>(())
```

Here `apply` updates the order sequence. Then `map` discards positions, `group_by` partitions orders by customer and `fold_groups` sums each group. Mathematically, partitioning needs an equivalence relation. This Rust API also requires `Ord` and emits totals in ascending customer ID order. The example assumes the sums fit the numeric type.

**No general inverse is required.** The total of 600 for customer 7 is useful even though it cannot distinguish two orders for 300 from one for 600. At each step, the properties of the output determine what we can do next. Each customer now has a unique total. We can filter totals by amount. Finding the last purchase requires the original sequence.

### 3. Why focus on databases now?

Record orders, select matching ones, compute totals and make the required data available after a restart. A database lets us test which properties enable each operation and what must survive a change of implementation.

| Question | How this project addresses it |
| --- | --- |
| Which operations are available? | [Type metadata](src/shape.rs) describes properties. [Operation traits](src/operations.rs) express requirements. For example, interval selection with `restrict` requires `OrderedAddresses`. |
| How do operations compose? | [Typed plans](src/logical/typed.rs) combine selection, mapping, joins, grouping and aggregation. [The Lean theorem optimized_eq](verification/lean/TypedPlan.lean) proves agreement with direct evaluation in the model. |
| Which execution strategy should we choose? | Check results on the same version, compare candidates using [statistics](src/statistics.rs) and [cost estimates](src/optimizer.rs), then [measure](tools/bench/performance.ja.md). |
| What must survive a restart? | [Rust session tests](tests/durable_sessions.rs) exercise the [durable reader](src/durable_bplus_tree/session.rs). [DurableSessions](lean/DurableSessions.lean) models version visibility and recovery. Both it and the separate [COW fault model](lean/CowRecovery.lean) are handwritten and do not verify the entire Rust I/O path. |

Rust's `apply` alone operates in memory. Retaining an old version and recovering a committed version after restart are distinct guarantees.

[Operations](#common-collection-operations) → [Composition](src/logical/typed.rs) → [Strategy costs](#comparable-physical-costs) → [Storage and restart](tests/durable_load.rs)

### Aggregate orders after reopening

Use order IDs as keys and customer ID and amount as values. Read an inclusive range from one pinned version and total the positive amounts.

```rust
# #[cfg(feature = "postcard")]
fn report(session: &persist_collections::ReadSession<u64,(u32,u32),persist_collections::Postcard>) -> std::io::Result<Option<u64>> {
    use persist_collections::logical::typed::try_scan;
    let totals = try_scan(session, 1, 100)
        .restrict(|(_, (_, amount))| *amount > 0)
        .map(|(_, order)| order)
        .group_by(|order| order.0)
        .fold_groups(0_u64, |sum, (_, amount)| sum + u64::from(amount))
        .try_execute_ordered()?;
    Ok(totals.get(&7).copied())
}
```

Scanning and mapping stream rows. Grouping buffers the orders in each group. I/O errors discard partial totals. On success, `OrderedRows` retains unique ascending keys for binary search with `get` or reuse via `totals.plan()`. Filtering preserves the guarantee. An arbitrary `map` drops it. Currently `Auto` operates on in-memory plans.

### Use output properties to choose the next operation

Join totals with customer names by ID. Both inputs have strictly increasing keys, so the join needs no sort and its result supports lookup by ID.

```rust
use persist_collections::logical::typed::{rows, scan};
let orders = [(1usize, 300u64), (0, 500), (1, 300)];
let names = ["A", "B"];
let totals = rows(&orders)
    .group_by(|order| order.0)
    .fold_groups(0u64, |sum, order| sum + order.1);
let report = totals.merge_join(scan(&names)).execute_ordered();
assert_eq!(report.get(&1), Some(&(600, &"B")));
```

[Key evidence](src/logical/typed/keys.rs) concerns the first component. `scan` and `range` check supported address and iteration contracts at compile time. `group_by` establishes `UniqueKeys`. Both `restrict` and `fold_groups` retain it. Strict key order implies sorted, distinct rows, so the optimizer can skip sorting and deduplication.

`ascending_pairs` checks only nondecreasing keys. This permits an `AscendingKeys` merge even with descending payloads inside a run. Matching runs of m and n rows produce m × n pairs in left-major order. For first-key equality, in-memory `Auto.optimize(&plan)` selects merge for `left.join_keys(right)` using both ascending witnesses. Direct execution of that logical join uses nested loops for comparison. Explicit `merge_join` requests merge directly. Arbitrary `join_ordered` projections still need order checks because they can reverse keys.

For `join_keys`, Auto always chooses merge when the types establish ascending keys. It does not compare estimated costs or statistics. The grouped example above still materializes both inputs.

Single-input plans push rows through the visitor. Merge pulls from independent cursors. Both paths validate order inside decoded leaves and compare the previous last key with the next first key. [Lean proves this boundary rule](lean/KeyEvidence.lean) for lists with natural keys. File reads and decoding are tested in Rust.

For a batch of inclusive intervals on one pinned version, use
`pin.try_visit_ranges(&ranges, RangeBatch::Auto, |slot, key, value| { /* consume */ Ok(()) })`.
The slot is the original zero-based position. Keys ascend within each slot. Repeated or overlapping
intervals receive every matching row independently. Reversed intervals receive none.
`Given` scans in input order, `Ascending` scans separately by lower bound, and `Auto` combines overlaps.
For adjacent integer keys, pass `|hi: &u64, lo| hi.checked_add(1) == Some(*lo)` as the third
argument of `try_visit_ranges_by`, before the visitor. Gaps can cost extra reads. Callback effects
preceding an error remain visible. The [Lean model](lean/DurableSessions.lean) proves per-slot
equivalence for any partition preserving tagged requests. Rust tests check scheduling and dispatch.

To reuse scratch windows, call `pin.try_visit_ranges_cached(&ranges, strategy, &mut buffers, emit)`
with `ScanBuffers`. For gap bridging use `try_visit_ranges_cached_by` with the predicate before
the visitor. Only `CachePolicy::Branches` reuses branch pages on descent to the first leaf of
each run. Other policies reuse just the buffers. The original methods still bypass the cache.
A cached branch need not be reread, so this is not a check for later disk damage.

For repeated single ranges, pass a caller-owned `ScanMemo::new(encoded_byte_limit)` to `pin.try_visit_range_memoized(&low, &high, &mut memo, emit)`. The callback borrows keys and values. Each visited page is read again. A leaf decode is reused only at the same address with byte-for-byte identical payload (including any checksum) and matching first key. A change goes through the normal decoder. FIFO limits retained encoded bytes, with additional space for decoded data and bookkeeping. Use deterministic codecs and immutable values only. Discard the memo when decoding rules or trust domains change.

`Auto.try_scan(&pin, low, high, estimate)` uses a `logical::typed::ScanEstimate` with estimated output rows, a measured read-ahead break-even count, a byte budget and a borrowed `LeafDensity`. Below the threshold it requests page reads. Otherwise it sizes the window in layout units using the density for the pin's generation, capped by the budget. Inspect the decision with `Auto.scan_window(pin.generation(), estimate)`. A stale or zero estimate never limits the rows returned.

Use `ScanEstimate::new(rows, budget, &density)` for proportional read-ahead without a measured cutoff. `Auto.try_scan` reads the estimate once. To update it, use `Auto.try_scan_learning(&pin, low, high, rows, budget, &mut density)`. Each fully consumed input trains its own estimator on complete interior leaves. Keep one estimator per tree and workload region. A generation change uses the prior.

**Page integrity.** For new durable B+ trees exposed to accidental corruption, enable `checksum` and choose a format such as `DurableBPlusTree<K, V, Checked<Postcard>>` with `postcard` enabled. The anchor CRC does not cover page values. A damaged plain payload can decode as another valid value. The wrapper checks a CRC-32 before decoding each encoded payload. It cannot authenticate data, repair damage or guarantee detection of every change. Keep the original format when opening existing trees. To change formats, copy verified data to a new tree and compare it before switching.

When the tree builds an unpublished page in memory, `Checked<F>` hashes the completed payload once. Streaming output still updates the checksum as it writes. Both paths use the same framing and CRC. To compare encoding alone, run `cargo test --release --features checksum,postcard --test checked_pages -- --include-ignored --nocapture --test-threads=1`.

On Unix, `try_scan` uses a private 16 KiB read-ahead window per cursor for adjacent leaves. Use `try_scan_with_window(&pin, low, high, 0)` for page reads or pass a byte budget. Mapped Linux sessions use the mapping and non-Unix sessions use serialized file reads. Cursors bypass the point cache. A self-join can read the same branches twice. See the [scan comparison](docs/pinned-scans.md) for the short-range overhead and full-scan benefit.

For a same-version self-join use `try_scan(&pin, 1, 100).merge_join(try_scan(&pin, 50, 150)).try_count()?`. Separate sessions can represent different versions. Each durable cursor keeps a page frontier and one leaf. With pull inputs the merge retains one matching right run plus lookahead. For unique keys that run holds at most one row. Grouping, sources without cursors and scripted execution can still buffer inputs. Use `try_fold` or `try_count` to avoid collecting the output. Both tails are checked before success. The Lean model covers reuse of equal-key runs, while Rust tests cover cursor I/O and publication during a self-join.

The [handwritten Lean model](lean/KeyEvidence.lean) proves order preservation through filtering and group folds, list equality with the join specification, and strict output order for two strict inputs over natural keys. [Rust tests](tests/key_properties.rs) also check runtime properties and optimizer decisions.

## Using the Rust library

Version 0.1 provides a Rust library and a CLI for a single collection of small records. The CLI supports `insert`, `list`, `delete`, `backup`, and `restore`. Errors are written to standard error and return a nonzero exit status.

Choose the data structure, storage backend, and file format separately. `Stored<C, B>` pairs a value with a backend. Use `get()` and `get_mut()` to access the original Rust type.

| Choice | Built in | Extension point |
| --- | --- | --- |
| Data structure | `Vec<T>`, `[T; N]`, and types supported by the selected backend | Pass your own Rust type as `C` |
| Storage backend | `Memory`, `FileSnapshot<F>`, and `DaemonSnapshot<F>` on Unix | Implement `Save<C>` and provide your own loading API |
| Snapshot format | JSON, MessagePack, and Postcard | Implement `SnapshotFormat` |

## Durable inventory example

[Inventory](examples/inventory.rs) moves stock between locations in one generation-checked publication. Run these commands with a fresh directory. The last two moves share request 42, so the final balances are 90 and 10.

```sh
cargo run --release --example inventory -- ./stock put 1 100
cargo run --release --example inventory -- ./stock move 42 1 2 10
cargo run --release --example inventory -- ./stock move 42 1 2 10
cargo run --release --example inventory -- ./stock list
```

Use a new request ID for each distinct move. Retry an uncertain move with exactly the same ID and arguments. The receipt and both balances share one root. Receipts are retained indefinitely. The example retries generation conflicts up to 64 attempts and reports other errors. It does not coordinate transactions across stores.

For an initial ordered import, `DurableBPlusTree::load_sorted(generation, entries)` accepts strictly increasing key/value pairs on an empty tree. It validates keys as it builds pages under the writer lock. Avoid reentering the store from the iterator. Duplicate or out-of-order keys leave the old generation visible. Empty input to `load_sorted` or `publish` checks the expected generation under a shared lock. A mismatch returns `WouldBlock`. Success leaves the generation unchanged. Existing stores can continue using `publish`. See the [benchmark and failure tests](tools/bench/README.md).

### Single-tree sessions (0.1)

Use `read_session(policy)` for a stable MVCC view across point and inclusive range reads. Other writers can publish while it lives. `locked_session(policy)` instead prevents publication until drop. Standalone `get`, `range` and page-backed database `root` calls hold a shared anchor lock for one call. They return `WouldBlock` when the handle is stale, even if compaction has reused the same arena and byte extent. Call `refresh()` and retry. A long direct scan delays publication. For repeated reads or concurrent writers, use a read session to amortize validation and pin the pages. Do not start writes to the same store from a decoder or constraint callback running under the lock.

Use `session.range_limit(&low, &high, n)?` to read at most the first n matches in key order from the pinned version. Repeating the query with a larger limit preserves the earlier prefix even after another writer publishes.
Use `session.range_rev_limit(&low, &high, n)?` for descending keys within the same inclusive bounds. It stops at the limit and skips validation of unvisited pages. Scan the full interval to check total counts or integrity.

Build an ordered covering index with `build_covering_index`. Use a composite key such as (region, primary ID) to preserve ties. Store only the fields needed by the query. Publish rows, index entries and counts together. On a pinned B+ tree session, `try_fold_covered_range` reads the inclusive interval without fetching base rows and checks order and count. Rebuild or verify the index against its source when migrating. Equal counts alone cannot detect stale values.

Use `ReadSession::get_indexed` to follow a secondary key within one generation. Supply a pointer decoder and check the full indexed identity against the target. A missing entry returns `None`. A malformed pointer, dangling reference or failed check returns `InvalidData`. Validate index completeness separately.

For repeated inserts inside a sorted index, use `batch.commit_with_split(BatchSplit::Balanced)`. It divides the final two chunks of each overflowing leaf or branch evenly by count. The leaf byte limit still applies. Ordinary commits keep packing pages from the left, which suits sorted appends. Neither policy redistributes entries across untouched siblings.

Use `begin_snapshot_write(policy)` for repeatable reads plus local `put` and `remove`. Use `begin_write()` for batches that revalidate unstaged reads. Both publish once via `commit()`. Dropping or rolling back discards staged changes. Commits serialize under the anchor lock. Even disjoint writers conflict on generation change. On conflict refresh and retry **all** reads and decisions. After an uncertain I/O failure reopen and check a request receipt before retrying. See [inventory](examples/inventory.rs) and [API tests](tests/durable_sessions.rs).

On Linux, a single-owner `RedoTree` supports durable blind puts. Use a dedicated directory and set key and byte limits with `open_bounded`. Capture `let mut view = db.read_session(CachePolicy::Disabled)?;` before writing. Both `view.get(&key)?` and `view.range(&low, &high)?` keep reading the captured version after subsequent puts and checkpoints. Each view pins base pages and clones the pending keys and values. Bound the number of concurrent views separately. For point lookups without concurrent updates, `lookup` borrows the existing overlay.

Both Linux redo types offer `db.put_atomic(vec![(1, 10), (2, 20)])?` for blind puts in one checksummed PCR2 frame. Duplicate keys use the last value. A batch must fit one segment and the 16 MiB payload limit including framing inside the payload. Under intact durable writes and prefix truncation, recovery exposes all or none. In contrast, `put_group` shares a sync across independent puts and may recover a prefix. Neither API validates prior reads. After an uncertain write, reopen and check the outcome before retrying. New readers accept PCR1 and PCR2. Before switching back to an older binary, stop writes, successfully checkpoint with the new binary, and close it. Old readers reject outstanding PCR2 frames. Arbitrary damage to durable bytes is outside the crash model. For example, zeroing the final digit of a Fixed log can look like an interrupted write.

The experimental Linux `PipelinedRedo::read_session` provides the same owned view while a checkpoint runs in the background. It pins the base version and copies pending values from up to two segments. The active segment takes precedence over the sealed segment. Call `checkpoint()` to wait for publication and observe worker failures.

For multiple live views of large values, create `let mut cache = persist_collections::RedoLayerCache::default();` and call `db.shared_read_session(policy, &mut cache)?` for each snapshot. The first capture per sealed segment copies that layer. Subsequent captures share it and still copy active puts. The cache retains at most one layer, while older views keep their own layers alive. Drop the cache to release its reference. Use the ordinary `read_session` for independent copies.

For overlapping range updates, optionally share one `Arc<admission::Admission<K>>` among local writers. Acquire `let permit = gate.enter(low, high, write_key)?;` **before** opening a fresh transaction. It waits for earlier conflicting requests, using one inclusive read interval and one write key. Keep the permit through commit or rollback and drop it before retrying. A reversed interval returns `InvalidInput`. Reentry on the same thread returns `WouldBlock`. Avoid nested queues and async suspension while holding a permit.

For grouped commits, pass `|| gate.blocked()` as the last argument of `CowTransactionInbox::serve_with_admission` to skip gathering waits after a change in the cumulative number of delayed admissions. This queue only schedules cooperating threads. Commit validation, cross-process locking and unknown-outcome handling still apply.

`CachePolicy::Disabled`, `Branches` and `All` control a per-session FIFO for point reads. The two limits count pages and encoded bytes including lengths. Decoded heap usage can be higher. The session reuses the file opened during validation. If the policy admits the validated root, it counts toward occupancy immediately. Only lookups count as hits or misses. Inspect `stats()` for occupancy, hits, misses and evictions.

For repeated scans, [borrow cached leaves](docs/pinned-scans.md#repeated-leaf-scans-under-a-decoded-budget) with the same session and budget.

For changing workloads, [select the scan strategy automatically](docs/pinned-scans.md#adaptive-range-selection) using recent overlap, estimated costs and a memory budget.
[Self-calibration](docs/pinned-scans.md#self-calibration) can refine those estimates from measured decode time, hits and retained page memory.
Supply a [branch capacity prior](docs/pinned-scans.md#branch-capacity-prior) to estimate reuse before collecting a history.

For an independent decoded payload budget, open a disabled read session and call `configure_cache(plan, MemoryBudget(bytes), sizing)` using `cache_capacity`. This clears the pool without changing the pinned version. `cache_usage()` separates encoded records from retained page objects, vector capacities and nested allocations reported by `Sizing` (for example `Some(s.capacity())` for a String and `Some(0)` for u64). Return stable sizes and count shared data per reference. Unknown or overflowing charges bypass admission. Cache tables, allocator overhead, scratch space and OS caches are extra. This is not an RSS limit.

[`adapt_cache`](src/durable_bplus_tree/session/capacity.rs) passes caller cost estimates to the constrained adaptive controller. Every admission checks the budget even when estimates are stale. The handwritten `Capacity.query_exact` model in [`DurableSessions.lean`](lean/DurableSessions.lean) proves equivalence to uncached probes of a pinned file under arbitrary retention choices. It does not verify Rust allocation sizes, I/O or optimizer costs.

Use cooperating processes on a local filesystem supporting shared and exclusive locks. Keep both readers.*.lock files. A pinned old arena survives compaction. Reusing it or trimming a pinned orphan tail can return `WouldBlock`. Release readers and retry. No historical lookup by generation, multi-tree atomicity or mixed-version writer support is promised.

#### Choosing concurrency control

`begin_transaction(strategy, policy)` pins a snapshot with an independent cache policy. Choose `ConcurrencyControl::Generation` for the whole-tree check, or `ConcurrencyControl::KeyRange` to let disjoint writers commit from the same snapshot. The existing batch APIs retain their generation checks.

KeyRange validates all point reads (including misses), inclusive scans (including empty gaps), and write keys (including blind writes) against the latest root. It compares the original snapshots without local edits. If validation succeeds, it merges the edits into the latest tree. Changes outside these keys and ranges are preserved. A changed dependency returns `WouldBlock`. Refresh and repeat the transaction from its first read.

All decisions must use transaction reads. Key order must define canonical identity and value equality must reflect every observable field. A value that changes and returns to its original state passes validation. Use Generation if intervening publications matter. Staging is concurrent. Validation, page writes and root publication share one exclusive lock. After a generation change, scans are materialized again on both snapshots under that lock. Large or overlapping ranges can delay other commits.

```rust
# #[cfg(feature = "postcard")]
# fn transfer(db: &mut persist_collections::DurableBPlusTree<u64,u64,persist_collections::Postcard>) -> std::io::Result<()> {
use persist_collections::{CachePolicy, ConcurrencyControl};
let mut tx = db.begin_transaction(ConcurrencyControl::KeyRange, CachePolicy::Disabled)?;
if tx.range(&10, &19)?.is_empty() {
    tx.put(10, 1);
}
tx.commit()?;
# Ok(())
# }
```

#### Versioned validation

Choose `ConcurrencyControl::VersionHistory` for KeyRange value semantics without repeating data queries. While subscribed, writers group changes by key in blocks of up to 32 distinct keys. Each `history/g.delta` describes the transition **from** generation g. The writer syncs this file and its directory before publishing the root. A checksummed link before the manifest binds the index. Validation reads each intervening index and only the blocks overlapping requested points or inclusive intervals. It checks selected block checksums and compares the earliest before and latest after per dependency. A→B→A passes. Invalid links, indexes or selected blocks abort validation. Skipped blocks are not scrubbed.

All processes must upgrade together with no live transactions. Keep `history.lock` and reserve the `history/` directory for the library. A compaction links generations with an empty delta. Old inline records are reclaimed by arena compaction. New files cost extra syncs and memory for a batch. Long transactions still traverse many generation indexes.

#### History collection

Call `db.collect_history(policy)?` explicitly, for example during maintenance. The return value reports `oldest_active`, `files_removed` and `bytes_reclaimed` (logical file lengths). The anchor lock serializes the sweep with registration and publication. Generation pins use shared file locks across processes. Process death releases them. The default protects every segment from the oldest pin onwards. When none remain, all published segments are eligible.

Use `collect_history_with(strategy, policy)` to select liveness independently from retention. The existing `collect_history(policy)` uses Watermark. All nine combinations protect the published changes required by active VersionHistory transactions. The policy can retain additional files.

| HistoryGcStrategy | How it protects history |
| --- | --- |
| `Watermark` | Keep generations at or above the oldest pin. Recommended for a linear history. |
| `ReferenceCounting` | Recompute the first generation with a positive reference count from unsorted pins and check it against the scan minimum. This protects the same files as Watermark. The last reader releases a shared pin. |
| `MarkAndSweep` | Trace checksummed predecessor links from the current manifest to the oldest pin before deleting. This costs extra reads but can release unreferenced files in compaction gaps. A broken link or missing reachable file aborts the sweep before delta deletion. |

The guarantee concerns committed history. Physical orphan files can differ between strategies.

```rust
# #[cfg(feature = "postcard")]
# fn sweep(db: &persist_collections::DurableBPlusTree<u64,u64,persist_collections::Postcard>) -> std::io::Result<()> {
use persist_collections::{HistoryGcPolicy, HistoryGcStrategy};
let stats = db.collect_history_with(
    HistoryGcStrategy::MarkAndSweep,
    HistoryGcPolicy::Incremental { max_files: 16 },
)?;
# let _ = stats;
# Ok(())
# }
```

| HistoryGcPolicy | Eligible files removed per call |
| --- | --- |
| `Eager` | All |
| `KeepRecent(n)` | Preserve files based in the last n generation numbers as well |
| `Incremental { max_files }` | At most max_files, oldest eligible deltas first |

`collect_history_paced(strategy, keep_recent, max_files)` combines recent retention with a cap. Each call targets a quarter of eligible files rounded up. Repeated syncs can increase total time and tail latency. Use this option to bound unlink counts, not as a latency guarantee.

The limit covers delta and abandoned staging files. It does not bound directory scans, stale pin cleanup or lock time. Repeating a sweep after interruption is safe. Retention does not provide historical snapshot access. No background worker is started.

#### Adaptive history collection

`Auto.adaptive_history_gc()` creates one stateful controller per store. Use `tick(&db)` to observe and act once, or use `run` on a dedicated thread for automatic scheduling. No work is attached to inserts. The existing optimizer Controller ranks Watermark, ReferenceCounting and MarkAndSweep by estimated latency with a switching penalty and two-observation hysteresis. It learns a moving average of elapsed microseconds per inspected file. Initial costs are heuristics. With no ordinary candidates but gaps in a pinned interval, it tries tracing to find unreachable files.

The [Lean proof](verification/lean/HistoryGc.lean) checks the Rust ranking, budget and scheduling kernels. A switch adds 20 estimated microseconds. The recommendation minimizes this one-step score capped at the u64 maximum. A valid incumbent can remain until the alternative is confirmed. This does not guarantee the fastest actual sweep.

The [forecast proof](verification/lean/HistoryForecast.lean) starts at elapsed nanoseconds. It rounds microseconds per file up, divides by at least one file, and updates only the sampled strategy. The first measurement replaces the initial estimate. Later samples use three parts old estimate and one part new, with saturation before integer division. Growth is measured against the prior file count minus actual removals, with decreases counted as zero.

The [shared controller](verification/lean/ControllerStep.lean) installs the current strategy while a new choice awaits confirmation. A successful hold records the candidate. Failure preserves the active strategy, pending candidate and switch count, so a confirmed candidate can be retried. External side effects remain the installer’s responsibility. [GC integration proof](verification/lean/HistoryController.lean).

The controller observes file counts, logical bytes, active generations, gaps, backlog, file growth and sweep time. A small batch normally uses Eager, a burst may retain two generations, and a large backlog or 64 MiB of history triggers incremental deletion. The budget starts at 16 files and varies between 1 and 256. The 10 ms target is soft. Directory scans, marking, one deletion and sync may take longer. Contention defers the tick. The loop waits 250 ms to 30 s between checks. Each sweep verifies current pins under the anchor lock. `last()` reports the observation, plan, result and next delay. `switches()` counts strategy changes.

If `tick()` returns an I/O error, the controller retains its previous state, including pending choices and cost estimates. Files already removed may stay removed. Retry with a fresh tick. Lock contention returns a successful busy observation. Each busy tick doubles delays below two seconds up to that threshold and preserves longer idle intervals. It leaves pending choices, costs and the deletion budget unchanged.

The example shows startup and shutdown. Keep the sender alive while serving requests. Dropping it or sending `()` stops the loop after any current sweep. Join the thread to observe I/O errors.

```no_run
# #[cfg(feature = "postcard")]
# fn example() -> std::io::Result<()> {
use persist_collections::{Auto, DurableBPlusTree, Postcard};
let db = DurableBPlusTree::<u64, u64, Postcard>::open("stock", 1)?;
let (stop, receiver) = std::sync::mpsc::channel();
let worker = std::thread::spawn(move || {
    Auto.adaptive_history_gc().run(&db, receiver)
});
// Serve requests through another handle to the same tree.
drop(stop);
worker.join().expect("GC thread panicked")?;
# Ok(())
# }
```

#### Dependencies and concurrency anomalies

RAW, WAR and WAW describe order, not necessarily anomalies. Both value strategies assume one tree, with all decision inputs read inside the transaction.

| Name | Example and behavior |
| --- | --- |
| Read After Write (RAW) | Read a previous write. Own edits are visible, other transactions are visible through the snapshot. |
| Write After Read (WAR) | B writes what A read. If B commits a changed value first, A fails validation. A can commit first. |
| Write After Write (WAW) | Writers target one key. Changed baseline values reject the later writer even for blind writes. |
| Dirty read / dirty write | Reading or overwriting another uncommitted edit. Staging is private. |
| Lost update | Both increment the same old balance. The second writer detects the changed balance. |
| Non-repeatable read | A concurrent edit changes a repeated lookup. The snapshot stays fixed. |
| Phantom read | Rows appear or disappear on a repeated scan. Reads stay pinned and validation covers inclusive boundaries and gaps. |
| Read skew | Mixing balances from before and after a transfer. One snapshot prevents this. |
| Write skew | Two workers each read the other's availability and go off duty. Validation checks the read dependency even with disjoint writes. |
| ABA | An intervening change is undone. Accepted by value. Choose Generation to detect every publication. |
| Starvation | Repeated conflicts may prevent progress. Bound retries. Fairness is not guaranteed. |

## Get started

Use Rust 1.91 or later with Cargo. The examples were verified with Rust 1.93.1. To try the CLI, clone the repository and run:

```sh
git clone https://github.com/YoshiakiNishimura/persist-collections.git
cd persist-collections
cargo run -- --help
```

The examples below create files in the current directory. To keep those files outside the checkout, run from a working directory and use `cargo run --manifest-path /path/to/persist-collections/Cargo.toml --` before the CLI arguments.

To use the library in your Rust project, add this entry to your `Cargo.toml`:

```toml
[dependencies]
persist-collections = { git = "https://github.com/YoshiakiNishimura/persist-collections.git" }
```

Pin the `rev` field to a tested commit when you need reproducible dependency versions.

## One API for persistent ID records

[Lean proof of strategy selection](verification/lean/Planner.lean) compares the extracted Rust decisions with the integrated model given matching cost inputs. The [cost proof](verification/lean/CostProof.lean) derives these inputs from collection sizes, interval bounds, statistics and posting lengths. Ties favor a full scan, then an ordered range, then a hash lookup.

Use `RecordStore<F>` with the default features, or enable `json` and `checksum` plus the desired codec. The session uses the CLI file formats and lock paths. A competing open returns `WouldBlock`. Close the session before reopening. Changing the storage type does not convert files.

| Persistence | Path | Saved | Rebuild | WalDelta |
| --- | --- | --- | --- | --- |
| `Snapshot` | File | Yes | Yes | No |
| `Wal` | Existing directory | Yes | Yes | Yes |
| `CowBTree` | Existing directory | Yes | Yes | No |

`StoreOptions::new(kind)` defaults to Auto, Exact, Immediate and Rebuild. `validate()` rejects unsupported recovery before file I/O. The example deliberately requests hash lookup while the index is dirty.

```rust
# #[cfg(all(feature="json",feature="checksum"))]
# fn example() -> std::io::Result<()> {
use persist_collections::{
    AccessPath, IndexRecovery, Json, Maintenance, Persistence, RecordPredicate,
    RecordStore, SearchMode, StatisticsMode, StoreOptions,
};

let dir = tempfile::tempdir()?;
let options = StoreOptions {
    persistence: Persistence::CowBTree,
    search: SearchMode::HashLookup,
    statistics: StatisticsMode::Exact,
    maintenance: Maintenance::Deferred,
    recovery: IndexRecovery::Rebuild,
};
let mut db = RecordStore::<Json>::open(dir.path(), options)?;
let id = db.insert("note".into())?;
let p = RecordPredicate::TextEq("note");
assert_eq!(db.explain(&p)?.path, AccessPath::FullScan);
db.flush_index()?;
assert_eq!(db.explain(&p)?.path, AccessPath::HashLookup);
db.set_search(SearchMode::Auto);
assert_eq!(db.restrict(p.clone())?[0].id(), id);
drop(db);

let db = RecordStore::<Json>::open(dir.path(), options)?;
assert_eq!(db.restrict(p)?[0].text(), "note");
# Ok(())
# }
# fn main() -> std::io::Result<()> {
# #[cfg(all(feature="json",feature="checksum"))]
# example()?;
# Ok(())
# }
```

- **Search** — `set_search` selects FullScan, OrderedRange, HashLookup or Auto. `explain` shows the actual path and `hash_unavailable`. A manual hash request scans if the index is dirty or there is no text equality. Auto compares eligible costs. Use `visit` for a callback or `restrict` for owned rows.
- **Statistics** — `set_statistics` selects None, Histogram or Exact. Use `refresh_statistics()` to refresh a histogram. Stale estimates never limit the search. Exact distribution counts are disabled while dirty.
- **Maintenance** — `set_maintenance` selects Immediate, Deferred or Rebuild. Changes to the policy flush pending edits. `flush_index()` only refreshes memory.
- **Recovery** — Saved flushes and publishes a checked secondary image after each primary update. Reserve the sibling suffix `.secondary.saved` for snapshots and the file `secondary.saved` inside a store directory. Rebuild ignores these images. WalDelta replays changes from a WAL checkpoint. `checkpoint()` publishes the WAL base or refreshes a Saved image. Check `loaded_index()` and `index_save_error()` separately from the primary result. Reopen after primary write errors.

COW uses native page visits for scans and ranges and point reads for hash candidates. The session also materializes the primary records at open for maintenance and full image validation, using memory proportional to the data. The [compatibility tests](tests/record_store.rs) cover 252 supported settings. See the [Lean contract](verification/README.md#cross-backend-recovery).

## Collection contracts

`CollectionShape::SHAPE` describes the logical structure of the type:

| Type | Contract | Addressing | Length | Order | Duplicate values |
| --- | --- | --- | --- | --- | --- |
| `Vec<T>` | `vec@1` | Position | Variable | Position | Allowed |
| `[T; N]` | `array@1` | Position | Fixed at `N` | Position | Allowed |
| `IdRecords` | `id_records@1` | Stable unique ID | Variable | Ascending ID | Allowed |

```rust
use persist_collections::{CollectionShape, IdRecords, Length};

fn main() -> std::io::Result<()> {
    assert_eq!(<[u32; 8]>::SHAPE.length, Length::Fixed(8));
    assert_eq!(IdRecords::SHAPE.family, "id_records");
    assert_eq!(IdRecords::SHAPE.version, 1);

    let mut records = IdRecords::empty();
    let change = records.prepare_insert("note".into())?;
    records.apply(change)?;
    assert_eq!(records.restrict(1..=1)[0].text(), "note");
    Ok(())
}
```

`restrict` selects within the collection's addressing domain. `apply` takes a change permitted by that collection's contract. For `IdRecords`, the domain is the set of present IDs, and the allocation counter is part of the state. Deletion preserves the counter and other IDs. A published family and version keep their meaning. Array length is a parameter of `array@1`.

Shape metadata is built into every supported collection type. It can be read without a collection instance or a codec. The contract version describes logical behavior and is independent from any file format version. The metadata itself lives in the Rust type.

## Common collection operations

`restrict(&collection, selector)` yields original addresses and borrowed values. `All` traverses every entry, `One(key)` yields zero or one entry, and `Matching(predicate)` filters the ordered traversal lazily. Use `.next()` to take the first match.

```rust
use persist_collections::{All, Matching, One, RemoveAt, ReplaceAt, apply, restrict};

fn main() -> std::io::Result<()> {
    let mut values = vec![10, 20, 30];
    assert_eq!(restrict(&values, All).count(), 3);
    assert_eq!(restrict(&values, One(1)).next(), Some((1, &20)));
    let selected = restrict(&values, Matching(|_, value: &i32| *value > 10));
    assert_eq!(selected.map(|(position, _)| position).collect::<Vec<_>>(), [1, 2]);

    apply(&mut values, ReplaceAt { at: 1, value: 99 })?;
    let mut slots = [10, 20, 30];
    apply(&mut slots, ReplaceAt { at: 1, value: 99 })?;
    apply(&mut values, RemoveAt { at: 1 })?;
    Ok(())
}
```

`apply` accepts rules supported by the collection. `ReplaceAt` requires `ReplacePosition` and changes the value at one existing position while preserving the domain. `RemoveAt` requires `RemovePosition` and removes one position, shifting subsequent positions down. Vectors support both capabilities. Fixed arrays support replacement. These requirements are checked at compile time, and the shape metadata describes the collection's contract. The existing `VecChange`, `ArrayChange`, and `IdChange` types are also accepted.

A `One` selection over `IdRecords` takes a stable ID and uses binary search. Apply changes in memory, then use the chosen backend to save them when needed.

| Rule | Required capability | Supported collections |
| --- | --- | --- |
| `Between(bounds)` | Ascending addresses and direct interval traversal | Vectors, arrays, ID records, persistent ordered maps |
| `ReplaceAt` | Replace at an existing position, preserving the domain | Vectors, arrays |
| `PushBack` | Append while preserving existing positions | Vectors |
| `InsertAt` / `RemoveAt` | Shift positions on insertion or removal | Vectors |
| `InsertAllocated` | Insert an assigned key and advance its allocation state | ID records |
| `Associate` | Associate a key with a value, replacing an existing association | Persistent ordered maps |
| `RemoveByKey` | Remove a unique key while preserving all remaining keys | ID records, persistent ordered maps |

`Between(2..=4)` selects addresses 2 through 4 that exist, keeping their original addresses. `prepare_insert` determines the assigned ID. `InsertAllocated` applies that explicit change during both normal writes and WAL replay. The original change enums delegate to these rules, and their serialized forms remain compatible with existing logs.

## Persistent B+ tree

`PersistentBPlusTree<K, V>` represents a finite partial function from a totally
ordered key set `K` to an unrestricted value set `V`. Persistence here is the
data-structure property: an update returns a new version while the old version
remains readable. It does not mean that the versions have been written to disk.

```rust
use persist_collections::{Associate, One, PersistentBPlusTree, apply, restrict};

let empty = PersistentBPlusTree::new();
let mut first = empty.clone();
apply(&mut first, Associate { key: "a", value: 1 })?;
let mut second = first.clone();
apply(&mut second, Associate { key: "b", value: 2 })?;

assert_eq!(restrict(&first, One("a")).next(), Some(("a", &1)));
assert!(restrict(&first, One("b")).next().is_none());
assert_eq!(restrict(&second, One("b")).next(), Some(("b", &2)));
# Ok::<(), std::io::Error>(())
```

Updates copy only the path from the changed leaf to the root. All other pages
are shared by `Arc`, so cloning a version is constant time and values do not
need to implement `Clone`. Dropping an old version releases pages that no
remaining version uses.

`restrict` with `All` traverses one version in ascending key order. `Between`
starts at a key interval instead of scanning earlier entries. Deletion may leave partly
filled pages; `compacted` constructs a densely packed version while continuing
to share the stored values. `stats` reports entries, page counts, and height so
a caller can decide when rebuilding is worthwhile.

The tree is a logical in-memory data structure. Snapshot formats, WAL,
copy-on-write files, locking, and durable root publication remain independent
storage concerns.

## Comparable physical costs

Logical `restrict` and restricted `apply` semantics do not choose a physical
storage strategy. The `cost` module makes that freedom measurable. A
`StrategyCostModel` defines integer formulae for bytes read and written,
abstract work, peak memory, sync operations, and allocation at one
`WorkloadScale`. Formula evaluation uses saturating arithmetic and rejects
undefined division or logarithms instead of making a strategy look
artificially cheap.

`CostVector::pareto_compare` compares every resource dimension without hiding
tradeoffs behind arbitrary weights. `CostSample` records elapsed time and an
exact write-amplification ratio for measurements. The included whole-value
serialization and path-copying B+ tree models are examples; applications may
supply different formulae without changing the logical database.

For data size `N`, logical change size `d`, page size `P`, fanout `F`, and
collection count `C`, the examples expose the contrast directly: whole-value
serialization writes `N`, while the illustrative path-copying model writes
`d + P(ceil(log_F(ceil(N/P))) + ceil(log_F(max(C, 1))) + 2)`. Both formulae
are evaluated at the same workload point, so a strategy decision remains
separate from the collection semantics.

## Restricted apply

The database primitive is not the representation-level `apply` helper above.
It is a closed partial operation over a validated state set. The internal
restricted operation defines that set, one complete change language, and its
transition. Its validated-state wrapper keeps the value private, admits
externally loaded values only through validation, and validates every proposed
result before returning another valid state. A failed transition leaves the
original state unchanged.

`ConstrainedDatabaseSystem<T, D>` specializes this boundary for databases. It
accepts only `DatabaseOperation::{Begin, Change, Rollback, Commit}`. A `Change`
contains `D::Change`, so an arbitrary new rule is not silently admitted. The
system checks that ROOT exists and that no candidate claims a generation newer
than ROOT both when raw state enters the boundary and after every operation.
There is no mutable or raw-state accessor on the constrained database type.

For `Database<N, PersistentBPlusTree<K, V>>`, the more specific
`DatabaseChange<N, K, V>` is the closed nested change language. It makes
collection creation and removal explicit and carries one `MapChange<K, V>` for
an existing named collection. Both durable database strategies use this same
language; the storage strategy cannot change its logical result.

Databases whose collections have different key and value types use
`HeterogeneousDatabaseSystem<T, N, C, P>`. Here `C` is an application-defined
sum type: each enum variant contains one concrete collection type, and its
`C::Change` is a corresponding sum of the allowed changes. `CollectionFamily`
assigns every variant a stable `CollectionSchema { identity, version }`, checks
the invariant belonging to that variant, and applies its closed change
language. The system rejects a change whose declared schema differs from the
stored variant, then checks the variant invariant again after the change.
Each database entry is a `CollectionInstance<C>` that persists the schema
witness beside the value. Loading rejects a witness that no longer agrees with
the decoded variant.

`DatabaseConstraint<N, C>` is deliberately separate. It checks relations over
the complete database, including permitted name/schema pairs, references
between collections, and agreement between primary data and indexes. A batch
checks each collection while it is changed and checks the database predicate on
the final candidate. This permits an index and its primary collection to be
updated in either order within one atomic batch without admitting an invalid
published database. The unconstrained relation is available explicitly as
`NoDatabaseConstraint`.

`CompleteIncrementalConstraint<R>` expresses a database predicate as a finite
set of independently checkable rules. Every rule declares either the exact
collection names it observes or `All`, and receives only that projected
database. After a closed batch changes the name set `Delta`, the system checks
exactly the rules whose dependencies intersect `Delta`. An unaffected rule has
the same observation as it had in the already-valid source database, so the
differential decision is both sound and complete with respect to checking all
rules. Durable validation loads only the union of affected dependencies. A
plain `DatabaseConstraint`, or a rule declaring `All`, keeps the full-load
path.

Mathematically, a heterogeneous database is the finite partial function
`N -> Sigma(s in S). C_s`: an entry contains both its schema witness `s` and a
value in that schema's collection set `C_s`. The family enum is Rust's tagged
representation of this dependent sum. It avoids type-name inference, JSON
fallbacks, and unchecked downcasts; schema identity and version are durable,
application-owned data.

Schema evolution is another closed family operation. A
`MigrateCollection` declares its source and target `CollectionSchema`, must
preserve the logical identity, and must advance the version. It consumes the
old variant and produces the new variant, possibly with different key and
value types. The migrated collection and final database predicate are checked
before commit, so ROOT never exposes a mixture of the old and new contract.

`ApplyBatch<R>` is a derived rule, not another primitive. It is the finite
left-to-right composition of `apply` over rules `R`. The implementation applies
the sequence to a cloned candidate, adopts it only after every element
succeeds, and treats an empty sequence as the identity. Database
`change_batch` accepts `ApplyBatch<DatabaseChange<...>>`; both durable strategies
publish and sync the complete batch once. A one-element `change` delegates to
that same path.

Mathematically, the admitted operation is a partial function
`apply_D : D x Delta -> D`. Rust represents `D` with values constructible only
through the validated boundary, and `Delta` with the associated closed change
enum. Validation of the candidate enforces closure: every successful result
belongs to the same state set. Adding a high-level database function therefore
means composing `DatabaseOperation` values; it cannot publish a new database
state directly.

## Database as one set

`Database<N, C>` is the finite partial function from collection names `N` to
collections `C`. `ConstrainedDatabaseSystem<T, D>` contains one persistent set
whose elements are database versions. Its private ROOT element is the adopted
database; candidate addresses name other elements of the same set. There is no
separate public `State` object or mutable raw-system access.

Mathematically, if `D` is the set of possible databases, `R` is the graph of
`restrict`, `A` is the graph of `apply`, and `r` is the adopted element, the
system is the set-coded tuple `DB = <D, R, A, r>`. Rust keeps the raw set and
ROOT address behind `ConstrainedDatabaseSystem`, exposes observation through
`root`, and exposes transitions through its constrained `apply`. Lifecycle
operations are the closed `DatabaseOperation` variants:

- `Begin` clones ROOT into a candidate.
- `Change` accepts only the database collection's declared `D::Change`.
- `Rollback` removes one candidate.
- `Commit` replaces ROOT and removes the candidate atomically in the logical set.

Each candidate records the ROOT generation from which it started. A candidate
cannot replace ROOT after another candidate has committed. The physical
two-slot root anchor only publishes the resulting constrained state; it is not
another logical collection operation.

### Rust-to-Lean connection

The generation checks at this boundary, the differential/full constraint
decisions, and the integer ceiling-division used by cost formulae live in the
small `persist-collections-proof-kernel` Rust crate. Production code depends on
those exact functions. Aeneas extracts that
crate into Lean, and the proofs import the generated definitions rather than a
handwritten copy. CI regenerates the Lean files and rejects drift before
checking the proofs. See [Rust implementation proof bridge](verification/README.md)
for the pinned tools, commands, guarantees, and current proof boundary.
The [proof map](docs/proof-map.md) lists, for each kernel function and source
file, whether a proof about extracted Rust, a handwritten model or only tests
stand behind it.

### Durable publication

`DurableBPlusTree<K, V, F>` connects that model to two alternating append-only
page arenas.
The fixed 128-byte anchor contains two independently checksummed 64-byte slots.
Each slot records a caller-defined schema identifier, physical generation,
active arena, committed page-file end, and root-manifest location. A publication:

1. locks the store and compares the expected physical generation,
2. truncates any unpublished tail left by an interrupted writer,
3. writes copy-on-write B+ tree pages and one root manifest,
4. syncs the page file, and
5. publishes the root anchor.

Initialization and generation one use complete, synced 128-byte temporary
images in the store directory. The first root atomically replaces the
blank anchor. Later generations write and sync only the inactive slot.
Opening rejects a schema mismatch in either valid slot, then selects the newest checksum-valid anchor.
A torn slot rejected by the checksum can expose the previous slot.
If the selected manifest or root page fails to load, the operation
returns the error. Falling back after that point could let a stale
writer truncate committed data. Recovery assumes atomic
replacement, durable directory entries and detection of torn slots.
Directory sync is implemented on Unix. If both slots are invalid and
the anchor contains nonzero data, opening fails with `InvalidData`.

`DurableDatabaseSystem<T, N, K, V, F>` is the default database strategy for
`Database<N, Database<K, V>>`. It stores three separately copy-on-write levels
in the same page arena:

```text
system ROOT -> database ROOT -> named collection ROOT -> key/value pages
```

ROOT and candidates contain database-root references; database pages contain
collection-root references. Both durable strategies accept the same closed
`DatabaseChange` language: `CreateCollection`, `ApplyToCollection`, and
`RemoveCollection`. `ApplyToCollection` carries one native `MapChange<K, V>`.
The default strategy therefore descends directly to that key and writes one
collection path, one database path, one system path, and the manifest; it does
not materialize or compare the complete collection. Unchanged collections and
pages remain shared. A missing collection is rejected instead of being created
implicitly. `begin`, `change`, `rollback`, and `commit` retain their logical
meaning, and commit replaces ROOT and removes the candidate in one physical
publication.

`change_batch` composes any finite number of these logical changes while the
page writer remains private. If one change fails, no new root is published;
the next writer truncates the unpublished tail. A successful batch writes all
changed paths and performs one anchor publication and synchronization.

`DurableHeterogeneousDatabaseSystem<T, N, C, P, F>` applies the same physical
layout to a `CollectionFamily`. A database page stores each collection's
`CollectionSchema`, encoded typed ROOT, and length. `DurableCollectionFamily`
dispatches the closed collection/change enums to typed page operations; schema
agreement is checked before decoding. An update writes only the selected typed
tree path and its containing database and system paths. Unchanged typed roots
remain shared.

A durable schema migration reconstructs only its selected collection as a new
immutable typed B+ tree. The old typed root remains reachable from the adopted
database while the migration is only a candidate. Commit atomically advances
the database ROOT to the new schema; later compaction reclaims the unreachable
old pages. Ordinary same-schema changes continue to use path-local writes.

Before publication, the durable system materializes the changed collection and
checks its individual predicate. It also compares the result with the family's
ordinary logical `apply_change`, rejecting a physical dispatcher that produced
a different observable collection. The final candidate database is then
materialized and checked with `DatabaseConstraint`. A failed individual,
equivalence, or whole-database check publishes no anchor. Open, refresh,
commit, and compaction pass through the same predicates.

`WholeValueDurableDatabaseSystem<T, D, F>` keeps the former whole-value
serialization strategy as an explicit comparison baseline. It applies the same
`DatabaseChange` in memory before serializing the complete candidate. The test
suite checks that both physical strategies produce the same logical ROOT. The
schema identifier is part of the application's on-disk format and must change
when its strategy or encoded key/value contract changes.

Whole-value handles keep the cached database and physical generation
together. A failed update, compaction or refresh preserves both. On
`WouldBlock`, call `refresh()` and reconsider the operation against
the refreshed state. After uncertain I/O, check durable state before
retrying. A preserved cache says nothing about publication on disk.

`compact(expected_generation)` traverses only pages reachable from the current
root, bulk-builds densely packed leaves and branches in the inactive arena, and
syncs that arena. It then publishes the compacted root to both anchor slots in
sequence. Only after both slots can recover the new arena does it remove the old
one. The returned `CompactionStats` reports entry count, physical generation,
and bytes before, after, and reclaimed. `DurableDatabaseSystem::compact` follows
every database and collection ROOT reachable from ROOT or a retained candidate,
preserves shared database roots, and omits unreachable pages.

## Ordered-map representations

Detailed invariants, implementation boundaries, and primary references are in
[Ordered-map data structures](docs/ordered-map-structures.md). The
[Japanese version](docs/ordered-map-structures.ja.md) is maintained alongside
it.

The public collection contract remains `restrict` and `apply` for every
representation. `restrict` observes the finite partial function and `apply`
changes the selected version. Clone a persistent map before `apply` to retain
the previous version; unchanged structure remains shared. `FiniteOrderedMap`
is the representation-comparison adapter used by the common workload, not a
second logical operation set.

| Type | Representation | Intended experiment |
| --- | --- | --- |
| `PersistentRedBlackTree` | left-leaning red-black tree | deterministic one-entry-per-node baseline |
| `PersistentPaCTree` | weight-balanced binary tree with blocked leaves | cheap path copying with fewer allocations |
| `PersistentZipZipTree` | key-ranked zip-zip tree | compact randomized balancing and history-independent shape |
| `PersistentBPlusTree` | multiway branches and sorted leaf pages | range traversal and page-oriented storage |
| `PersistentBufferedTree` | ordered update buffer over a B+ tree | measure the effect of batching updates before adopting a full B-epsilon tree |
| `PersistentPackedMemoryMap` | sorted gapped array with local segment redistribution | scan locality and the cost of making a PMA immutable |

The packed map also accepts `AssociateBatch` and `RemoveBatch` through `apply`;
each batch performs one final redistribution so the comparison includes the
workload for which packed arrays are designed.

The PaC-tree type implements the core blocked-leaf representation. It does not
yet include compressed encodings or a parallel scheduler. The buffered tree is
a two-level experiment and does not claim the multi-level I/O complexity of a
full B-epsilon tree. The packed map is a persistent PMA baseline; it is not the
batch-parallel CPMA algorithm. These boundaries are part of the public
documentation so benchmark results cannot be mistaken for the corresponding
papers' complete systems.

Run the same deterministic workload against every representation with:

```sh
cargo run --release --example compare_ordered_maps
```

The example is a local comparison, not a stable performance test. Use a proper
benchmark harness and representative key/value sizes before choosing a default.

## In memory

```rust
use persist_collections::Stored;

fn main() {
    let mut numbers = Stored::memory(vec![1, 2]);
    numbers.get_mut().push(3);
    assert_eq!(numbers.into_inner(), vec![1, 2, 3]);
}
```

Memory mode accepts elements without Serde traits.

## JSON snapshots

Run this example in a working directory with a fresh `slots.json`:

```rust,ignore
use persist_collections::JsonSnapshot;

fn main() -> std::io::Result<()> {
    let mut slots = JsonSnapshot::new("slots.json")?.open_array([0, 0, 0])?;
    slots.get_mut()[1] = 42;
    slots.save()?;

    let reopened = JsonSnapshot::new("slots.json")?.open_array([0, 0, 0])?;
    assert_eq!(reopened.get()[1], 42);
    Ok(())
}
```

For vectors, call `open_vec(vec![1, 2])` with the initial value. Both methods use the initial value when opening the path returns `NotFound`. The first call to `save()` creates the file if its parent directory exists. Malformed JSON, deserialization errors, and a fixed-length array with the wrong number of elements return errors. Opening requires deserializable elements and saving requires serializable elements. The file stores a plain JSON array using Serde's JSON representation.

Each `save()` writes the entire collection to a temporary file in the same directory, syncs the file contents, and replaces the destination. On Unix, it then syncs the parent directory. If that last step fails, the destination may already contain the new snapshot even though save returned an error. On other platforms, the parent directory is left unsynced. Atomic replacement and power-loss durability depend on the filesystem. Saving replaces the destination entry, including a symlink, with a new file and can change file permissions. Use a path in a directory you control. There is no automatic save on drop or interprocess locking. Coordinate writers to the same path externally, including the read-modify-save cycle. Otherwise the last successful replacement wins.

Use the `Save<C>` trait and `Stored::with_backend` to add another backend. Loading is part of the backend's own API.

`open_value` also accepts a Serde type, such as a struct containing a collection and its metadata. The decoder reads directly into that type. To derive the Serde traits for your own types, add `serde = { version = "1", features = ["derive"] }` to your project's dependencies.

## Choose a snapshot format

`JsonSnapshot`, `MessagePackSnapshot`, and `PostcardSnapshot` provide the same `open_vec`, `open_array`, and `open_value` methods. They share `FileSnapshot<F>` for file I/O and replacement. Implement `SnapshotFormat` and use `FileSnapshot<YourFormat>` to add a codec. The format and collection types are resolved at compile time.

All three codecs and checksum support are enabled by default. To use the library with only Postcard, specify `default-features = false, features = ["postcard"]` in Cargo. Postcard payloads use the [Postcard wire format](https://postcard.jamesmunns.com/wire-format) and are prefixed with a file-format version. They require the matching Rust schema on read. Plan a migration when changing the persisted schema. The Postcard decoder buffers the encoded snapshot in memory.

## Single-collection CLI

Start with a fresh data file so the first two records get IDs 1 and 2:

```sh
cargo run -- records.json insert "first note"
cargo run -- records.json insert "second note"
cargo run -- records.json list
cargo run -- records.json delete 1
cargo run -- records.json list
```

`insert` prints a numeric ID. `list` prints a JSON array of records in ID order, or `[]` for a missing snapshot. `delete` exits successfully without output and reports an error for a missing ID. IDs survive restarts and keep increasing even after deleting all records.

`delete` uses the same commit function for the selected storage strategy as `insert`. A missing ID skips the commit. The exit codes are **0** for a confirmed deletion, **2** for a missing record, **3** when the deletion may already have taken effect, and **1** for other errors. On exit code 3, reopen the store with `list` and check the ID before retrying.

The final `list` prints:

```json
[{"id":2,"text":"second note"}]
```

The CLI stores the next ID and records together in the snapshot. Use a dedicated data path for it. CLI invocations using the same path coordinate through an advisory lock on a persistent sidecar, such as `records.json.lock`. Leave that file in place and use a local filesystem with file-lock support. Other tools and library callers must coordinate independently. On WSL, keep concurrent data files on the Linux filesystem rather than under `/mnt/c`.

JSON is the CLI default. Building the CLI requires the `json`, `msgpack`, `postcard`, and `checksum` features, which are enabled by default. The filename extension has no effect on format selection. To select a binary format, pass it on each invocation:

```sh
cargo run -- --format msgpack records.msgpack insert "first note"
cargo run -- --format msgpack records.msgpack list
cargo run -- --format postcard records.postcard insert "first note"
cargo run -- --format postcard records.postcard list
```

Choose the format when creating a store and use the same selection when reopening it. The CLI prints `list` as JSON for every file format. Existing JSON files continue to work with the default commands.

### Function layers

Each arrow points from a caller to the function it invokes. The logical primitives are `restrict` and `apply`. The preparation step, `prepare_insert`, assigns an ID and builds an insert change. For a normal write, `apply_once` connects the logical operation to the selected commit function. WAL replay passes previously recorded changes directly to `apply`.

```mermaid
flowchart TD
    subgraph CLI["CLI commands"]
        Insert["insert"]
        Delete["delete"]
        List["list"]
    end

    subgraph Upper["Operation layer"]
        InsertOnce["insert_once"]
        DeleteOnce["delete_once"]
        ApplyOnce["apply_once"]
    end

    subgraph Preparation["Change preparation"]
        Prepare["prepare_insert"]
    end

    subgraph Logical["Logical layer · collection primitives"]
        Apply["apply"]
        Restrict["restrict"]
    end

    subgraph Storage["Storage and recovery strategies"]
        Commit["Selected commit function"]
        Save["save() · snapshot or daemon memory"]
        Append["Append and sync WAL"]
        Replay["WAL replay"]
    end

    Insert --> InsertOnce
    Delete --> DeleteOnce
    List -->|"Select all IDs"| Restrict
    InsertOnce --> Prepare
    InsertOnce --> ApplyOnce
    DeleteOnce --> ApplyOnce
    ApplyOnce -->|"Apply to state"| Apply
    ApplyOnce -->|"Commit after apply succeeds"| Commit
    Commit --> Save
    Commit --> Append
    Replay -->|"Apply recorded change"| Apply
```

### How an insert is committed

The CLI models a collection as a finite partial function from IDs to records, with a separate next ID. `restrict` selects records in an ID interval and `list` uses the full interval. `apply` changes the state and is shared by normal writes and WAL replay. Insert preparation determines the ID, and `apply` uses that explicit ID without allocating another one.

The CLI opens and validates the collection. `insert_once` prepares an allocated insert, and `delete_once` supplies the requested ID. Both use `apply_once` to apply the change to a staged state and compose it with the selected commit function. A failure to apply the change skips commit. The CLI prints the insert ID after commit succeeds.

```mermaid
flowchart TD
    Open["Open and validate collection"] --> Insert["Prepare insert or specify delete by ID"]
    Insert --> Prepare["apply_once applies the change to staged state"]
    Prepare --> Prepared{"Change applied?"}
    Prepared -->|Yes| Commit["and_then: pass the applied change and staged state to commit"]
    Prepared -->|No| Failure["Return the error"]
    Commit --> Strategy{"Selected write path"}
    Strategy -->|Snapshot or daemon| Save["Call the backend's save()"]
    Strategy -->|WAL| Log["Append and sync the change record"]
    Save --> Saved{"Commit succeeded?"}
    Log --> Saved
    Saved -->|Yes| Success["Return success and print the ID for an insert"]
    Saved -->|No| Failure
```

The function owns the staged state for this invocation. If save returns an error, the backend may already have applied the update. Reopen the store and inspect the records before retrying when the outcome is unclear.

## Select a file write and recovery strategy

`--strategy snapshot` is the default and writes a full replacement file. `--strategy wal` uses a dedicated directory on a local filesystem. The CLI selects the matching open and commit paths together. The codec is selected independently with `--format` and must match on every subsequent command for that store.

```sh
mkdir wallet-wal
cargo run -- --strategy wal --format postcard wallet-wal insert "first note"
cargo run -- --strategy wal --format postcard wallet-wal list
cargo run -- --strategy wal --format postcard wallet-wal checkpoint
cargo run -- --strategy wal --format postcard wallet-wal insert "second note"
```

Each insert or delete writes one checksummed record with a sequence number, then syncs the log before reporting success. On open, the CLI loads the last checkpoint and replays later entries. Recovery ignores an incomplete final frame and removes it before the next append. A complete frame with a bad checksum or a sequence gap is an error. The directory contains the format metadata, checkpoint, log, and lock file. Keep them together and preserve the lock file.

`checkpoint` publishes the entire current state and its last sequence number. On Unix, the CLI syncs the checkpoint and its directory before reclaiming the log. On Windows, the log is retained because the file backend cannot sync the directory. Checkpoints are manual, so plan for log growth and replay time. The CLI supports logical `backup` from WAL stores and restores it to a new snapshot file. Recovery tests simulate interrupted log writes and an already-published checkpoint with an old log. Physical power-loss recovery remains unverified.

## Copy-on-write B+ tree

Choose `--strategy cow-btree` for a file-backed ordered collection in a new dedicated directory. Internal pages route by ID and leaf pages store records. `get <id>` reads one path and returns a JSON record or `null`. `range <first> <last>` visits the pages intersecting the inclusive interval and streams a JSON array in ID order. The same commands also work with snapshot and WAL stores.

```sh
mkdir tree-store
cargo run -- --strategy cow-btree --format postcard tree-store insert "first note"
cargo run -- --strategy cow-btree --format postcard tree-store get 1
cargo run -- --strategy cow-btree --format postcard tree-store range 1 10
```

The B+ tree defines search, range traversal, and how to split or prune pages. It asks a page store to write new or replacement pages. The copy-on-write strategy writes replacements at fresh locations, syncs the page file, then publishes the new root and next ID together. Readers navigate from the published root.

On Unix, run maintenance under the same store lock as reads and writes.

```sh
cargo run -- --strategy cow-btree --format postcard tree-store reclaim
cargo run -- --strategy cow-btree --format postcard tree-store compact
```

- `reclaim` walks the published tree and prints the total bytes available in up to 4,096 gaps. Later inserts and deletes reuse fitting gaps automatically, preserving backward child references. Run it again to discover newly retired pages.
- `compact` copies live pages to the inactive file, syncs it and its directory, publishes the root, then removes the old file. It prints the reduction in active file length. Allow room for both copies. Interrupted cleanup can leave an inactive file until the next compaction.

**Compatibility:** starting either operation on an initialized store upgrades the root to v2, even if the operation later fails. Older binaries reject v2. Keep the dedicated directory together, including `root`, `pages` and `pages.alternate` when present. Historical root copies cannot pin pages. CLI backup and restore are unavailable for this strategy.

Before reuse or cleanup, the writer syncs the visible directory entry to settle an uncertain publication. Recovery assumes atomic root replacement, reliable file and directory sync, and writes that cannot damage bytes outside their target. Tests interrupt processes and simulate torn writes and alternative root outcomes. They do not test physical power loss.

The [extracted Rust loop proof](verification/lean/OuterLoop.lean) derives
successful termination for a valid tree. The [stack and map proof](verification/lean/Collections.lean)
derives the adapter contract from the page reader and standard collection
models. The [page read proof](verification/lean/PageRead.lean) derives
the reader contract from canonical frame bytes and the codec model.
The [page write proof](verification/lean/PageWrite.lean) connects the extracted
encoder and frame writer to that reader. Under the codec and byte I/O contracts,
reopening a successfully saved tree recovers its keys, values and branch structure
even with unpublished bytes after the recorded end.
The [allocator proof](verification/lean/Allocator.lean) connects the extracted
first-fit loop to reclamation and page writes. Given an ordered scan covering
all recovery candidates, neither reuse nor append overwrites a protected
frame. Every byte cut preserves recovery at or above the confirmed version.
The [induction over repeated allocations](verification/lean/Repeated.lean)
extends this to any finite number of reservations in one update. New pages
are pairwise disjoint and the remaining gaps exclude them all.
The [cross-update proof](verification/lean/Updates.lean) carries remaining
gaps across publications. It protects old and pending roots until confirmation.
It requires frame provenance for each new root and a complete ordered
candidate scan whenever gaps are rebuilt.
The [edit proof](verification/lean/Origins.lean) derives that provenance
for modeled insertions and deletions, including cascading splits and root
promotion, from local page writes and a successful walk of the result.
The [recursive edit proof](verification/lean/Recursive.lean) checks the
Rust function shared by insert and delete. It proves termination under
backward child links and returning callbacks, and derives the recursive
edit trace from local page contracts. A missing delete skips parent writes.
The [child selection proof](verification/lean/Routing.lean) checks the
extracted binary search shared by point reads, range starts and edits.
It chooses the rightmost fence at or below the key, falling back to the
first child. For a well-formed tree, an existing row is in that child.
The [leaf search proof](verification/lean/LeafSearch.lean) verifies the
extracted binary search shared by get, insert and delete. On strictly
increasing keys it finds the unique match or the exact insertion gap.
The positional edits produce the same rows as the logical update model.
The [point lookup proof](verification/lean/PointGet.lean) connects both
searches to the extracted get loop. On a readable, well-formed version,
get returns a value exactly when that key and value occur together in
the logical rows. A failed page read propagates its error.
The [range visit proof](verification/lean/RangeVisit.lean) verifies the
extracted traversal from a pinned root through the final callback. A
successful scan emits exactly the inclusive ID restriction in ascending
order with no duplicate IDs. Applying the original predicate after range
pruning preserves the full filtered result.
Rust tests exercise the standard collections and all three page formats.
Together these proofs supply the [walk](verification/lean/Walk.lean) used by the
[maintenance proofs](verification/lean/Maintenance.lean).
For each root, the recorded addresses equal the addresses reachable by decoding
its frames. The recovery proof uses the union for multiple candidates, or the
visible root alone after a successful directory sync. See the
[proof boundary](verification/README.md#reachable-frames) for assumptions.

## Compose restrictions by condition

Combine typed predicates with `.and(...)` and pass the result to `restrict`. Intersecting two predicates selects the same entries as applying the two restrictions in sequence.

```rust
use persist_collections::{IdRecords, RecordPredicate, restrict};

fn main() -> std::io::Result<()> {
    let mut records = IdRecords::empty();
    records.apply(records.prepare_insert("note".into())?)?;
    let condition = RecordPredicate::IdBetween(1..=10).and(RecordPredicate::TextEq("note"));
    assert_eq!(restrict(&records, condition).map(|(id, _)| id).collect::<Vec<_>>(), [1]);
    Ok(())
}
```

The CLI `query <text> [<first-id> <last-id>]` matches exact text. The optional inclusive ID interval is composed with the text condition. A B+ tree uses the interval to start the read and checks the text only on the candidates it visits. A text-only query traverses the whole collection.

The [Lean 4 model](lean/README.md) proves ordered result equivalence for predicate composition and ID range pruning.

### Choosing a search strategy

```rust
use persist_collections::{AssociateKey, FullScan, OrderedRange, PersistentBPlusTree,
                          RecordPredicate, restrict};

let mut tree = PersistentBPlusTree::new();
tree.associate_key(2, "note")?;
tree.associate_key(5, "other")?;
tree.associate_key(9, "note")?;
let p = RecordPredicate::IdBetween(1..=6).and(RecordPredicate::TextEq("note"));
let scan = restrict(&tree, p.clone().using(FullScan));
let indexed = restrict(&tree, p.using(OrderedRange));
assert!(scan.eq(indexed));
# Ok::<(), std::io::Error>(())
```

Both return only key 2. `FullScan` walks every entry. `OrderedRange` uses the collection’s ordered access path. On `PersistentBPlusTree` it seeks the lower bound and buffers the candidate references before filtering. A text-only predicate covers all keys, including zero. Both strategies also work with `IdRecords`, where the default remains ordered range search.

Implement `SearchStrategy` for a new candidate source. A hash index must supply every match from the same version once in entry order, for example by keeping sorted ID lists and falling back to a scan for unsupported conditions. The shared filter checks the original predicate. See the [Lean equivalence proof](verification/lean/SearchStrategy.lean).

### Automatic query planning

```rust
use persist_collections::{AccessPath, AssociateKey, Auto, PersistentBPlusTree,
                          RecordPredicate, restrict};

let mut tree = PersistentBPlusTree::new();
for id in 0..64 {
    tree.associate_key(id, "note")?;
}
let p = RecordPredicate::IdBetween(7..=7).and(RecordPredicate::TextEq("note"));
let plan = Auto.explain(&tree, &p);
assert_eq!(plan.path, AccessPath::OrderedRange);
assert_eq!(restrict(&tree, p.using(Auto)).count(), 1);
assert_eq!(Auto.explain(&tree, &RecordPredicate::TextEq("note")).path,
           AccessPath::FullScan);
# Ok::<(), std::io::Error>(())
```

Opt in with `using(Auto)`. The planner checks unique ascending addresses and reads the version’s count n without scanning. For an inclusive ID interval, k is the smaller of n and the interval width. This upper bound can overestimate sparse ranges. Text equality alone gives k = n.

The [verified planner arithmetic](verification/lean/CostProof.lean) computes seek work h = ceil(log₂ n), zero for n ≤ 1. Compare n scan units against h + 2k for a `PersistentBPlusTree<u64, _>` (seek, buffer, filter) or 2h + k for `IdRecords` (two slice boundaries, filter). For the example, the tree costs 8 units versus 64. Ties and unavailable estimates select a full scan. Streaming COW uses h + k. Work saturates at the u64 maximum. These estimates describe work to consume all results. Actual timings vary. [Lean proves result equivalence for arbitrary estimates](verification/lean/Optimizer.lean).

### Optional distribution statistics

```rust
use persist_collections::{AccessPath, AssociateKey, Auto, Histogram,
                          PersistentBPlusTree, RecordPredicate, restrict};

let mut tree = PersistentBPlusTree::new();
for i in 0..128 {
    tree.associate_key(i * 1000, if i % 2 == 0 { "a" } else { "b" })?;
}
let stats = Histogram::analyze(&tree);
let p = RecordPredicate::IdBetween(0..=3000).and(RecordPredicate::TextEq("a"));
let plan = Auto.with_statistics(&stats).explain(&tree, &p);
assert_eq!(Auto.explain(&tree, &p).path, AccessPath::FullScan);
assert_eq!(plan.path, AccessPath::OrderedRange);
assert_eq!(plan.estimated_candidates, 4);
assert_eq!(plan.estimated_matches, Some(2));

tree.associate_key(7, "a")?;
assert_eq!(restrict(&tree, p.using(Auto.with_statistics(&stats))).count(), 3);
# Ok::<(), std::io::Error>(())
```

[The Lean proof](verification/lean/Histogram.lean) follows the extracted Rust loops from ordered input through bucket formation, candidate estimation and path selection. The sampled version may be older than the query. Text frequencies affect the reported match estimate. Path selection uses range candidates and the live posting length.

Call `Histogram::analyze` explicitly to collect or refresh a summary in one ordered pass. It retains up to 64 roughly equal-depth buckets, each with its first and last keys and up to 16 frequent text values. Each bucket temporarily stores and sorts a reference per text. Partial ranges interpolate interior keys uniformly. Untracked values use the average remaining frequency, or zero if all values were tracked. Counts scale to the current size.

`QueryStats` supplies live cardinality. Implement `Statistics<T>` for other estimators. The planner caps estimated range candidates at the live width bound. Only this count affects seek versus scan cost because the ID index still reads all candidates before filtering text. An empty summary or missing estimate falls back to plain `Auto`. [Stale statistics](verification/lean/Statistics.lean) may increase work or buffering, even when estimating zero. They never change the bounds, predicate or version read.

### Stable sorting

`sort` orders a finite input by ascending key. `sort_by` accepts a consistent comparator defining a total preorder. Both consume the input and return a Vec, preserving duplicates and the input order of ties.

```rust
use persist_collections::{sort, sort_by};

assert_eq!(sort([3, 1, 3, 2]), [1, 2, 3, 3]);
let rows = [("b", 2), ("a", 2), ("c", 3)];
let ranked = sort_by(rows, |a, b| b.1.cmp(&a.1));
assert_eq!(ranked, [("c", 3), ("b", 2), ("a", 2)]);
```

[The Lean proof](verification/lean/Sorting.lean) connects this merge sort to frequency grouping and Top-K. Sorting takes O(n log n) comparisons and O(n) auxiliary space. It moves elements without cloning them and allocates buffers during splitting and merging.

### Grouping by equivalence

`group_by(values, key)` places two elements in the same class exactly when their keys compare equal. Choose a consistent classifier whose keys implement `Ord`. It runs once per element. Classes are in ascending key order, with duplicates and input order preserved inside each class.

```rust
use persist_collections::{frequencies, group_by};

let words = ["tea", "go", "cat", "go"];
let classes = group_by(words, |s| s.len());
assert_eq!(classes.counts(), frequencies(words.map(str::len)));
let mut groups = classes.iter();
assert_eq!(groups.next(), Some((&2, &["go", "go"][..])));
assert_eq!(groups.next(), Some((&3, &["tea", "cat"][..])));
```

`iter()` borrows slices of a single flat buffer. `into_values()` consumes the partition in group order. `frequencies` uses the same operation with identity keys and a zero-sized payload. [Lean proves the partition and multiplicity laws](verification/lean/Grouping.lean).

### Typed relational plans

```rust
use persist_collections::{Auto, logical::typed::{rows, scan}};

let sales = vec![(2_u32, 3_u16), (1, 4), (2, 5), (1, 0)];
let products = [(1_u32, "tea"), (2, "milk")];

let query = scan(&sales)
    .map(|(_, sale)| sale)
    .restrict(|sale| sale.1 > 0)
    .join(rows(&products), |sale| sale.0, |product| product.0)
    .map(|(sale, product)| (product.1, u64::from(sale.1)))
    .group_by(|row| row.0)
    .fold_groups(0_u64, |total, (_, amount)| total + amount);

let (result, report) = Auto.optimize(&query).execute_with_trace();
assert_eq!(result, [("milk", 8), ("tea", 4)]);
assert_eq!(result, query.execute());
assert_eq!(report.joins.len(), 1);
```

The output type of each expression determines the next operator's input. `rows` borrows a slice of arbitrary Rust values. `scan` preserves collection addresses. Neither requires an integer row encoding. Use the same `Auto.optimize` entry point as the checked column frontend below.

| Operation | Required property |
| --- | --- |
| scan / range | Collection / OrderedAddresses |
| restrict / map | Predicate on a borrowed row / function to a new type |
| join_eq | Same Eq key on both sides, nested loops |
| join_ordered | Ord key, also permits merge on sorted projections |
| join | Ord + Hash key, also permits hash lookup |
| group_by | Ord key, ascending classes and stable members |
| fold / fold_groups | Cloneable initial accumulator and ordered step, per-key reduction consumes (key, Vec of members) |

Select the strongest applicable join interface explicitly. The compiler checks the bounds and Auto chooses among eligible physical paths. Joined items must be cloneable because one occurrence can participate in several pairs. Borrowed rows work even for non-Clone records. Use pure, deterministic, total callbacks and consistent key comparisons. The optimizer streams restriction, map and left fold into their consumers, which can interleave callbacks. It buffers joins and groups and preserves the written typed join tree. Opaque closures are not inspected for column pushdown or graph reordering. The [typed Lean proof](verification/lean/TypedPlan.lean) covers ordered fusion and costed binary joins.

#### Function laws and collection properties

```rust
use persist_collections::{Auto, logical::typed::laws::{Checked, Rewrite, domain}};

type Threshold = Checked<u8, bool, false, true, true>;
let threshold = Threshold::verify(|x| x >= 128).unwrap();
let q = domain::<u8>().map_with(threshold).sort().distinct();
let (values, trace) = Auto.optimize(&q).execute_with_trace();
assert_eq!(values, [false, true]);
assert_eq!(values, q.execute());
assert_eq!(trace.rewrites, [Rewrite::SkipSort]);
let coverage = q.covers_domain();
assert_eq!(Auto.optimize(&coverage).execute(), [true]);
```

Use `map_with` for a sealed mapping. `Checked<A, B, I, S, M>` requests injectivity, surjectivity and nondecreasing order, in that order. False leaves a property unknown. For bool and u8 domains and codomains, `verify` freezes one result per input and rejects any failed request. The table is the function used by both interpreters. In the example the threshold is monotone and onto. Sorting can be skipped, while distinct must still remove repeated booleans.

| Evidence | Rewrite |
| --- | --- |
| Unique input and injective map | Skip stable first-occurrence distinct |
| Ascending input and nondecreasing map | Skip stable ascending sort |
| Complete domain and surjective map | Answer covers_domain without enumeration |
| Associativity and two-sided identity | Combine two contiguous blocks in order (Concat) |
| Also commutative | Combine alternating lanes (WrappingSum on u64) |

`addresses` uses OrderedAddresses, `ordered_set` snapshots a BTreeSet, and `domain` enumerates the entire finite type. `Then(f, g)` composes evidence conservatively. Identity preserves all three properties and Widen maps u32 into u64. Restriction drops coverage. An ordinary map forgets all three. Use `reduce_with` for the sealed monoids. Ordinary fold stays left-to-right. These schedules preserve results without guaranteeing faster execution.

#### Homomorphisms and map/fold order

```rust
use persist_collections::{Auto, logical::typed::{rows, laws::{
    Concat, MapFoldOrder, Scale, Utf8Bytes, WrappingSum,
}}};

let q = rows(&[2_u64, 3, 4]).map(|&x| x)
    .map_with(Scale(5)).reduce_with(WrappingSum);
let (result, trace) = Auto.optimize(&q).execute_with_trace();
assert_eq!(result, [45]);
assert_eq!(trace.map_folds[0].chosen, MapFoldOrder::FoldThenMap);
assert_eq!(q.execute(), result);

let text = rows(&["茶", "tea"]).map(|s| s.to_string())
    .reduce_with(Concat).map_with(Utf8Bytes);
let (length, trace) = Auto.optimize(&text).execute_with_trace();
assert_eq!(length, [6]);
assert_eq!(trace.map_folds[0].chosen, MapFoldOrder::MapThenFold);
```

A monoid homomorphism preserves both the operation and its identity. For adjacent `map_with` and `reduce_with` stages, Auto compares the two orders when the sealed witness matches the exact monoids. The first example scales the final wrapping sum once. The second sums UTF-8 byte counts without concatenating the strings.

`Scale(k)` multiplies modulo 2⁶⁴ and preserves WrappingSum. It does not provide a law for WrappingProduct. `Utf8Bytes` maps Concat to WrappingSum. `Then(Utf8Bytes, Scale(3))` composes the witnesses through their common operation. Plain closures and arbitrary `fold` seeds keep their declared order.

The optimizer buffers the input to measure its length n. With map work m, source combine work s and target combine work t, it compares n×(m+t) with n×s+m. Each primitive map and numeric combine costs one unit, concatenation costs four. Composition adds map costs. Estimates saturate at u64::MAX. Ties retain the written order. The trace reports both estimates. These weights omit allocation and byte lengths, so the cheaper estimate need not be faster. See the [Lean proof](verification/lean/Homomorphism.lean).

#### Incremental homomorphic aggregates

```rust
use persist_collections::{Incremental, IdRecords, logical::typed::laws::Utf8Bytes};

let mut bytes = Incremental::new(IdRecords::empty(), Utf8Bytes)?;
let first = bytes.insert("茶".into())?;
let change = bytes.source().prepare_insert("tea".into())?;
bytes.apply(change)?;
assert_eq!(bytes.total(), 6);
bytes.delete(first)?;
assert_eq!(bytes.total(), 3);
# Ok::<(), std::io::Error>(())
```

Wrap an owned collection in `Incremental::new` to build one in-memory total. Use `Scale(1)` for a u64 sum, `Scale(k)` for a scaled sum, or `Utf8Bytes` for byte lengths. Compatible compositions such as `Then(Utf8Bytes, Scale(2))` work too. A certified homomorphism into WrappingSum is required. The additive inverse permits deletion even when the source operation has no inverse.

The wrapper reads the old value directly from its source, computes total − old contribution + new contribution modulo 2⁶⁴, and publishes the candidate only after success. Absent contributions are zero. `total()` is constant time. Updating the aggregate touches at most two values. Lookup, shifting positions and cloning a batch candidate still have their normal costs. Only values contribute, so shifting addresses does not invalidate the sum.

| Source | Change semantics |
| --- | --- |
| IdRecords | Allocated insert, ID delete, IdChange. A missing delete is an error. |
| PersistentBPlusTree | Insert associates or replaces a key. Removing a missing key is a no-op. |
| Vec | Push, insert, remove and replace by position |
| Fixed array | Replace only |

The existing `apply` function and read-only collection operations also work on the wrapper. Use `source()` for inspection or `into_inner()` to recover ownership. Rebuild the aggregate once on reopening a saved source. The aggregate has no separate persistence or crash protocol. See the [Lean proof for arbitrary histories](verification/lean/Incremental.lean).

#### Aggregation trees for operations without inverses

```rust
use persist_collections::{AggregationTree, Minimum, VecChange, logical::typed::laws::Concat};

let mut low = AggregationTree::new([7, 2, 5], Minimum);
low.delete(1)?;
assert_eq!(low.total(), Some(5));
low.apply(VecChange::Replace { at: 0, value: 3 })?;
assert_eq!(low.total(), Some(3));

let mut text = AggregationTree::new(["a", "c"].map(String::from), Concat);
let old = text.total();
text.insert(1, "茶".to_owned())?;
assert_eq!(old.to_string(), "ac");
assert_eq!(text.total().to_string(), "a茶c");
assert_eq!(text.total().len(), 5);
# Ok::<(), std::io::Error>(())
```

Use `AggregationTree` as an in-memory sequence with zero-based positions. Leaves contain occurrences and each branch caches the ordered combination of its two children. The same `insert`, `delete`, `replace` and `apply(VecChange)` operations update the sequence and the cached result together. Existing `apply`, `restrict` and typed scans work on the tree. Invalid positions return an error without changing the root.

`Minimum` and `Maximum` return None for empty inputs and prefer the first equal occurrence. `Concat` returns a shared Rope with constant-time byte length. Rendering the whole string visits the fragments and copies their bytes. `ViaMonoid(WrappingProduct)` supports products even with zeros. Custom Aggregation implementations must supply pure associative combination and a two-sided identity.

Construction takes O(n) nodes. AVL updates rebuild O(log n) nodes, sharing unaffected subtrees with older snapshots. Actual work depends on the cost of cloning and combining summaries. Reading the total clones one summary. Snapshots are in memory. The [Lean proof](verification/lean/AggregationTree.lean) covers ordered results after arbitrary edit histories.

#### Choosing an aggregate strategy

`Auto.aggregate` owns a Vec or fixed array in memory. Forecast reads, updates and
the subset of updates shifting elements over one common interval. Arrays only
allow replacement. `Auto.explain_aggregate` returns estimated work before construction.
Ties favor recomputing on read (Full), then Delta, then the ordered Tree.
Delta requires a certified mapping into wrapping sum or `ViaMonoid(WrappingSum)`.
Min, max and concatenation use Full or Tree. `Auto.aggregate_with` rejects
incompatible requests. Call `replan` explicitly to refresh the estimate with the
current size. Switching strategies rebuilds from the current rows.

```rust
use persist_collections::{Auto, AggregateStrategy, AggregateWorkload, MappedSum,
    logical::typed::laws::Scale};

let mut v = Auto.aggregate(vec![1_u64; 128], MappedSum(Scale(2)),
    AggregateWorkload { reads: 500, updates: 10, shifts: 0 });
assert_eq!(v.plan().strategy, AggregateStrategy::Delta);
v.replace(0, 4)?;
assert_eq!(v.total(), 262);
v.replan(AggregateWorkload { reads: 10, updates: 200, shifts: 200 });
assert_eq!(v.plan().strategy, AggregateStrategy::Tree);
assert_eq!(v.total(), 262);
# Ok::<(), std::io::Error>(())
```

#### Runtime adaptation

Start in Full with a nonzero window of N operations. Each total read and
successful edit counts once. Only interior inserts and non-tail removals
count as shifts. The last window predicts the next. Staying pays no setup,
while switching pays for copying n rows plus building the target. Only two
consecutive strict wins by the same challenger trigger synchronous migration.
A read may migrate and therefore takes mutable access. Check `observed()`
for the partial window, `pending()` for the challenger and `plan()` for
the previous scores and active strategy. Short windows can miss long-term gains.

```rust
use persist_collections::{Auto, AggregateStrategy, MappedSum, logical::typed::laws::Scale};
let mut v = Auto.adaptive_aggregate(vec![1_u64; 128], MappedSum(Scale(2)),
    std::num::NonZeroU64::new(32).unwrap());
for _ in 0..64 { assert_eq!(v.total(), 256); }
assert_eq!(v.plan().strategy, AggregateStrategy::Delta);
assert_eq!(v.switches(), 1);
```

#### Shared adaptive controller

`adaptive::Controller::step` composes four typed functions. Observe a sample,
predict work, select an eligible path, then install it before publishing.
A valid current path stays until the same challenger wins twice. Losing
eligibility forces immediate replacement. A failed installer must preserve
its target. The controller leaves its active path and pending vote unchanged.

Aggregates and the in-memory IdRecords index use the last operation window.
Index costs include flushing pending IDs before a policy change. Use
`db.restrict` to count reads for maintenance. Direct reads through `data()`
bypass that counter. Search and equality joins average the last two optimizer
scores per available path, using current predicates, cardinalities and projected
key order. Keep one stream per recurring query. Each call builds fresh access
paths. Join index creation remains explicit with `with_index()`. No timing
instrumentation or background worker is required.

```rust
use persist_collections::{Auto, IdRecords, JoinTable, RecordPredicate, restrict};
let mut db = Auto.adaptive_index(IdRecords::empty(), 8.try_into().unwrap());
db.insert("blue".into())?;
assert_eq!(db.restrict(RecordPredicate::TextEq("blue")).len(), 1);

let mut search = Auto.adaptive_search();
let mut joins = Auto.adaptive_join();
let right = JoinTable::new([1, 1, 2], |x| *x).with_index();
for _ in 0..4 {
    let p = RecordPredicate::TextEq("blue").using(&mut search);
    assert_eq!(restrict(db.data(), p).count(), 1);
    let plan = right.plan_adaptive([1, 2], |x| *x, &mut joins);
    assert_eq!(plan.iter().count(), 3);
}
# Ok::<(), std::io::Error>(())
```

#### Choosing the optimization objective

Call `set_objective` on adaptive aggregate, search, index or join streams.
Changing the objective clears the pending vote and smoothed scores, keeping
the active strategy and raw observations. The index also updates its search stream.
CPU work is the default. Memory estimates extra working storage in bytes using
eight-byte slots, excluding shared inputs, output and transient migration copies.
Latency estimates the slowest observed operation type plus amortized setup
for aggregates, maintenance delay plus flush for indexes, query work plus
access penalties for search, and startup through the first probe for joins.
These are planning units, not measured times.

`DiskIo` adds bytes read and written. All built-in streams are in memory,
so they tie at zero and retain an eligible incumbent. For storage-backed
decisions, use `Controller::step_costs` with eligible `CostEstimate` values
from your storage model, e.g. `StrategyCostModel::evaluate` plus a latency
estimate. `Weighted` uses saturating integer weights, including a separate
sync penalty. Choose weights to convert units to a common scale.

```rust
use persist_collections::{Auto, Objective, Weights, MappedSum, logical::typed::laws::Scale};
let mut v = Auto.adaptive_aggregate(vec![1_u64; 128], MappedSum(Scale(2)),
    8.try_into().unwrap());
v.set_objective(Objective::Memory);
for _ in 0..16 { assert_eq!(v.total(), 256); }
v.set_objective(Objective::Weighted(Weights {
    cpu: 1, latency: 8, memory: 2, ..Default::default()
}));
for _ in 0..16 { assert_eq!(v.total(), 256); }
```

#### Pareto and constrained selection

At each review, filter physically eligible estimates by inclusive limits.
Remove paths for which another feasible path is no worse on every axis
and better on at least one. The axes are CPU work, extra memory, combined
disk bytes, latency and sync count. Equal estimates survive together.
Rank this frontier by the selected objective. A path outside the frontier
is replaced immediately. Otherwise the normal two-vote rule applies.
Search and join smooth scores only after filtering current estimates.

All four adaptive streams accept `PlanningMode::Pareto`. Set memory to
`None` for an unbounded frontier or return to `PlanningMode::Scalar`
for the default behavior. The 100 MiB budget below applies to estimated
auxiliary storage at review time. It does not cap process memory or migration peaks.
For simultaneous bounds use `Constraints::frontier` and
`Controller::step_constrained` with one estimate per eligible strategy.
Empty frontiers return `SelectionError::Infeasible` without running the
installer. Duplicate identifiers are rejected. The caller must preserve
the old representation if installation fails.

```rust
use persist_collections::{Auto, Objective, PlanningMode, MappedSum, logical::typed::laws::Scale};
let mut v = Auto.adaptive_aggregate(vec![1_u64; 128], MappedSum(Scale(2)),
    8.try_into().unwrap());
v.set_mode(PlanningMode::Pareto { memory_bytes: Some(100 * 1024 * 1024) });
v.set_objective(Objective::Latency);
for _ in 0..16 { assert_eq!(v.total(), 256); }
```

#### Optimization as collection operations

`pareto` uses nested `restrict` calls on a repeatable collection, including
arrays, vectors and borrowed slices. Supply pure feasibility and strict
dominance predicates. It preserves addresses, order and repeated occurrences.
`argmin_by_key` uses `map` to score each survivor once and a left `fold`
to keep the first minimum, returning `None` on empty input. The adaptive
controller ranks by (score, differs from incumbent) and checks incumbent
membership during the same fold. The scan takes quadratic time in the worst
case. The composed iterator requires no intermediate frontier vector.

```rust
use persist_collections::{argmin_by_key, pareto};

// (memory, latency)
let plans = [(20, 100), (80, 20), (150, 5), (90, 50)];
let frontier = pareto(&plans, |x| x.0 <= 100,
    |a, b| a.0 <= b.0 && a.1 <= b.1 && a != b);
let best = argmin_by_key(frontier, |(_, x)| x.1);
assert_eq!(best, Some((1, &plans[1])));
```

#### Local rewrite rules

On a typed plan, `Auto.optimize` combines adjacent restrictions with
short-circuit AND and pushes projections directly into a following left fold.
The trace records `FuseRestrict`, `ReorderRestrict` and `FuseMapFold`.
Ordinary restrictions keep their order. Only mark predicates independent
when they are pure and safe on every input, even if the other predicate fails.
Give rejection estimates for the same sample size. The local rule swaps
a pair when the second test rejects more rows per unit of work. Ties stay
in order. A fused group may merge again but cannot move across another test.
Rows and accumulator updates never change order.

The optimizer uses the same `rewrite::conjunction` and `rewrite::mapped_step`
for Pareto eligibility and ranking. Budget checks give a scalar latency test
priority over adding disk byte counts when both bounds are enabled.

```rust
use persist_collections::{Auto, logical::typed::{rows, laws::Rewrite}, rewrite::PredicateCost};
let input = [3, 2, 3, 9];
let query = rows(&input)
    .restrict_independent(PredicateCost { work: 5, rejects: 1 }, |&&x| x % 2 == 1)
    .restrict_independent(PredicateCost { work: 1, rejects: 1 }, |&&x| x < 8)
    .map(|&x| x * 2)
    .fold(0, |sum, x| sum + x);
let (result, trace) = Auto.optimize(&query).execute_with_trace();
assert_eq!(result, [12]);
assert_eq!(result, query.execute());
assert!(trace.rewrites.contains(&Rewrite::ReorderRestrict));
```

#### Equality saturation for ordered unary pipelines

Use `Auto.saturate` explicitly for zero or more restrictions followed by
one map and a left fold. The usual typed planner keeps its local rewrites.
`RuleSet` is a set of `Exchange`, `FuseRestrict` and `FuseMapFold`.
Start with `all_rules()` and remove any unwanted rules. Predicate IDs are
positions in written order. Only independent neighbors can exchange.
Use pure total functions and the same predicate definitions throughout.
An ordered test acts as a barrier. The reducer never changes row order.

The e-graph shares intermediate classes by the subset of applied tests.
It stops when no new nodes appear. `extract` scores every complete expression
against the supplied objective and inclusive constraints, retaining the
first minimum. The default estimate uses rejects per 1000 rows, eight-byte
slots for row references and projected values, and zero disk traffic.
Use `extract_with` for a custom whole-expression estimate.
The search can grow factorially. Limits default to 8192 nodes, 64 rounds
and 100000 complete expressions, with at most 64 predicates. Exceeding a
limit returns an error instead of certifying a partial result. `visit`
may already have emitted a prefix when it reports an expression limit.

```rust
use persist_collections::{Auto, Constraints, Objective, rewrite::PredicateCost,
    egraph::{all_rules, Limits, Test}};
let tests = [
    Test::Independent(PredicateCost { work: 10, rejects: 50 }),
    Test::Independent(PredicateCost { work: 1, rejects: 500 }),
];
let graph = Auto.saturate(&tests, &all_rules(), Limits::default()).unwrap();
let plan = graph.extract(1_000, Objective::Cpu, Constraints::default()).unwrap();
assert_eq!(plan.evaluated, 8);
assert_eq!(plan.expression.groups(), [vec![1, 0]]);
let answer = plan.expression.execute(&[1, 2, 2, 3, 4],
    |id, &x| if id == 0 { x > 1 } else { x % 2 == 0 },
    |&x| x * 2, 0, |sum, x| sum + x);
assert_eq!(answer, 16);
```

#### Relational equality saturation

`Auto.saturate_relational` accepts the validated integer `LogicalPlan` API.
`JoinCommute` and `JoinAssociate` close each contiguous inner equijoin region
under child swaps and rotations. Each subset class is scoped to one region.
The executor restores column order and sorts original position tuples before
returning rows, preserving duplicate occurrences. `PushDown` moves single-column
tests through projections and joins. Only group key tests can cross grouping.
`FuseProject` composes wrapping affine projections. `GroupFold` adds ordered
keyed accumulation as an alternative to materializing groups. `FuseMapFold`
can evaluate projected keys and values directly for count and wrapping sum.

Use `expression.joins()` and `expression.operators()` to inspect plans.
The shared extractor scores complete candidates, using heuristic cardinalities
and join costs by default. Provide custom estimates with `extract_with`.
Each join region is limited to 10 inputs and the expression budget is checked
before enumeration. The API is explicit and separate from generic typed plans.

```rust
use persist_collections::{Auto, Constraints, Objective, egraph::{all_rules, Limits},
    logical::{Aggregate, Compare, LogicalPlan}};

let sales = LogicalPlan::source(2, [vec![1, 4], vec![2, 8], vec![1, 5]]).unwrap();
let tags = LogicalPlan::source(1, [vec![1], vec![1], vec![2]]).unwrap();
let q = sales.join(tags, 0, 0).unwrap()
    .restrict(1, Compare::Gt, 4).unwrap()
    .group_by(0).unwrap().fold(Aggregate::Sum(1)).unwrap();
let graph = Auto.saturate_relational(&q, &all_rules(), Limits::default()).unwrap();
let plan = graph.extract(Objective::Cpu, Constraints::default()).unwrap();
assert_eq!(plan.expression.execute(), [vec![1, 10], vec![2, 8]]);
assert_eq!(plan.expression.execute(), q.execute());
```

#### Property-driven typed e-graphs

`Auto.saturate_typed` builds an acyclic graph over a borrowed typed plan
without executing the query. Each operator occurrence owns a class with
the original Rust output type. Children are closed before parents in one
pass. `rules()` lists available alternatives per occurrence. `visit` enumerates
complete candidates, and the shared `extract` or `extract_with` selects a
feasible plan. `actions()` gives its execution choices in preorder.

Monotone, injective and surjective mappings propagate order, uniqueness
and coverage respectively when the input already has those properties.
An opaque map drops these facts. A filter drops coverage. Grouped keys and
singletons prove order and uniqueness. Homomorphisms must match the exact
monoids. Only commutative reductions can interleave. Independent predicates
may exchange. Joins can reverse probing while restoring occurrence order,
and ordered keys permit the existing physical planner. Grouping can use
ordered buckets.

A function depends on a projection π if π(x) = π(y) implies f(x) = f(y).
On a direct inner join, `laws::left` and `right` restrict a callback's argument
to one input. The graph derives predicate pushdown for `restrict_on` and
A ⋈ (B ⋈ C) for `join_on` keyed on B. It restores ((A,B),C), including
occurrence order. Use pure, total callbacks even on unmatched rows.
Opaque pair closures remain in place. Pushdown assumes half the rows
survive. Both nested-loop orders have the same default work estimate.

```rust
use persist_collections::{Auto, egraph::Limits, logical::typed::{
    rows, laws::{left, right}, graph::Action,
}};
let a = [1u8, 2];
let b = [(1u8, 8u16), (2, 9)];
let c = [9u16];
let ab = || rows(&a).join_eq(rows(&b), |x| **x, |y| y.0);
let filtered = ab().restrict_on(left(|x: &&u8| **x > 1));
let chain = ab().join_on(rows(&c), right(|b: &&(u8, u16)| b.1), |c| **c);
let g = Auto.saturate_typed(&chain, 2, Limits::default()).unwrap();
assert!(g.rules().any(|a| a == Action::Reassociate));
g.visit(|e| assert_eq!(e.execute(), chain.execute()));
assert_eq!(filtered.execute().len(), 1);
```

#### Switching persistence strategies at runtime

Use an existing empty directory on a local Unix filesystem with reliable
locking, atomic rename and directory sync. Enable `json` and `checksum`.
Use a permanent path in production. The example uses a temporary directory.

```rust
# #[cfg(all(unix, feature = "json", feature = "checksum"))]
# {
use persist_collections::{Json, Persistence::*, RecordStore, StoreOptions};
let root = tempfile::tempdir()?;
let mut db = RecordStore::<Json>::create_managed(root.path(), StoreOptions::new(Snapshot))?;
let id = db.insert("first".into())?;
db.migrate(Wal)?;
db.delete(id)?;
db.migrate(CowBTree)?;
assert_eq!(db.insert("second".into())?, 2);
db.migrate(Snapshot)?;
drop(db);
let db = RecordStore::<Json>::open_managed(root.path())?;
assert_eq!(db.options().persistence, Snapshot);
# }
# Ok::<(), std::io::Error>(())
```

For an existing standalone store, call `db.into_managed(empty_directory)?`
once. The original stays independent. Only use the managed root afterwards,
and do not access its private images directly. Reopen with the same codec.
The selector chooses the backend. Query options reset to defaults on reopen.

`migrate` pauses writes under the session lock and needs space for both
images. It copies rows and the next ID, reopens the new backend, checks
equality and syncs the image before replacing the checked selector. A new
WAL starts at a private checkpoint. Leaving WAL changes WalDelta to Rebuild.
On `SaveOutcomeUnknown`, drop the session and reopen before retrying.
Recovery syncs the selector directory before removing inactive images.
[Protocol proof](verification/lean/MigrationCTL.lean)

[The Rust-to-Lean proof](verification/lean/MigrationBridge.lean) covers the
production migration driver and the comparison of ordered rows and next ID.
It relates each completed command prefix to the CTL disk model under the
documented I/O contracts. [The filesystem proof](verification/lean/FileSystem.lean) also checks the
extracted adapter's ordering. At every cut before rename the old installation
is selected. Either can survive until the root directory sync succeeds.
After that, even interrupted cleanup selects the new installation. Atomic
rename and successful file and directory barriers are platform assumptions.

[The byte-write proof](verification/lean/ByteWrite.lean) follows the extracted
Rust loop through short writes and interruptions. A zero write or I/O error
stops publication. The temporary selector may contain arbitrary torn bytes
before sync. Recovery still reads the old installation until rename.
The proof covers finite event streams and assumes correct selector encoding.

[StrategyWrites.lean](verification/lean/StrategyWrites.lean) connects the
same extracted write loop to ordinary snapshots, WAL appends and COW pages.
A failed snapshot leaves the live name unchanged. WAL replay ignores an
incomplete final frame. A partially written COW page cannot affect a
protected root when its allocation is disjoint from live pages. These
results assume a valid prior store and the documented storage contracts.
The earlier prefix result still applies to legacy WAL files.

#### Sector faults on Unix

[SectorRecovery.lean](verification/lean/SectorRecovery.lean) allows dirty
4 KiB sectors to reach storage independently, be zero-filled or contain
arbitrary bytes. Snapshot writes stay private until sync and atomic rename.
Before a WAL append or ordinary COW update, the writer saves the old length
and sectors shared with existing data in a replicated `*.sector-undo` directory.
Open repairs an interrupted update under the store lock before replay or
page reads. Keep the journal with its original data file and use the current
library to reopen the store before backup, relocation or downgrade.
Recovery can require write access. Do not delete the journal by hand.

This adds file and directory barriers per update. COW can save two sectors
per free extent plus the tail, deduplicated. The guarantee assumes successful
barriers, atomic namespace changes, a correct journal majority and damage confined
to aligned 4096-byte file sectors affected by pending writes. It excludes
later corruption of unrelated durable sectors. Other platforms keep the
previous write path. A damaged complete WAL frame without a journal still
causes an error.

#### Replicating a complete store or separate metadata

On Unix with `json` and `checksum`, use an existing, dedicated empty directory
for each replica set. This is opt-in. Plain `RecordStore` retains its usual
write path.

```rust
# #[cfg(all(unix, feature = "json", feature = "checksum"))]
# fn demo() -> std::io::Result<()> {
use persist_collections::{Json, Persistence, ReplicatedBytes, ReplicatedStore,
    Replication, ReplicationUnit, StoreOptions};
let dir = tempfile::tempdir()?;
let mut db = ReplicatedStore::<Json>::create_with_unit(
    dir.path(), StoreOptions::new(Persistence::Wal), Replication::Majority3,
    ReplicationUnit::Page)?;
db.insert("first".into())?;
db.set_unit(ReplicationUnit::Log)?;
db.migrate(Persistence::CowBTree)?;
drop(db);
let mut db = ReplicatedStore::<Json>::open(dir.path())?;
assert_eq!(db.view()?.options().persistence, Persistence::CowBTree);
db.repair()?; // Re-publish the winning bytes as a new generation.

let meta = tempfile::tempdir()?;
let names = ReplicatedBytes::create(meta.path(), Replication::Majority5, b"schema-v1")?;
assert_eq!(names.read()?, b"schema-v1");
# Ok(())
# }
# #[cfg(all(unix, feature = "json", feature = "checksum"))]
# demo().unwrap();
```

`view()` exposes read-only access to the existing query API. Each mutation,
checkpoint or migration publishes a complete managed image, including the
selector and the backend's physical files. Standalone metadata has its own
commit boundary. The two directories do not provide a joint transaction.
As with managed stores, reopen uses default query settings.

[Replication](verification/lean/Replication.lean) requires identical bytes
in 2 of 3 or 3 of 5 slots in the highest published generation. Missing
slots still count. Without a majority, open fails even if an older generation
is readable. After an update error, drop the session and reopen. Repair
needs a surviving majority. The generation names and parent directory must
survive. All slots share a filesystem and cannot tolerate loss of that
device. The default whole layout rewrites all copies. Reads and
repairs can hold several full images in memory. Process crashes may leave
private work directories, staging directories or old generations.

#### Choosing the replication unit

Both `ReplicatedStore` and `ReplicatedBytes` accept a `ReplicationUnit`
independently of the copy count. Existing `create` calls keep the original
`Whole` format. `set_unit` publishes a new generation with the same contents.
Reopen discovers its layout.

| Unit | Reconstruction |
| --- | --- |
| `Whole` | Read a complete copy. |
| `Page` | Join ordered 4096-byte chunks of the serialized image. |
| `Log` | Replay ordered byte edits from a base. Rebase on the update after 32 edits. |
| `Differential` | Apply one replacement relative to a fixed base. |

Pages address the encoded image. The replication log is independent of
backend WAL records. Each edit preserves a common prefix and suffix and
replaces the middle. Distant edits can span most of the image. `repair()`
writes fresh independent copies and resets the base.

[Reconstruction](verification/lean/ReplicationUnits.lean) requires a majority
for the manifest and for each part separately. Unchanged parts can reuse
verified same-slot hard links. No prior directory is needed on restart.
This can reduce bytes written but still reads and compares complete images.

#### Adaptive replication

Enable this per session on either replicated type. The last published
layout survives reopen. Re-enable adaptation to start a fresh observation
window. A successful manual `set_unit` disables automatic selection.

```rust
# #[cfg(all(unix, feature = "json", feature = "checksum"))]
# fn demo() -> std::io::Result<()> {
use persist_collections::{ReplicatedBytes, Replication, ReplicationTuning};
use std::time::Duration;
let dir = tempfile::tempdir()?;
let mut bytes = vec![0; 256 * 1024];
let mut db = ReplicatedBytes::create(dir.path(), Replication::Majority3, &bytes)?;
db.enable_adaptive(ReplicationTuning {
    horizon: Duration::from_secs(2),
    recovery_weight: 2,
    reserve_bytes: 1024 * 1024,
    staging_limit: None,
});
bytes[20] = 1;
db.write(&bytes)?;
let plan = db.replication_plan().unwrap();
assert_eq!(plan.changed_pages, 1);
println!("{:?} {:?}", plan.selected, plan.candidates);
# Ok(())
# }
# #[cfg(all(unix, feature = "json", feature = "checksum"))]
# demo().unwrap();
```

The shared optimizer estimates 1–32 writes over the horizon using a
smoothed interval. It measures the contiguous edit, changed pages, current
log depth and base-relative patch. Scores include the initial layout change,
future writes, sync overhead and weighted recovery work. Scores are relative
estimates, not elapsed time. The controller waits for two successive wins
before switching unless the current layout is infeasible.

The planner minimizes `traffic + 4096 × syncs + recovery_weight × recovery`
with saturating `u64` arithmetic among layouts that fit. Ties favor the
incumbent, then Whole, Page, Log and Differential in that order. A first
win may stay pending, so the published layout can temporarily cost more.
See the [Lean proof](verification/lean/ReplicaCost.lean).

The [pipeline proof](verification/lean/ReplicaPipeline.lean) connects change
counts, update prediction, capacity, selection and publication to CTL recovery.
A failed publication keeps the controller state unchanged. Reopen to resolve
which generation reached disk.

[Slice verification](verification/lean/ReplicaSlices.lean) covers forward and reverse byte comparisons and independently aligned 4096-byte pages. Only pages in the new image count toward the estimate.

The [adapter proof](verification/lean/ReplicaIO.lean) connects byte
comparisons and checked edit spans to the publication sequence for three
or five copies. After rename, a parent-directory sync error leaves the
outcome uncertain. A later cleanup error cannot roll back the new version.

Missing slots still count toward the configured width. Recovery requires
two identical copies out of three or three out of five for each voted object.
The [majority proof](verification/lean/ReplicaVote.lean) covers the actual
byte comparison and both Rust loops. Recovery refuses a split vote.

The [restart proof](verification/lean/ReplicaNamespace.lean) derives the newest generation from publication history even when older directories remain and the filesystem returns them out of order.

Restart rejects duplicate generation numbers even among older directories,
regardless of enumeration order. The [storage proof](verification/lean/ReplicaStorage.lean)
covers accepted log edits, partial private writes and selection of the newest
generation. Keep the replica directory exclusive to the store.

The space filter uses filesystem availability minus the reserve, capped
by the optional staging limit. This is an estimate, not a reservation.
If no candidate fits, publication stops with `StorageFull`. After an update
error reopen a managed store. The previous plan advances only on successful
publication. The planner reads the full prior image in addition to normal
publication work. Explicit repair and manual switches bypass the planner.

#### Choosing undo redundancy

With Unix, `json` and `checksum`, close the store and select a policy on
the physical WAL or COW directory. The setting persists for future writes
in that directory. A newly migrated image defaults to `Majority3`.

```rust,no_run
# #[cfg(all(unix, feature = "json", feature = "checksum"))]
# fn choose() -> std::io::Result<()> {
use persist_collections::UndoStrategy;
UndoStrategy::Majority5.configure("my-wal-store")?;
# Ok(())
# }
```

`Majority3` requires two identical copies out of three. `Majority5` requires
three out of five. The writer syncs all copies before publishing the set.
Recovery votes on complete bytes using the original width, then checks the
checksum and target identity. No majority means an error before repair.
Legacy single files still open without redundancy. Snapshots stay private
until publication and use no undo copies.

[The proof](verification/lean/UndoReplicas.lean) assumes the active directory
and its width remain intact. Files share one filesystem. Losing the whole
directory, losing a device or corrupting a majority identically is outside
the guarantee. Extra copies increase storage and sync cost.

#### Repeated updates and recovery

[RepeatedRecoveryCTL.lean](verification/lean/RepeatedRecoveryCTL.lean) proves
the shared recovery property after arbitrarily many updates, confirmations,
crashes and restarts within each backend. The proof tracks the last confirmed
version separately from the visible version. Recovery alone never confirms
a pending write. Equal version numbers require equal contents.

Each crash has a recovery edge. Every permitted result is a complete version
at least as recent as the last confirmation. This holds at every position of
an infinite legal run, even though endless re-crashes can prevent progress.

#### Shared CTL recovery contract

`RecoveryGraph` builds running, crashed and recovered states for each publication
cut. Each cut lists every possible restart outcome. The inclusive bounds are
the last confirmed and latest publishable indices in the reference history.
Compare the entire version, including the allocation cursor. Use `from_cuts`
for custom checks and include failed reads as unsafe outcomes.
An empty outcome list fails availability. A single bad result fails safety.

The example models private writes, uncertain rename and directory sync.
WAL uses incomplete or complete final frames and replay across checkpoint
publication. COW can retain several pending roots. Run `cargo test --test recovery_ctl`
and `cargo test --lib restart_at_each_barrier` for file-backed checks.
[Lean proof](verification/lean/RecoveryCTL.lean)

```rust
use persist_collections::logical::typed::modal::recovery::RecoveryGraph;
let versions = [(2, "a"), (3, "ab")];
let cuts = [vec![versions[0]], versions.to_vec(), vec![versions[1]]];
let graph = RecoveryGraph::from_versions(&cuts, &versions, &[(0,0), (0,1), (1,1)]).unwrap();
assert!(graph.verified());
```

#### Checking COW B+ tree recovery with CTL

Run `cargo run --example cow_recovery_ctl` to check one publication window.
The model starts with a confirmed root and zero or more pending roots.
Allocation, partial writes, completed writes and page sync leave those roots
unchanged. Rename adds the new root. Directory sync confirms it and drops
the earlier candidates. Every phase can crash, including recovery itself.

`AG((crashed → EX recovered) ∧ (recovered → complete ∧ recent))`

A restart is one edge. Recovery is possible at each crash and every result
must be one complete version at or above the last confirmation. Repeated
crashes can postpone recovery indefinitely. The example rejects premature
publication, rollback and missing recovery. Run
`cargo test --lib restart_at_each_barrier` for CTL checks over actual
subprocess restart observations. See [the proof](verification/lean/CowCTL.lean).

#### Computation tree logic (CTL)

`Model::ctl` evaluates nested state formulas inside out and returns a set.
Use `Atom`, `And`, `Or` and `Not` for state predicates. E means some path,
A every path. Until requires Q eventually and P strictly before the first Q.
Paths are maximal, including finite paths ending at a sink (dead).
Next quantifies over actual edges, so at a sink EX is false and AX true.
EG permits a finite maximal path. In the example the branch to 2 defeats AU
but witnesses EG. On total graphs every state is enabled.
For individual optimizer plans use `eu`, `au`, `eg`, `reachable`, `live`, or `safe`.

| CTL | μ-calculus |
| --- | --- |
| EX P / AX P | ◇P / □P |
| EF P / AF P | μX. P ∪ ◇X / μX. P ∪ (enabled ∩ □X) |
| EG P / AG P | νX. P ∩ (dead ∪ ◇X) / νX. P ∩ □X |
| E[P U Q] | μX. Q ∪ (P ∩ ◇X) |
| A[P U Q] | μX. Q ∪ (P ∩ enabled ∩ □X) |

```rust
use persist_collections::logical::typed::modal::{Model, ctl::Formula::*};
let m = Model::new([0u8,1,2].into(), [(0,1),(0,2),(1,1)]).unwrap();
let p = || Box::new(Atom([1].into()));
let guard = || Box::new(Atom([0].into()));
assert_eq!(m.ctl(&AG(Box::new(EF(p())))).unwrap(), [1].into());
assert_eq!(m.ctl(&EU(guard(),p())).unwrap(), [0,1].into());
assert_eq!(m.ctl(&AU(guard(),p())).unwrap(), [1].into());
assert_eq!(m.ctl(&EG(Box::new(Atom([0,2].into())))).unwrap(), [0,2].into());
```

#### Modal μ-calculus

A finite model rejects edges and proposition sets outside its universe.
Each query returns satisfying starting states. Compose `diamond()` (◇, some successor)
and `box_all()` (□, every successor) with Rule operations and μ or ν.
At a sink □ is true and ◇ is false.

| Query | Formula | Meaning |
| --- | --- | --- |
| reachable | μX. P ∪ ◇X | Some finite path reaches P, possibly now |
| safe | νX. P ∩ □X | P holds at every reachable state |
| live | μX. P ∪ (◇true ∩ □X) | Every maximal path eventually visits P |
| fair | νZ. μY. (P ∩ ◇Z) ∪ ◇Y | Some infinite path visits P infinitely often (Büchi) |

From 0 the loop at 1 permits a fair run, but the branch ending at 3 defeats
liveness. Only reachability enables delta iteration here. The two ν plans
also admit dual evaluation. Fairness may run an entire inner μ per outer step.

```rust
use persist_collections::logical::typed::{modal::Model, nu};
let m = Model::new((0u8..4).collect(), [(0,1), (1,1), (0,2), (2,3)]).unwrap();
assert_eq!(m.diamond().apply(&[1].into()), [0,1].into());
assert_eq!(m.box_all().apply(&[1].into()), [1,3].into());
assert_eq!(m.reachable([1].into()).unwrap().execute(), vec![0,1]);
assert_eq!(m.safe([0,1,2].into()).unwrap().execute(), vec![1]);
assert_eq!(m.live([1].into()).unwrap().execute(), vec![1]);
let body = m.diamond().restrict(|&x| x == 1).least(m.states().clone(), m.diamond());
let q = nu(m.states().clone(), body);
assert_eq!(q.execute(), vec![0,1]);
assert_eq!(q.execute(), m.fair([1].into()).unwrap().execute());
```

#### Greatest fixed point ν

`nu(U, F)` starts with the entire finite universe and removes rows until
`X = U ∩ F(X)`. At most |U| rounds can remove elements. The E-Graph also
offers `DualNu`, evaluating the complement of μ with empty seed and
`F*(X) = U ∖ F(U ∖ X)`. The default estimate favors direct descent.
Both return the same ascending, duplicate-free list.

Inside a Rule, `.least(U, body)` uses the preceding result intersected
with U as a seed. `.greatest(U, body)` uses that intersection as a cap.
Neither nested form nor `.dual(U)` enables delta evaluation.
Keep callbacks pure, total and equality-respecting.

The first query finds vertices that can reach a cycle. The second uses
positive-length paths to find exactly the vertices on cycles. Its pair
universe uses quadratic space. The last query excludes 2 and retains
the largest set closed under every successor in U. Include every edge
endpoint in U. A safe sink satisfies the universal condition vacuously.

```rust
use std::collections::BTreeSet;
use persist_collections::logical::typed::{nu, recursion::variable};
let u: BTreeSet<u8> = (0..4).collect();
let edges = [(0, 1), (1, 2), (2, 1)]; // 0 → 1 ⇄ 2, isolated 3
let pred = || variable::<u8>().expand(|v| {
    edges.iter().filter(|&&(_, y)| y == v).map(|&(x, _)| x).collect()
});
assert_eq!(nu(u.clone(), pred()).execute(), vec![0, 1, 2]);

let pairs = u.iter().flat_map(|&x| u.iter().map(move |&y| (x,y))).collect();
let step = |(start, v)| edges.iter()
    .filter(|&&(x, _)| x == v).map(|&(_, y)| (start, y)).collect();
let paths = variable::<u8>().expand(|x| step((x,x)))
    .least(pairs, variable::<(u8,u8)>().expand(step));
let cyclic = nu(u.clone(), paths.restrict(|(x,y)| x == y).map(|(x,_)| x));
assert_eq!(cyclic.execute(), vec![1, 2]);

let invariant = nu(u.clone(), pred().dual(u).restrict(|&x| x != 2));
assert_eq!(invariant.execute(), vec![3]);
```

#### Least fixed point μ

`typed::mu(U, S, rule)` computes the least solution of
`X = S ∪ (U ∩ rule(X))` in finite set semantics. Seeds outside U are
rejected. Intermediate types may change. Only feedback is clipped to U.
Each productive round adds at least one new element, so at most |U| − |S|
rounds can add elements. Results are sorted and duplicate-free. Ordinary
typed operators, including aggregation, can consume the resulting plan.

Build a positive body with `variable`, `then`, `map`, `restrict`, `expand`
and `union`. The graph can evaluate these on the new frontier only.
`join` combines two expressions over the same recursive input with a
pair callback returning Option. It uses full evaluation so mixed old/new
pairs survive. The graph treats each μ as one operator. Callbacks must
terminate, be pure and respect equality. Negative recursion and recursive
aggregation are outside this API. Catalog reachability uses μ with an
indexed successor expansion. Its abstract range budgets never limit μ.

```rust
use persist_collections::{Auto, egraph::Limits,
    logical::typed::{mu, recursion::variable, graph::Action}};
let successor = variable::<u8>().restrict(|x| *x < 10).map(|x| x + 1);
let even = successor.then(variable::<u8>().map(|x| x + 1));
let q = mu((0..=6).collect(), [0].into(), even).unwrap();
let graph = Auto.saturate_typed(&q, 7, Limits::default()).unwrap();
assert!(graph.rules().any(|a| a == Action::DeltaMu));
graph.visit(|e| assert_eq!(e.execute(), vec![0, 2, 4, 6]));
```

#### Fixed points and recursive reachability

`Catalog::reachable(table, from, to, seed, policy)` computes reflexive
transitive closure on a finite edge snapshot. A visited set breaks cycles.
Output includes the seed once and is sorted by value. Planning scans edges
to approximate one vertex at a time. Only the resulting range transfers
to the full output. The concrete traversal has no analysis cutoff.

`fixed::solve` accepts a reduced seed and a pure, total, sound abstract step
over the same schema. It joins successive images, then widens expanding
intervals to unknown after `delay` rounds. An invariant must cover both the
seed and its own image. Narrowing intersects it with the joined seed and
image, rechecking both obligations before accepting a refinement. This
can overapproximate the least fixed point. The default budgets are 64
ascending rounds and 4 narrowing attempts with a delay of 2. Exhaustion
before certification or an unsafe growth proposal returns top with
`fallback` set. Untrusted custom transfers cannot supply optimizer facts.

```rust
use persist_collections::{Auto, egraph::Limits,
    logical::typed::attributes::{Catalog, fixed::Policy}};
let edges = [vec![1, 2], vec![2, 3], vec![3, 1], vec![2, 2]];
let c = Catalog::new(vec![(2, &edges)], []).unwrap();
let (flow, report) = c.reachable(0, 0, 1, 1,
    Policy { delay: 0, ..Policy::default() }).unwrap();
assert!(!report.fallback);
assert_eq!(flow.inferred().bounds(0).unwrap(), Some(&(1, 3)));
let q = flow.restrict_range(0, 1, 3).unwrap().distinct().plan();
let g = Auto.saturate_typed(&q, 3, Limits::default()).unwrap();
g.visit(|p| assert_eq!(p.execute(), vec![vec![1], vec![2], vec![3]]));
```

#### Reduced product of six domains

`attributes::domain::Lattice` provides meet, join and precision comparison
for a fixed logical schema. Meet intersects possibilities and combines
guarantees. Join unions cardinalities, takes interval hulls and retains
common guarantee atoms. Keys, FDs, ordered tuple inclusions and structural
support certificates use reverse set inclusion. A support is sufficient,
not necessarily minimal. Never intersect two sets of read positions to
infer a smaller support.

`Product::reduce` propagates inclusion bounds to stability, converts
support to FDs, closes constants under FDs and narrows cardinality when
a key becomes constant. At most one row guarantees the empty key.
An impossible range allows only empty rows; a conflicting nonempty
cardinality yields BOTTOM. This is a finite rule set, not complete
logical implication. Use `Inferred::logical_columns` to interpret the IDs
in `inferred().reduced()`. Only combine states from the same witness
namespace. Manually built products express assumptions and cannot be
injected into a Flow. Catalog inclusions between snapshots stay scoped
to the catalog. Flow carries local equalities as bidirectional inclusions.

```rust
use persist_collections::logical::typed::attributes::{
    analysis::Cardinality, domain::{Inclusion, Interval, Lattice, Product, Reads},
};
let mut a = Product::<i32>::top();
a.inclusions.0.insert(Inclusion(vec![(0, 1)]));
a.ranges.constrain(1, Interval::closed(7, 7));
let mut b = Product::top();
b.supports.0.insert(Reads { inputs: [0].into(), output: 2 });
b.keys.0.insert([2].into());
let result = a.reduce().meet(&b.reduce());
assert_eq!(result.facts().card, Cardinality::AT_MOST_ONE);
```

#### Abstract interpretation

The same transfers used by Flow can run on facts alone, without rows or
callbacks. Start with an unknown schema of a given width or clone facts
from a query in the same catalog. Compose stages with `then` and analyze
two inputs with `pair`. Here the right join key is forced to 7. Grouping
on it produces zero or one group.

Cardinality is the powerset of zero, one and many. `refines` compares
possibility sets by inclusion, `meet` intersects them and `join` unions
them. EMPTY is a possible zero-row execution. BOTTOM represents no
execution. The abstract product also tracks keys, dependencies, origins
and bounds. A constant key implies at most one row and vice versa at most
one row makes every projection unique. The general state has semantic
precision in Lean. Rust exposes component and product lattices in the domain module.
Use fixed::solve for feedback within a fixed schema.

```rust
use persist_collections::logical::typed::attributes::{
    Inferred, column, analysis::{self as ai, Cardinality, Transfer},
};
let infer = ai::range(1, 7, 7)
    .then(ai::map(&[column(1), column(0)]))
    .pair(ai::identity())
    .then(ai::join(&[0], &[0]))
    .then(ai::group_by(&[2]));
let facts = infer.run((Inferred::unknown(2), Inferred::unknown(1))).unwrap();
assert_eq!(facts.bounds(0).unwrap(), Some(&(7, 7)));
assert_eq!(facts.cardinality(), Cardinality::AT_MOST_ONE);
```

#### Constraints on intermediate rows

Start with `Catalog::query` and call `plan()` after the final stage.
`inferred()` exposes bounds, dependencies via `determines`, uniqueness and
known emptiness. Logical attribute IDs survive projection and are separated
on each side of an inner equijoin, even for self joins. Arbitrary predicates
preserve existing constraints. Explicit ranges can narrow them. A computed
column depends on its inputs without an assumed inverse. Join removal
requires a left-only map, inclusion and a unique right base scan in the same
catalog. Grouping emits ordered keys plus one folded value per nonempty
group. Global fold emits one value even on empty input. In the example,
fixing the second part of a composite key makes the first part unique.

Inference is conservative. Pure total callbacks and stable lawful Ord
values are required. This path buffers intermediate rows. The row hint
is a cost estimate, not evidence of cardinality.

```rust
use persist_collections::{Auto, egraph::Limits,
    logical::typed::attributes::{Catalog, Columns, Constraint::Unique, column}};
let rows = [vec![1, 7, 10], vec![1, 8, 20], vec![2, 7, 30]];
let c = Catalog::new(vec![(3, &rows)], [Unique(Columns(0, vec![0,1]))]).unwrap();
let selected = c.query(0).unwrap().restrict_range(1, 7, 7).unwrap()
    .map(vec![column(0), column(2)]).unwrap();
assert!(selected.inferred().is_unique(&[0]).unwrap());
let q = selected.group_by(&[0], 0, |sum, r| sum + r[1]).unwrap()
    .distinct().fold(0, |sum, r| sum + r[1]).distinct().plan();
let g = Auto.saturate_typed(&q, 3, Limits::default()).unwrap();
g.visit(|p| assert_eq!(p.execute(), vec![vec![40]]));
```

#### Constraint inference

`Catalog` validates facts against borrowed snapshots indexed from zero.
`Columns(table, positions)` preserves tuple order. Inclusion composes through
identical intermediate projections. Separate column inclusions do not certify
a tuple. Closed intervals propagate from target to source and intersect
until stable. A singleton implies a constant column, so a composite determinant
may require fewer inputs. Below, column 1 is constant and column 0 therefore
determines the unique column 2.

Use `table` for checked projection/grouping and `Catalog::join_project` for
inferred coverage. A range filter may become an identity or an empty result.
Partial overlap keeps the filter. Catalog construction scans the snapshots
and is outside candidate cost. Rebuild after updates.

```rust
use persist_collections::{Auto, egraph::Limits, logical::typed::{
    attributes::{Catalog, Columns, Constraint::*}, graph::Action,
}};
let rows = [vec![10, 7, 101], vec![20, 7, 102]];
let regions = [vec![7]];
let c = Catalog::new(vec![(3, &rows), (1, &regions)], [
    Included(Columns(0, vec![1]), Columns(1, vec![0])),
    Range { table: 1, column: 0, low: 7, high: 7 },
    Functional { table: 0, from: vec![0, 1], to: vec![2] },
    Unique(Columns(0, vec![2])),
]).unwrap();
assert!(c.table(0).unwrap().is_unique(&[0]).unwrap());
let q = c.restrict_range(0, 1, 6, 8).unwrap();
let g = Auto.saturate_typed(&q, 2, Limits::default()).unwrap();
assert!(g.rules().any(|a| a == Action::SkipRange));
g.visit(|p| assert_eq!(p.execute(), rows));
```

#### Functional dependencies

On an immutable snapshot, `CheckedRows::with_fd(X,Y)` verifies that equal X
values imply equal Y values. Identical rows are allowed. `with_key` separately
checks occurrence uniqueness. Closure repeatedly adds determined columns.
When it contains a key, a raw projection can skip distinct and grouping
can sort by key and wrap singleton groups without building buckets.

For a projected inner equijoin, `join_project` additionally checks coverage
of left keys and uses scalar supports to exclude right-hand reads. Each
left occurrence must match exactly once. Validation scans the inputs during
construction and is outside candidate costs. Revalidate after updates.
Use lawful, stable Ord values and pure, total callbacks. These rules apply
to the checked operators below. Arbitrary join closures remain opaque.

```rust
use persist_collections::{Auto, egraph::Limits, logical::typed::{
    attributes::{CheckedRows, column}, graph::Action,
}};
let departments = [vec![20, 2], vec![10, 1]];
let employees = [vec![10], vec![20], vec![10]];
let d = CheckedRows::new(2, &departments).unwrap()
    .with_fd(&[0], &[1]).unwrap().with_key(&[1]).unwrap();
let e = CheckedRows::new(1, &employees).unwrap();
assert!(d.is_unique(&[0]).unwrap());
let distinct = d.project(&[0]).unwrap().distinct();
let groups = d.group_by(&[0]).unwrap();
let joined = e.join_project(&d, &[0], &[0], vec![column(0)]).unwrap();
let g = Auto.saturate_typed(&joined, 3, Limits::default()).unwrap();
assert!(g.rules().any(|a| a == Action::SkipJoin));
g.visit(|p| assert_eq!(p.execute(), employees));
```

#### Finite attribute dependencies

For uniform `Vec<T>` rows, use `typed::attributes` before calling `plan()`.
The tuple API remains available. Column positions start at zero in the
current schema. A scalar's support is a conservative finite set. Constants
read nothing, zip takes the union and composition substitutes each referenced
field's support. The example reduces {0} to {1,2} and then {0,1} on the right.
`PushThrough(d)` moves a filter across d maps, filters or inner joins.
A mixed dependency stops at the join. Empty support follows the left branch.
Callbacks must be total and pure even for discarded rows. Projected values
may be recomputed. CPU estimates tie across placements, while memory estimates
favor fewer stages buffering unfiltered rows. Use `extract_with` for custom costs.

```rust
use persist_collections::{Auto, egraph::Limits,
    logical::typed::attributes::{Relation, column, constant}};
let a = [vec![1u32], vec![2]];
let b = [vec![3, 4], vec![0, 1]];
let sum = column::<u32>(1).zip(column(2)).map(|(x,y)| x.saturating_add(y));
assert_eq!(sum.dependencies(), &[1,2].into());
let q = Relation::rows(1, &a).unwrap()
    .join(Relation::rows(2, &b).unwrap(), constant(true)).unwrap()
    .map(vec![sum]).unwrap()
    .restrict(column(0).map(|x| x > 5)).unwrap().plan();
let graph = Auto.saturate_typed(&q, 2, Limits::default()).unwrap();
assert_eq!(graph.visit(|e| assert_eq!(e.execute(), vec![vec![7],vec![7]])), 3);
```

The row hint is per stage. Predicate rejects are estimated per 1000 rows.
Costs are heuristic, with eight-byte slots and no disk traffic. Use
`extract_with` to score complete candidates yourself. Callbacks must be
pure, deterministic and total. Unchanged limits bound nodes and candidates.

```rust
use persist_collections::{Auto, Constraints, Objective, egraph::Limits,
    logical::typed::{graph::Action, laws::{Identity, domain}}};
let q = domain::<u8>().map_with(Identity).sort().distinct().covers_domain();
let graph = Auto.saturate_typed(&q, 256, Limits::default()).unwrap();
assert!(graph.rules().any(|r| r == Action::SkipSort));
let plan = graph.extract(Objective::Cpu, Constraints::default()).unwrap();
assert_eq!(plan.expression.actions(), [Action::KnownCoverage]);
assert_eq!(plan.expression.execute(), q.execute());
```

### Logical query plans

```rust
use persist_collections::{Auto, logical::{
    Aggregate::Sum, Column, Compare::Gt, LogicalPlan, PlanError,
}};

let orders = LogicalPlan::source(2, [vec![1, 2], vec![2, 0], vec![1, 3]])?;
let products = LogicalPlan::source(2, [vec![1, 10], vec![2, 20]])?;
let query = orders.join(products, 0, 0)?
    .map([Column::new(3), Column::new(1).affine(2, 0)])?
    .restrict(1, Gt, 0)?
    .group_by(0)?
    .fold(Sum(1))?;

let plan = Auto.optimize(&query);
let (rows, decisions) = plan.execute_with_trace();
assert_eq!(rows, vec![vec![10, 10]]);
assert_eq!(rows, query.execute());
assert_eq!(decisions.len(), 1);
# Ok::<(), PlanError>(())
```

Build a pure expression over immutable rows of signed 64-bit integers. Supply the width even for empty sources. Column numbers start at zero and are checked at construction. In the example, orders contain a product ID and quantity, products contain an ID and category. The result gives doubled positive quantities per category.

The reference `execute()` follows the declared tree. `Auto.optimize` composes adjacent projections, combines filters and moves single-column tests through projections and onto the correct join input. A fold is a boundary. `plan.logical()` exposes the rewritten expression. During execution, the binary optimizer sees the filtered data. Contiguous equijoin regions with 3–10 inputs use the join graph optimizer. Larger regions use binary execution at the root and optimize their children recursively. The trace records binary costs or graph trees and estimated work in execution order.

Joins concatenate columns in left-major order. `Column::new(i).affine(m,b)` computes m×x+b. Arithmetic wraps at 64 bits. A global `Count` or `Sum(i)` produces one row, zero on empty input. Grouped folds return [key, result] in ascending key order, with no rows for empty input. Calling `execute()` directly on a partition returns the grouped rows. Intermediate results are materialized. See the [logical equivalence proof](verification/lean/LogicalPlan.lean).

### Joining two collections

`join(left, right, relation)` is an inner join for any binary predicate. Each left occurrence is paired with every matching right occurrence in input order. A matching pair with multiplicities m and n occurs m × n times.

```rust
use persist_collections::{All, Matching, fold, join, map, restrict};

let orders = [("tea", 2_u64), ("tea", 3), ("milk", 0)];
let prices = [("tea", 4_u64), ("milk", 5)];
let active = restrict(&orders, Matching(|_, order: &(&str, u64)| order.1 > 0));
let matches = join(active, restrict(&prices, All),
    |(_, order), (_, price)| order.0 == price.0);
let amounts = map(matches, |((_, order), (_, price))| order.1 * price.1);
assert_eq!(fold(amounts, 0, |a, x| a + x), 20);

assert_eq!(join([1, 1], [1, 1, 1], |a, b| a == b).count(), 6);
```

This nested-loop strategy streams the left side and buffers the finite right side once, on the first left item. An empty left input never reads the right. With L and R rows it uses O(L × R) comparisons and O(R) buffer space. Candidates are cloned before testing. Pass references or borrowed `restrict` results for large rows. [Lean verifies](verification/lean/Joining.lean) the exact sequence, multiplicities and composition with map and fold.

#### Choosing a join strategy

```rust
use persist_collections::{JoinStrategy, JoinTable};

let prices = JoinTable::new([("tea", 4), ("tea", 5)], |p| p.0).with_index();
let plan = prices.plan([("tea", 2), ("tea", 3)], |o| o.0, JoinStrategy::Auto).unwrap();
assert_eq!(plan.strategy(), JoinStrategy::NestedLoop);
let amounts: Vec<_> = plan.iter().map(|(o, p)| o.1 * p.1).collect();
assert_eq!(amounts, [8, 10, 12, 15]);
```

The definition is the ordered Cartesian product filtered by the relation. For arbitrary predicates, `join_with` accepts `NestedLoop` or `Auto`. For equality, supply the two key projections. Change only the strategy to compare plans. Each plan preserves left order and the original order of right matches.

For keyed joins, `Auto` minimizes estimated work over the eligible paths.

1. `Index` probes a reusable in-memory BTreeMap built by `with_index` on the same immutable right snapshot.
2. `Merge` requires both projected key sequences to be nondecreasing. Planning checks every adjacent pair and reuses equal runs.
3. `Hash` builds temporary right buckets. Use consistent Ord, Eq and Hash implementations.
4. `NestedLoop` checks every pair.

An unavailable explicit choice returns `UnsupportedJoin`. Both keyed inputs are buffered with their keys, and `iter()` streams borrowed pairs. Use `plan_ordered` for Ord keys without Hash. See the [equivalence proof](verification/lean/JoinStrategy.lean).

#### Join estimates

`plan.costs()` reports live lengths L and R, estimated matches M and eligible costs. By default each side contributes up to 128 evenly spaced keys weighted by stratum size. M sums the products of corresponding key frequencies. With at most 128 rows on each side this counts every occurrence. Larger periodic inputs can bias sampling. To reuse right-side text statistics, supply a histogram of the same key domain. Missing estimates fall back to sampling.

Work units in tie order are NestedLoop L×R+M, Merge L+R+M, Index L×(1+ceil(log₂(max(1,R))))+2M and Hash 2×(L+R)+1+2M. All paths pay for output. Posting paths also pay for indirect reads. These saturating CPU estimates exclude shared preparation, sampling and prior index construction. They do not guarantee minimum elapsed time. Manual plans skip estimation. The low-level `choose_join` only sees capabilities and retains its priority fallback when given Auto directly.

An old estimate of zero still returns every matching pair.

```rust
use persist_collections::{AssociateKey, Auto, Histogram, JoinTable, PersistentBPlusTree};

let mut source = PersistentBPlusTree::new();
source.associate_key(1_u64, "old").unwrap();
let stats = Histogram::analyze(&source);
let table = JoinTable::new(["x", "x", "a", "y", "x", "x"], |s| *s);
let plan = Auto.with_statistics(&stats).plan_join(&table, ["x", "y", "x", "x"], |s| *s);
assert_eq!(plan.costs().unwrap().matches, 0);
assert_eq!(plan.iter().count(), 13);
```

#### Ordering multiple joins

Use 2–12 immutable JoinTables of the same key and row types, joined by equality on one shared projected key. Each step adds one base table on the right. Subset dynamic programming minimizes the sum of estimated binary work over all such orders. It examines O(n·2ⁿ) transitions. Guaranteed merge eligibility requires sorted inputs across the subset. The model excludes planning, copying intermediate tuples and final sorting.

For each subset, multiply the sampled frequencies of each shared key and sum across keys. Missing keys contribute zero. For text keys, `Auto.with_statistics(&histograms).plan_joins(&inputs)` accepts parallel arrays of summaries and tables. Estimates never prune execution. In this example joining the two large tables first produces 5,000 pairs. Including the third table first avoids that intermediate.

Inspect `order()` for zero-based table indices and `steps()` for estimates and strategies. Execution materializes intermediates and sorts original row-position tuples lexicographically. `positions()` returns these tuples and `execute()` returns corresponding borrowed rows in declaration order. Repeated rows remain distinct. Actual memory use can grow with the full join output.

```rust
use persist_collections::{Auto, JoinTable};

let inputs = [
    JoinTable::new(0..100, |i| i % 2),
    JoinTable::new(0..100, |i| i % 2),
    JoinTable::new([2], |i| *i),
];
let fixed = Auto.joins_in_order(&inputs, &[0, 1, 2]).unwrap();
let plan = Auto.plan_joins(&inputs).unwrap();
assert_eq!(fixed.steps()[0].costs.matches, 5000);
assert_eq!(plan.steps()[0].costs.matches, 0);
assert!(plan.estimated_work() < fixed.estimated_work());
assert!(plan.execute().is_empty());
```

#### Join graphs and bushy trees

```rust
use persist_collections::{Auto, JoinGraph, JoinTree::Leaf};

let mut graph = JoinGraph::new([2, 3, 2, 2]).unwrap();
graph.connect(0, [7, 9], 1, [7, 9, 7]).unwrap();
graph.connect(1, ["tea", "tea", "milk"], 2, ["milk", "tea"]).unwrap();
graph.connect(2, [true, false], 3, [false, true]).unwrap();

let plan = Auto.plan_graph(&graph);
let bushy = Leaf(0).join(Leaf(1)).join(Leaf(2).join(Leaf(3)));
let fixed = Auto.graph_with_tree(&graph, bushy).unwrap();
assert_eq!(plan.positions(), fixed.positions());
assert_eq!(plan.positions(), vec![vec![0,0,1,0], vec![0,2,0,1], vec![1,1,1,0]]);
```

Declare 2–10 input lengths. Each edge supplies two key columns in the original row order. Their key types must agree within the edge. Different edges can use unrelated types. Columns are encoded immediately, so use the same source snapshots when reading payloads via the zero-based tuples from `positions()`. Declare separate slots for self joins.

Every branch compares **all** edges crossing its cut as one composite key. Parallel edges and cycles add conditions. A cut without edges forms a Cartesian product, which can be large. Original row positions distinguish repeated values. Execution materializes intermediates and sorts the final tuples in declaration order.

`Auto.plan_graph` compares all binary partitions using subset dynamic programming (O(3ⁿ) split visits). It multiplies live input lengths by per-edge match fractions computed from full key frequencies. Correlation among edges can bias this independence estimate. `steps()` lists binary costs in postorder. Graph intermediates carry no guaranteed ordering or reusable index, so keyed cuts use the existing NestedLoop or Hash cost model. Unkeyed cuts use NestedLoop. `estimated_work()` excludes dictionary construction, tuple copies and the final sort. Manual trees must include every input exactly once.

### Compose restrict, map and fold

`map` transforms each selected occurrence on demand. The two copies of 2 below both contribute to the total. Include the original address in the returned tuple if later steps need it.

```rust
use persist_collections::{Matching, fold, map, restrict};

let xs = [2_u64, 3, 2, 4];
let even = restrict(&xs, Matching(|_, x: &u64| x % 2 == 0));
let squares = map(even, |(_, x)| x * x);
let total = fold(squares, 0, |acc, x| acc + x);
assert_eq!(total, 24);
```

The adapters pass one element at a time without collecting an intermediate vector. The selected search strategy may do its own buffering. [Lean proves](verification/lean/Mapping.lean) that pure projections compose and that the pipeline equals one left fold applying the predicate before the transformation. For checked addition of u64 values, use `sum` in place of the final fold.

### Left folds and per-class aggregation

`fold` visits each occurrence in iteration order and returns the initial value on empty input. `Grouped::fold_groups` creates a fresh accumulator per key. Within each class it preserves the original order.

```rust
use persist_collections::{count, fold, group_by, max, min, sum, FoldOverflow};

let xs = [3_u64, 2, 3, 4, 1];
assert_eq!(fold(xs, 0, |a, x| a * 10 + x), 32341);
assert_eq!(count(xs), Ok(5));
assert_eq!(sum(xs), Ok(13));
assert_eq!(sum([u64::MAX, 1]), Err(FoldOverflow));
assert_eq!((min(xs), max(xs)), (Some(1), Some(4)));

let groups = group_by(xs, |x| x % 2);
let digits: Vec<_> = groups.fold_groups(|_| 0, |a, x| a * 10 + x).collect();
assert_eq!(digits, [(&0, 24), (&1, 331)]);
let totals: Vec<_> = groups.iter().map(|(_, vs)| sum(vs.iter().copied())).collect();
assert_eq!(totals, [Ok(6), Ok(7)]);
```

`count` and the unsigned `sum` return `Ok(0)` for empty input and `Err(FoldOverflow)` above u64::MAX. Both consume the entire finite iterator. `min` and `max` return `None` on empty input and keep the first representative on ties. [Lean proves](verification/lean/Folding.lean) that each grouped fold matches filtering then folding. Reordering is safe when updates commute.

### Grouping and Top-K

`frequencies` counts equal keys. `top_k` ranks individual (key, score) pairs by descending score, then ascending key. Duplicate pairs are preserved. Both accept iterators over ordered keys. [Lean proves](verification/lean/Ranking.lean) that the bounded result equals the first K entries of a fully sorted permutation.

```rust
use persist_collections::{frequencies, top_k};

let counts = frequencies(["pear", "apple", "pear", "plum", "apple"]);
assert_eq!(counts, [("apple", 2), ("pear", 2), ("plum", 1)]);
assert_eq!(top_k(counts, 2), [("apple", 2), ("pear", 2)]);
```

For n entries in one bucket, grouping uses O(n log n) time and O(n) temporary space. Ranking d distinct keys uses O(d × (K + 1)) time and O(K) extra space. Histograms use K = 16.

### Hash lookup by exact text

```rust
use persist_collections::{AccessPath, AssociateKey, Auto, HashIndex, HashLookup,
                          PersistentBPlusTree, RecordPredicate::*, restrict};

let mut tree = PersistentBPlusTree::new();
for id in 0..128 {
    tree.associate_key(id, if id == 7 { "rare" } else { "common" })?;
}
let view = HashIndex::build(&tree);
let p = TextEq("rare");
assert_eq!(Auto.explain(&view, &p).path, AccessPath::HashLookup);
assert_eq!(Auto.explain(&view, &TextEq("common")).path, AccessPath::FullScan);
let narrow = IdBetween(1..=3).and(TextEq("common"));
assert_eq!(Auto.explain(&view, &narrow).path, AccessPath::OrderedRange);
assert!(restrict(&view, p.clone().using(HashLookup)).eq(restrict(&view, p.using(Auto))));
# Ok::<(), std::io::Error>(())
```

Build a read-only view over one version of a tree or `IdRecords`. Construction visits every row once and stores one ID and reference per row, grouped by borrowed text in ascending ID order. Reuse the view across queries. Release it before updating the source and rebuild for the new version. Keep text projections stable while borrowed.

`Auto` and `Auto.with_statistics(&stats)` compare scan and range costs with 1 + 2f, where f is the exact posting length for the first text equality. The one-time build cost is excluded. All f entries are checked against the original predicate, including ID bounds. Histogram estimates can change the range cost. Ties prefer scan, then range, then hash. Without an index or text equality, explicit `HashLookup` scans and automatic planning skips hash. An indexed miss yields no candidates. [Lean proves ordered equivalence](verification/lean/HashLookup.lean).

### Maintaining a mutable index and statistics

```rust
use persist_collections::{apply, restrict, Auto, IdChange, IdRecords,
                          Maintained, Maintenance, RecordPredicate};

let mut rows = Maintained::new(IdRecords::empty(), Maintenance::Deferred);
let id = rows.insert("note".into())?;
let p = RecordPredicate::TextEq("note");
assert_eq!(restrict(&rows, p.clone().using(Auto)).count(), 1);
assert_eq!(Auto.explain(&rows, &p).hash_candidates, None);
rows.flush();
assert_eq!(Auto.explain(&rows, &p).hash_candidates, Some(1));
rows.set_policy(Maintenance::Immediate);
apply(&mut rows, IdChange::Delete { id })?;
rows.set_policy(Maintenance::Rebuild);
let next = rows.insert("note".into())?;
rows.delete(next)?;
assert_eq!(restrict(&rows, p.using(Auto)).count(), 0);
# Ok::<(), std::io::Error>(())
```

Wrap `IdRecords` or `PersistentBPlusTree<u64, V>` with stable text values. Tree `insert(key, value)` also replaces a value. The same policy covers `delete` and `apply` (including `MapChange`). The wrapper owns the source. Use `source()` to read it or `into_inner()` to recover it.

| Policy | After a successful change |
| --- | --- |
| `Immediate` | Update the affected ID in the key and text lists. Sorted vector shifts may be linear. |
| `Deferred` | Remember the original text once per touched ID. Until `flush()`, queries read current rows without using dirty postings or statistics. |
| `Rebuild` | Rescan the whole current collection after every write. |

Switching policies flushes pending IDs. `rebuild()` refreshes everything on demand. This is in-memory maintenance. Flush does not persist data. Ordered IDs take linear extra space and provide exact range and text counts via binary search. `Auto` uses them by default and charges an extra primary lookup per hash candidate. Explicit histograms remain independent snapshots. See the [maintenance proof](verification/lean/IndexMaintenance.lean).

### Concurrent WAL inserts

With JSON and checksum enabled, clone the client across threads and serve the inbox on a dedicated thread. The writer groups up to 16 already waiting inserts without a timer. Queue capacity counts requests, not bytes. IDs follow receive order. Each reply waits for local durability. Drop every client before joining the writer. This provides neither atomic multi-row commits nor replication. Reconcile unknown outcomes after reopening before any retry. [Measurements](tools/bench/performance.ja.md).

```rust
# #[cfg(all(feature="json",feature="checksum"))]
# fn queued() -> std::io::Result<()> {
use persist_collections::{IndexedWal, IndexRecovery, Json, WalInserts};
let dir = tempfile::tempdir()?;
let mut db = IndexedWal::<Json>::open(dir.path(), IndexRecovery::Rebuild)?;
let (client, inbox) = WalInserts::channel(32);
std::thread::scope(|scope| -> std::io::Result<()> {
    let writer = scope.spawn(|| inbox.serve(&mut db));
    let other = client.clone();
    let first = scope.spawn(move || other.insert("red".into()));
    let second = client.insert("blue".into());
    drop(client);
    let red = first.join().unwrap()?;
    writer.join().unwrap()?;
    assert_ne!(red, second?);
    Ok(())
})
# }
```

### Recovering an ID index after a crash

Use an existing directory with the JSON and checksum features enabled. The session holds the same exclusive lock as the WAL CLI. Drop it before reopening. The CLI still uses the original WAL path when the flag is omitted.

| IndexRecovery / CLI | Publication and restart |
| --- | --- |
| `Saved` / `saved` | Save `secondary.saved` after each durable write or checkpoint. Validate against the final recovered records. |
| `Rebuild` / `rebuild` | Ignore index files. Rebuild once after primary replay. |
| `WalDelta` / `wal-delta` | Save `secondary.base` at checkpoint. Validate or rebuild the base, then apply only complete newer WAL entries to records and index together. |

```rust
# #[cfg(all(feature="json",feature="checksum"))]
# fn example() -> std::io::Result<()> {
use persist_collections::{Auto, IndexRecovery, IndexedWal, Json, RecordPredicate, restrict};

let dir = tempfile::tempdir()?;
let mut db = IndexedWal::<Json>::open(dir.path(), IndexRecovery::WalDelta)?;
db.insert("first".into())?;
db.checkpoint()?;
assert!(db.index_save_error().is_none());
db.insert("second".into())?;
drop(db);

let db = IndexedWal::<Json>::open(dir.path(), IndexRecovery::WalDelta)?;
assert!(db.recovery().loaded_index);
assert_eq!(db.recovery().index_deltas, 1);
let p = RecordPredicate::TextEq("second");
assert_eq!(restrict(db.records()?, p.using(Auto)).next().unwrap().0, 2);
# Ok(())
# }
# fn main() -> std::io::Result<()> {
# #[cfg(all(feature="json",feature="checksum"))]
# example()?;
# Ok(())
# }
```

```sh
mkdir wal-demo
persist-collections --strategy wal --index-recovery wal-delta wal-demo insert first
persist-collections --strategy wal --index-recovery wal-delta wal-demo checkpoint
persist-collections --strategy wal --index-recovery wal-delta wal-demo insert second
persist-collections --strategy wal --index-recovery wal-delta wal-demo query second
```

The index includes sorted keys and text postings for exact statistics. Reopening validates version, checksum, sequence, every ID and text association, order and coverage. This can cost O(n log n). Missing or invalid indexes trigger reconstruction. A cache write failure is reported separately by `index_save_error()` and does not undo a committed primary write. Drop and reopen after a primary write failure before deciding whether to retry.

The primary checkpoint and contiguous WAL prefix determine the recovered version. An incomplete tail is ignored. Invalid complete frames and sequence gaps fail recovery. A complete unacknowledged change can be present. [Lean proof](verification/lean/IndexRecovery.lean) assumes decoded frames and a valid published checkpoint. Tests simulate truncated files and publication boundaries. This API covers ID records in WAL stores.

### Combining policies across restart

The WAL model covers 108 requests (4 search choices × 3 statistics choices × 3 maintenance policies × 3 index recovery policies). Manual search ignores estimates. Use `Auto` for live counts, `Auto.with_statistics(&histogram)` for advisory estimates or `Auto.with_statistics(&NoStatistics)` for the range width bound. The posting length remains available on a clean index.

Maintenance starts in immediate mode on every open. Call `set_maintenance` for subsequent writes. While deferred edits are pending, exact counts are unavailable and hash requests fall back to a scan. `flush_index()` refreshes memory only. Saved mode flushes before each index publication, effectively ending deferral at every commit. WAL delta mode flushes at checkpoint publication. Rebuild mode writes no index. For the same primary replay outcome, switching policies preserves the entire ordered result. See the [composition theorem](verification/lean/Composition.lean).

```rust
# #[cfg(all(feature="json",feature="checksum"))]
# fn example() -> std::io::Result<()> {
use persist_collections::{Auto, IndexRecovery, IndexedWal, Json, Maintenance,
                          NoStatistics, RecordPredicate, restrict};

let dir = tempfile::tempdir()?;
let mut db = IndexedWal::<Json>::open(dir.path(), IndexRecovery::WalDelta)?;
db.set_maintenance(Maintenance::Deferred)?;
db.insert("note".into())?;
db.checkpoint()?;
db.insert("note".into())?;
let p = RecordPredicate::TextEq("note");
assert_eq!(Auto.explain(db.records()?, &p).hash_candidates, None);
assert_eq!(restrict(db.records()?, p.clone().using(Auto)).count(), 2);
drop(db);

let db = IndexedWal::<Json>::open(dir.path(), IndexRecovery::Rebuild)?;
let query = p.using(Auto.with_statistics(&NoStatistics));
assert_eq!(restrict(db.records()?, query).count(), 2);
# Ok(())
# }
# fn main() -> std::io::Result<()> {
# #[cfg(all(feature="json",feature="checksum"))]
# example()?;
# Ok(())
# }
```

### Equivalent reads across persistence strategies

After a successful restart, a whole snapshot, WAL store and copy-on-write B+ tree return the same ordered rows for the same predicate when they recover the same logical version. A version consists of the ID-to-text relation and the next ID. Deleting the largest ID does not reset the counter. File offsets, WAL sequence numbers and root generation numbers are local to each backend.

The [Lean proof](verification/lean/Persistence.lean) connects atomic snapshot publication, WAL replay and the extracted COW range visitor. It also covers compatible query plans on the recovered version. An interrupted write can leave different stores on different versions. The theorem compares equal versions and does not require the stores to resolve uncertain commits identically. See [assumptions and scope](verification/README.md#cross-backend-recovery).

## Share a snapshot through a local daemon

On Linux, macOS, or WSL, start a daemon in one terminal. Use a new private directory on the local Unix filesystem:

```sh
mkdir -m 700 "$HOME/.persist-collections-demo"
cargo run -- daemon serve "$HOME/.persist-collections-demo/store.sock"
```

In another terminal, point each command to that socket:

```sh
cargo run -- --backend daemon --format postcard "$HOME/.persist-collections-demo/store.sock" insert "first note"
cargo run -- --backend daemon --format postcard "$HOME/.persist-collections-demo/store.sock" list
cargo run -- --backend daemon --format postcard "$HOME/.persist-collections-demo/store.sock" delete 1
```

In Rust, use `DaemonSnapshot::<Postcard>::open_vec`, `open_array`, or `open_value` with the socket path and a fallback. Call `save()` as with a file backend. The socket stores one snapshot, and the first save establishes its codec. Use the same codec and Rust schema for subsequent clients. Custom codecs can implement `daemon::DaemonFormat` with an identifier unique to their encoding.

A successful daemon save confirms that the snapshot reached the daemon's RAM. It survives CLI exits and is cleared when the daemon exits. File snapshots use file synchronization and replacement; in-process memory keeps state in the caller. The format choice is independent of these lifetimes.

Concurrent clients holding stale snapshots receive a conflict. Reopen and apply the intended change to the latest state. If the connection drops while saving, reopen and inspect the data before retrying. Each connection is tied to the daemon process that opened it, and the client never reconnects automatically. Idle sessions expire after 30 seconds. The daemon supports 16 active connections and snapshots up to 16 MiB.

The socket is local to trusted clients with access to its directory. Stop the daemon with Ctrl+C. Before reusing the socket path, confirm the process has stopped and remove its leftover socket file, or choose a new path. Native Windows supports the file backend.

## Recovery and backup

The crash tests terminate a child process after writing the temporary file, after syncing it, and after publishing it. The save failure tests inject errors at the same checkpoints. A failure after publication can leave the complete new state visible, so reopen the file before retrying an update. The tests cover process termination and injected failures. Power-loss durability depends on the filesystem and platform. Unix syncs the parent directory after publication.

Create a backup and restore it to a separate path:

```sh
cargo run -- records.json backup backup.json
cargo run -- recovered.json restore backup.json
cargo run -- recovered.json list
```

Both commands capture and validate the records and next ID, then write them to a new destination file. File sources are locked while read, and the CLI locks the destination while writing. Restore preserves the records and next ID from the backup, so IDs issued after the backup may be reused in the recovered store. Keep backups on independent storage and retain the damaged file for diagnosis. Tests include fixed snapshots for the original JSON, MessagePack, and Postcard layouts.

To back up a daemon using a different format, set `--format` to the live store's format and `--backup-format` to the archive's format. A daemon with no saved snapshot returns an error. For restore, `--format` selects the new file's format and `--backup-format` selects the archive's format. Omitting `--backup-format` uses the same format for both.

```sh
cargo run -- --backend daemon --format postcard --backup-format json-crc32 "$HOME/.persist-collections-demo/store.sock" backup backup.json
cargo run -- --format msgpack --backup-format json-crc32 recovered.msgpack restore backup.json
cargo run -- --format msgpack recovered.msgpack list
```

Rust callers can use the synchronous `backup_once(read_snapshot, write_backup)` with typed functions or closures. Pair `DaemonSnapshot::<F>::read_value` or `FileSnapshot::<F>::read_value` with `FileSnapshot::<G>::create_value` to copy a complete snapshot. Use the same record type to read and restore it. A caller can choose when to invoke it independently of `save()`. This API performs a full backup of a single captured state.

## Optional checksums

Use `FileSnapshot<Checked<YourFormat>>` in Rust or add `-crc32` to a CLI format, such as `--format postcard-crc32`. The wrapper buffers the encoded payload on read and verifies a CRC-32 before decoding. It can detect accidental changes, including altered values that still parse. The file uses a versioned header and stores the checksum. Open existing unchecked snapshots with their original format names. Use CRC-32 for accidental corruption detection only.

```sh
cargo run -- --format postcard-crc32 checked.postcard insert "first note"
cargo run -- --format postcard-crc32 checked.postcard list
```

## Scope

The snapshot, WAL, and original `cow-btree` CLI strategies manage one collection per store. The library's `DurableDatabaseSystem` supports candidate databases and atomic ROOT publication. Process termination tests run on Linux, Windows, and macOS. Physical power-loss recovery on real hardware remains unverified.

## Verify

Run `cargo test --locked` from the repository root. GitHub Actions runs the suite on Linux, Windows, and macOS.

## License

[MIT](https://github.com/YoshiakiNishimura/persist-collections/blob/main/LICENSE)

[Replay validation](verification/lean/ReplicaReplay.lean) derives the reconstructed log image from the base, ordered edits and checked lengths.
[Extracted replay](verification/lean/ReplicaReplayLoop.lean) connects successful Rust log and differential replay to recovery even when individual allocation requests may fail.
For successful per-entry loads, `paired` and `loadedPlan` show that zipping the manifest and payload tails drops no edits.
The extracted manifest checks now establish that a base exists, the edit count is bounded and the base generation is valid.
A strict majority of intact frames feeds the replay model. Without a majority the model rejects the frame.
[Frame validation](verification/lean/ReplicaFrame.lean) proves exactly when a majority of framed bytes passes the modeled decoder, without assuming unique checksums.
[Extracted frame checks](verification/lean/ReplicaStrip.lean) verify complete prefix matching and exact payload length after majority selection.
[Shared frame tags](verification/lean/ReplicaTag.lean) prove the Rust writer and reader use the same 16-byte format and connect indexed reads to recovery.
[Envelope validation](verification/lean/ReplicaEnvelope.lean) connects checked frame sizes and complete base replacement to replay and recovery.
[Page reassembly](verification/lean/ReplicaPages.lean) proves that every accepted page appears at the expected offset and that the reconstructed length matches the manifest.
[Final validation](verification/lean/ReplicaFinal.lean) connects Page, Log and Differential reconstruction to adaptive planning and conditional CTL recovery.
[History bounds](verification/lean/ReplicaHistory.lean) characterize platform overflow and connect whole-envelope observations to the same recovery condition.
[Exact slot reads](verification/lean/ReplicaRead.lean) exclude short or oversized votes while preserving a strict majority of correctly sized copies.
[Two-stage voting](verification/lean/ReplicaSize.lean) verifies that a majority for the file size cannot substitute for a majority of identical bytes.
[Generation names](verification/lean/ReplicaName.lean) rely on unique generation numbers. Do not rename replica directories or move slots between layouts.
[Envelope decoding](verification/lean/ReplicaSeal.lean) verifies the extracted reader against the four-byte checksum trailer and generation prefix.
[Private slot recovery](verification/lean/ReplicaSealWrite.lean) distinguishes a readable staged copy from a published generation after sync failure.
[Shared checksum inputs](verification/lean/ReplicaDigest.lean) remove the streaming-equivalence premise by verifying the writer and reader use the same two byte slices.
[Published copies](verification/lean/ReplicaPublished.lean) recover the original payload with up to one faulty slot out of three or two out of five per read. Count missing files, failed reads and corruption together.
[Publication and voting](verification/lean/ReplicaCommit.lean) count faults by comparing each observed slot with its staged output. An uncertain generation is eligible only if recovery finds it live.
[Recovery groups](verification/lean/ReplicaGroup.lean) derive the byte majority after size filtering and connect the envelope decoder to the recovery model, including rejected input.
[Whole-image restart](verification/lean/ReplicaWhole.lean) links directory selection and verified slot voting to the CTL recovery guarantee for the selected generation, assuming its payload decodes to the intended bundle.
[Unit file votes](verification/lean/ReplicaParts.lean) preserve manifest order and slot positions. Each part needs its own strict majority of intact copies.
[Unit restart](verification/lean/ReplicaImage.lean) connects manifest and part votes to CTL recovery for canonical page, log and differential plans. Concrete manifest decoding remains a separate obligation.
[Part writes and reuse](verification/lean/ReplicaEmit.lean) compare restart observations with verified hard links or completed writes. A shared inode can affect multiple generations.
[Log and differential histories](verification/lean/ReplicaTimeline.lean) cover base-only writes, log resets after 32 edits and replacement of an empty differential base.
[History restart](verification/lean/ReplicaHistoryCTL.lean) connects retained edits and base-only resets to CTL recovery using the mathematical splice fold.
[Extracted replay](verification/lean/ReplicaPatchChain.lean) matches the timeline fold for successful edit loops. Completion requires ordered origins, intermediate images within the Vec limit and successful allocation.
[Writer invariants](verification/lean/ReplicaOrigins.lean) derive replay order and intermediate size bounds from fresh generations and Vec-sized inputs, including reused differential edits.
[Frame identity](verification/lean/ReplicaFrames.lean) binds each part to its origin, index and bytes. Reused pages can have origins in any order.
[Page reconstruction](verification/lean/ReplicaPageWriter.lean) verifies page counts, lengths and final checksum acceptance, including empty inputs and partial final pages.
[Extracted page emission](verification/lean/ReplicaEmitPages.lean) verifies the writer emits 4096-byte chunks in order, skips empty input and propagates the first callback error.
[Page callbacks](verification/lean/ReplicaPageCallback.lean) connect the extracted loop to origin reuse, accumulated page records and ordered read-back under a per-slot storage contract.
[Unit slot loop](verification/lean/ReplicaSlotLoop.lean) checks every configured copy before recording a part. A mismatched link must be removed before writing a replacement.
[Page storage contract](verification/lean/ReplicaSlotContract.lean) derives page read-back from successful slot writes and the damage limit for the pages actually emitted.
[Page CTL recovery](verification/lean/ReplicaPageCTL.lean) ties the selected generation to both extracted output loops and the manifest vote.
[Log and differential slot recovery](verification/lean/ReplicaChainSlots.lean) connects per-part writes and restart damage limits to replay and CTL recovery, including base-only resets.
[Reusing a decoded history](verification/lean/ReplicaRestage.lean) proves that prior headers and blocks pair without truncation and the first block supplies the differential base.
[Failed update recovery](verification/lean/ReplicaEditFailure.lean) identifies the first failed log or differential part and shows that a readable prior image remains the recovery source.
[Edit emission](verification/lean/ReplicaEditLoop.lean) checks ordered delivery and first-error termination for retained log edits, differential pairs and literal resets.
[Edit inputs](verification/lean/ReplicaEditInput.lean) relate the writer's log, differential and reset branches to the extracted emission loop.
[Decoded edit input](verification/lean/ReplicaDecodedInput.lean) derives the next writer's typed headers and blocks from the previous manifest vote and part reads.
[Positional reuse](verification/lean/ReplicaPosition.lean) checks the prior block and both edit boundaries at the next output position before retaining an origin.
[Full manifest voting](verification/lean/ReplicaManifestVote.lean) reconstructs indexed edit records from one manifest vote and the observed slot positions, including failed reads.
[Manifest CTL recovery](verification/lean/ReplicaManifestCTL.lean) ties the winning full manifest to the selected generation, reconstructed records, extracted replay and recovered version.
[Repeated renewals](verification/lean/ReplicaRenew.lean) derive manifest votes and exact log or differential read-back after each successful emission under per-generation damage bounds.
[Part fault masks](verification/lean/ReplicaMask.lean) allow different failed replica positions for each part, including missing or arbitrary bytes.
[Shared inode model](verification/lean/ReplicaInode.lean) projects a common physical fault set onto replica positions, allowing aliases across generations.
[Hard-link histories](verification/lean/ReplicaLinks.lean) preserve distinct replica identities across repeated same-slot links and fallback creates.
[Writer placement](verification/lean/ReplicaPlacement.lean) derives slot identity and stored bytes from the same successful log or differential writer trace under explicit filesystem laws.
[Generation histories](verification/lean/ReplicaPlacement.lean) derive base slot separation from earlier writes at fixed replica width, starting with no prior parts.
[Extracted reuse guard](verification/lean/ReplicaReuseGuard.lean) checks both splice bounds and every body byte before retaining a prior origin or permitting a hard link.
[Edit prefix invariant](verification/lean/ReplicaPrefix.lean) relates each guarded write to its input position and excludes a failing part from the accumulated records.
[Guarded failure recovery](verification/lean/ReplicaStopCTL.lean) identifies a failed slot at the first unrecorded edit and connects rejection to source recovery under CTL.
[Private staging](verification/lean/ReplicaPrivate.lean) preserves live source bytes across arbitrary prefixes of modeled links, removals, exclusive creates and partial writes.
[Single-slot effects](verification/lean/ReplicaAttempt.lean) connect extracted emit_unit status to private file changes, including partial writes and failed synchronization.
[Ordered slot execution](verification/lean/ReplicaOrdered.lean) connects the extracted loop to private file operations and proves names after the first failing slot remain unchanged.
[Part execution order](verification/lean/ReplicaPartsOrder.lean) chains successful parts into the exact failing frame, preserving live bytes and unused paths.
[Arbitrary staging traces](verification/lean/ReplicaAllEffects.lean) preserve pinned source recovery for any modeled sequence of attempts, slots and parts under shared fault limits.
[Bounded link reads](verification/lean/ReplicaLinkRead.lean) rule out matching a strict prefix of a longer stable file under the extracted length check.
[Fresh slot writes](verification/lean/ReplicaFreshIO.lean) derive final stored bytes from successful ordered slot effects and preserve earlier slots across later writes.
[Cross-part placement](verification/lean/ReplicaBlocks.lean) preserves earlier bytes and paths through later part writes in a disjoint logical allocation model.
[Resolving staged names](verification/lean/ReplicaTargets.lean) derives each successful replica identity and observation from the final private namespace.
[Whole edit layout](verification/lean/ReplicaAssembly.lean) assembles successful part traces into an installed layout and proves exact read-back after log or differential staging.
[Derived emission](verification/lean/ReplicaDerived.lean) proves extracted edit success and the 33-record bound from successful ordered part traces and decoded inputs.
[Trace-based manifest CTL](verification/lean/ReplicaTraceCTL.lean) derives destination writes and survival from ordered traces for the selected updated generation, using one manifest vote throughout recovery.
[Generation directory recovery](verification/lean/ReplicaDirectory.lean) derives the selected child mapping across rename, interrupted parent sync and retirement.
[Directory CTL](verification/lean/ReplicaDirectoryCTL.lean) connects the selected old or new child mapping to the same manifest vote, exact bytes and recovered version.
[Joint directory recovery](verification/lean/ReplicaFolder.lean) projects manifest slots and part names from the same selected directory under a fixed manifest decoder.
[Manifest media faults](verification/lean/ReplicaFolderMedia.lean) bound damaged manifest rows using distinct inode lifetimes and complete chunked reads of healthy files.
[Shared storage faults](verification/lean/ReplicaSharedMedia.lean) use one inode table and one fault budget for manifest and part recovery.
[Manifest slot storage](verification/lean/ReplicaManifestStore.lean) derives confined writes and exact pre-damage contents from the accepted extracted publication loop.
[Manifest allocation boundary](verification/lean/ReplicaFloor.lean) derives a disjoint logical identity interval for manifest writes from the staged part trace.
[Envelope capacity](verification/lean/ReplicaCapacity.lean) rejects oversized replicas before publication when the generation name, actual stored payload and four-byte trailer exceed the local reader limit.
[Stateful slot writes](verification/lean/ReplicaDiskSink.lean) run the extracted byte loop against a file table and prove that a slot attempt never changes another object.
[Stateful publication](verification/lean/ReplicaDiskSequence.lean) derives the final manifest file table from the extracted three- or five-slot publisher and connects it to folder recovery.
[Occupied file preservation](verification/lean/ReplicaOccupied.lean) proves the extracted publisher leaves pre-existing objects unchanged on every outcome.
[Source recovery after rejection](verification/lean/ReplicaSourceFiles.lean) derives source part occupancy and preserves the pinned version through failed publication.
[Joint source retention](verification/lean/ReplicaSourceUnion.lean) protects both manifest and parts through a later rejected publication using one restart fault budget.

[Prior-generation reads](verification/lean/ReplicaPrevious.lean) preserve part observations under later writes that protect occupied source IDs.

[Two-publication recovery](verification/lean/ReplicaJoint.lean) derives the pinned source read after rejection from the original part writes and protected prefix.

[Two directory cuts](verification/lean/ReplicaTwoCuts.lean) connect generation selection to the pinned recovery proof after a hidden successor.

[Bounded slot reads](verification/lean/ReplicaSlotIO.lean) derive the pinned restart rows from completed chunk reads and missing observations.

[Replica part handles](verification/lean/ReplicaHandle.lean) keep metadata and reads on the same file across later pathname changes.

[Unix part directory pinning](verification/lean/ReplicaPinnedDir.lean) keeps all part opens relative to one directory during decode.

[Frame sizes at restart](verification/lean/ReplicaFrameIO.lean) follow from the staged writes and manifest descriptors.

[Shared directory recovery](verification/lean/ReplicaSameDir.lean) keeps Unix manifest and part reads under one directory handle and holds manifest files through size voting.

[Relative hard-link sources](verification/lean/ReplicaRelativeLink.lean) reuse Unix parts from the same directory handle used to decode their generation.

[Staging handles](verification/lean/ReplicaStageHandle.lean) bind Unix slot creation, link destinations and directory sync to the same open directory.

[Linux publication](verification/lean/ReplicaNoReplace.lean) requires filesystem support for renameat2 with RENAME_NOREPLACE. A failed identity check after rename requires reopening the store.

[Uncertain publication](verification/lean/ReplicaUnknown.lean) preserves the last acknowledgement for either permitted recovery branch, subject to directory and media evidence.

[Recovery from observed names](verification/lean/ReplicaUnknownScan.lean) derives the surviving branch and listing order relation from restart observations.

[Generation name parsing](verification/lean/ReplicaParse.lean) accepts exactly the canonical nonzero names in the byte model.

[Directory entry classification](verification/lean/ReplicaRawNames.lean) connects successful raw name scans to generation selection and CTL recovery.

[Streaming selection](verification/lean/ReplicaStream.lean) checks the restart winner against batch validation, including late malformed names.

[Scan errors](verification/lean/ReplicaScanEvents.lean) override an earlier candidate and stop generation selection.

[Extracted fallible selection](verification/lean/ReplicaTryNewest.lean) and [source consumption](verification/lean/ReplicaPulls.lean) connect the Rust restart loop to CTL and count pulls through the first error.

[Directory event production](verification/lean/ReplicaProducer.lean) derives the input trace of the extracted restart loop from raw entries and the seen-number set.

[Scan order independence](verification/lean/ReplicaPermutation.lean) covers both the selected generation and rejection of invalid listings.

[Lazy metadata](verification/lean/ReplicaMetadata.lean) requires file type evidence only for entries outside the lock and staging namespace.

[Extracted directory policy](verification/lean/ReplicaDirectoryStep.lean) and the [seen-set contract](verification/lean/ReplicaSeen.lean) connect width and duplicate checks to restart selection.

[Ordered-set witness](verification/lean/ReplicaSeenTree.lean) instantiates the restart selection proof with a concrete Lean tree.

[Checked generation numbers](verification/lean/ReplicaDecimal.lean) and [canonical name validation](verification/lean/ReplicaDecimalGate.lean) connect the extracted decimal fold to restart selection.

[Generation byte offsets](verification/lean/ReplicaNameOffsets.lean) verifies the checked digit range and its actual length for every input buffer.

[Restart suffix slicing](verification/lean/ReplicaLayoutSlices.lean) covers truncated names and all replication layouts.

[Strict UTF-8 classification](verification/lean/ReplicaNameUTF8.lean) proves accepted generation names are ASCII and models invalid encoding as a directory error.

[Generation formatter](verification/lean/ReplicaFormat.lean) proves the extracted decimal step, fixed-width rendering model and nonzero restart round trip.

The rendered name fits in 28 bytes. The checked slice parser recovers every nonzero generation without a separate buffer-size assumption.

[Generation strings](verification/lean/ReplicaString.lean) round-trip through strict decoding and distinguish every nonzero generation, policy and unit.

[Digit cursor](verification/lean/ReplicaDigitCursor.lean) proves twenty writes exhaust any u64 and preserve the generated name.

[Rendered restart scans](verification/lean/ReplicaRenderedScan.lean) derive classification for any listing order of generated directories, locks and UTF-8 staging names.

[Atomic listing cut](verification/lean/ReplicaListingCut.lean) links old entries and an optional published name to restart selection under arbitrary enumeration order.

[Live listing](verification/lean/ReplicaLiveListing.lean) derives distinct generation names and separation from lock and staging entries.

[Generation allocation](verification/lean/ReplicaNextGeneration.lean) proves successor freshness and rejection at the u64 limit.

[Generation cache](verification/lean/ReplicaCache.lean) tracks publication, failed retirement, uncertain outcomes and reopen across repeated operations.

[Publication barriers](verification/lean/ReplicaCacheBarrier.lean) connect cache changes to the extracted publication protocol, including failed cleanup.

[Publication error tracking](verification/lean/ReplicaBarrierError.lean) identifies the failing operation and distinguishes cleanup failure from uncertain publication.

[Unix staging cleanup](verification/lean/ReplicaStageCleanup.lean) verifies the normal-return guard and partial unlink model with stable directory identity.

[Explicit staging cleanup](verification/lean/ReplicaExplicitCleanup.lean) avoids destructor deletion on unwind after staging setup. Failed pinning and interrupted attempts can leave private directories. Use an exclusively controlled root.

[Leftover staging entries](verification/lean/ReplicaLeftovers.lean) preserve restart selection and successor allocation in any listing order.

[Linux rejected-stage cleanup](verification/lean/ReplicaPinnedCleanup.lean) unlinks children through the pinned directory without recursion. The final empty-directory removal still requires exclusive control of the name.

[Final directory removal](verification/lean/ReplicaFinalDetach.lean) models the remaining race and limits the preservation claim to file contents and child mappings.

[Linux generation retirement](verification/lean/ReplicaRetirement.lean) pins the old directory before publication and refuses to sweep the new generation. Cleanup may leave stale data.

[Retirement and restart](verification/lean/ReplicaRetireScan.lean) connects the published cache to the extracted directory scan even with incomplete cleanup.

[Local recovery evidence](verification/lean/ReplicaLocalEvidence.lean) survives changes to other generation directories during retirement.

[Recovery after retirement](verification/lean/ReplicaRetireRecovery.lean) links the restart scan to manifest voting, full decoding and CTL safety for log and differential layouts.

[Manifest observations](verification/lean/ReplicaManifestRows.lean) derive healthy row sizes and contents from inode observations and verify bounded reads against them.

[Disk-backed manifest rows](verification/lean/ReplicaDiskRows.lean) derive healthy read witnesses from accepted slot writes in the stable-inode model.

[Disk callback consistency](verification/lean/ReplicaDiskCallbacks.lean) derives cache and error outcomes from the same modelled disk publication.

[Published disk recovery](verification/lean/ReplicaPublishedDiskCTL.lean) derives callback state, manifest observations and CTL recovery from one successful disk publication for log and differential layouts.

[Uncertain disk callbacks](verification/lean/ReplicaUncertainCallbacks.lean) derive a blocked handle and identify the failed parent barrier after successful rename.

[Uncertain disk recovery](verification/lean/ReplicaUncertainDiskCTL.lean) follows one uncertain publication through both post-crash outcomes for log and differential replication.

[Exact restart choice](verification/lean/ReplicaRestartChoice.lean) identifies the recovered generation as the cached predecessor or the fresh successor.

[Initial creation](verification/lean/ReplicaFirstCreate.lean) admits retries only after a successful scan with no generation. Unix process-exit tests cover four layouts and both copy counts.

[Initial publication barriers](verification/lean/ReplicaFirstBarrier.lean) relate rename and sync results to retry policy under an explicit restart listing contract.

[Initial crash prefixes](verification/lean/ReplicaFirstPrefix.lean) connect private partial writes and atomic directory visibility to complete generation-one slot bytes.

[Fresh retry slots](verification/lean/ReplicaFreshRetry.lean) exclude every occupied slot from subsequent accepted manifest writes.

[First-generation vote](verification/lean/ReplicaFirstVote.lean) proves size voting, payload voting and envelope opening from a visible crash prefix without a completed return.

[Local vote budget](verification/lean/ReplicaLocalVote.lean) counts only damaged slots in the selected generation. Unrelated inode contents need no stability assumption.

[Delayed writes](verification/lean/ReplicaLateWrites.lean) to retained old identities leave fresh retry slots unchanged across repeated failed attempts.

[Reused names](verification/lean/ReplicaObjectReuse.lean) distinguish writes through a held Unix file from writes to a replacement under the same name within one live namespace.

[Directory rollback](verification/lean/ReplicaBindingCrash.lean) allows recovery of intermediate bindings since the last directory sync. Unrelated edits cannot redirect a protected slot.

[Stage sync](verification/lean/ReplicaStageHistory.lean) connects the extracted publication callbacks to directory recovery and first-generation voting.

[Joint crash history](verification/lean/ReplicaParentHistory.lean) tracks stage sync, rename and parent sync in one extracted publication run.

[Disk publication to recovery](verification/lean/ReplicaDiskHistory.lean) derives the crash phase and both directory histories for published and uncertain first creations.

[Rejected creation](verification/lean/ReplicaRejectedHistory.lean) permits retry after private slot failures, including exclusive-create conflicts.

[Retry traces](verification/lean/ReplicaRetryTrace.lean) allow delayed writes from any occupied object seen between failed attempts and unlinks.

[Interleaved completions](verification/lean/ReplicaRetryTrace.lean) preserve occupied names and the next slot's success flag for a fixed I/O script.

[Publication replay](verification/lean/ReplicaRetryOutcome.lean) proves that changing occupied bytes alone preserves the publication outcome under the same I/O script.

[First restart](verification/lean/ReplicaBootChoice.lean) separates a retryable empty namespace from a visible first generation with a verified envelope.

[Repeated first creation](verification/lean/ReplicaBootEpoch.lean) proves that every earlier restart permitted another attempt and only the last can expose a generation.

[Private directory changes](verification/lean/ReplicaPrivateRetry.lean) preserve the retry decision even after repeated cleanup and reordered enumeration.

[Damaged boot media](verification/lean/ReplicaBootMedia.lean) models one faulty slot out of three or two out of five with arbitrary bad rows.

[Boot alternatives](verification/lean/ReplicaBootAlternatives.lean) construct both restart choices for one uncertain run and a visible vote for a synced run.

[Scripted recovery](verification/lean/ReplicaBootRun.lean) builds publication runs for both replica widths from successful slot scripts and the capacity check.

[Write events](verification/lean/ReplicaBootEvents.lean) construct a successful slot script from one full write per nonempty segment, preserving events for following segments.

[Short-write recovery](verification/lean/ReplicaBootPartitions.lean) allows distinct positive write sizes and finite interruptions for every slot and segment.

[Failed writes](verification/lean/ReplicaBootFailure.lean) exhibit the exact private prefix left by a zero-byte write or I/O error during the first slot's payload.

[Interrupted prefixes](verification/lean/ReplicaChunkFailure.lean) identify the exact bytes left by errors or zero progress in the header, payload or trailer.

[Failure at any slot](verification/lean/ReplicaAnyFailure.lean) stops publication at the first failed slot and leaves later addresses untouched.

[Slot sync failure](verification/lean/ReplicaSyncFailure.lean) rejects publication even if every byte through the failing slot was written.

[Fresh slot ranges](verification/lean/ReplicaFreshStageRun.lean) allow publication on a nonempty disk. Only the destination slots must be free.

[Retry with leftover bytes](verification/lean/ReplicaRetainedRetry.lean) allows a different replica width on retry and protects old private slots.

[Rejected rescan](verification/lean/ReplicaRejectedRescan.lean) uses only the parent binding. Unix tests inject failure at every slot sync and retry after process exit before cleanup.

[Whole boot reader](verification/lean/ReplicaWholeBoot.lean) composes generation selection, size voting, exact reads, majority selection and envelope opening into one result.

[First-generation CTL](verification/lean/ReplicaWholeBootCTL.lean) connects visible whole-replica bytes to the recovered version and generation-one cache.

[Observed restart](verification/lean/ReplicaObservedBootCTL.lean) separates absent and visible first generations and covers a successful whole retry after a failed slot sync.

[Second generation](verification/lean/ReplicaSecondBoot.lean) derives generation two and the inherited replica width from the first Whole open, with a selectable next layout.

[Reopening after publication](verification/lean/ReplicaReopenCut.lean) blocks the uncertain handle. A fresh scan advances to generation three or retries generation two.

[Publication isolation](verification/lean/ReplicaPublicationFrame.lean) preserves every previously occupied slot across all publication outcomes, including early rejection.

[Second-generation fallback](verification/lean/ReplicaSecondFallback.lean) derives the selected head from a recovered parent entry. If the new name is absent, reopening returns the first payload.

[Changing faults](verification/lean/ReplicaChangingFaults.lean) allow different damaged copies during planning and fallback within each read's majority budget.

[Whole-to-Whole recovery](verification/lean/ReplicaWholeSwitch.lean) connects both generation choices to the CTL guarantee, allowing different faults on restart.

[Whole publication planning](verification/lean/ReplicaWholePlan.lean) derives the next generation and canonical header at any current generation, and stops at the u64 limit.

[Whole-head preservation](verification/lean/ReplicaWholeStep.lean) keeps the recovered generation readable for another update, including fallback after rejection.

[Whole-step CTL](verification/lean/ReplicaWholeStepCTL.lean) covers any generation. A recovered head retains its number or advances by exactly one.

[Whole traces](verification/lean/ReplicaWholeTrace.lean) count exactly the surviving publications across any finite series of updates and recoveries. At the u64 limit only a blocked step is possible.

[Checked traces](verification/lean/ReplicaCheckedTrace.lean) construct actual read inputs after any finite capacity-checked trace, including one faulty slot of three or two of five.

[Repeated CTL recovery](verification/lean/ReplicaWholeTraceCTL.lean) checks each round's concrete read and proves the final recovered revision is at least the initial revision.

[Publication paths](verification/lean/ReplicaPhasePath.lean) derive the acknowledgement and legal restart path for each outcome from a pinned window.

[Linked recovery](verification/lean/ReplicaLinkedHistory.lean) reconstructs each CTL history from one start and successive pins. The final read needs no future pin.

[Codec continuity](verification/lean/ReplicaCodecCarry.lean) carries decoded metadata across restarts and proves the exact generation of the recovered body.

[Selected payload](verification/lean/ReplicaSelectedCodec.lean) proves recovery of the old head without decoding the attempted update whenever the recorded parent retains the source.

[Repeated selected reads](verification/lean/ReplicaSelectedTrace.lean) preserve the initial revision floor and exact generation across checked rounds, including generation exhaustion.

[Encoded histories](verification/lean/ReplicaEncodedTrace.lean) derive recovery from successful writes under a shared application codec round-trip law.

[Parent images](verification/lean/ReplicaParentImages.lean) compares both recoveries after one uncertain publication on the same slot bytes.

[Parent barrier](verification/lean/ReplicaParentBarrier.lean) characterizes when both recovery images are possible. Tests inject parent verification and sync failures.

[Rename recovery](verification/lean/ReplicaRenameError.lean) treats a rename syscall error as SaveOutcomeUnknown. Reopen and inspect the generation before retrying. A private staging directory may remain if the rename did not take effect.

[Extracted publication latch](verification/lean/ReplicaLatchedDisk.lean) connects the Rust error state to both CTL recovery images. A lost rename reply blocks further device calls.

[All publication outcomes](verification/lean/ReplicaReplyProjection.lean) connects the extracted latch to CTL reads for rejection, uncertainty and success.

[Publication totality](verification/lean/ReplicaTotalPublish.lean) derives a seal and a publication result for every modeled slot attempt after successful planning, including failed writes.

[Planning through recovery](verification/lean/ReplicaPlannedRead.lean) derives the next whole-replica plan from a modeled read and keeps the old head readable when generation numbers run out.

[Directory walks](verification/lean/ReplicaDirectoryWalk.lean) connect complete enumeration to generation selection and CTL reads. A reported error after any prefix rejects the scan.

[Repeated opens](verification/lean/ReplicaRootSync.lean) cover interrupted scans and failed directory syncs before the next write. Stability of a specific parent depends on an effective durability barrier.

[Acquisition errors](verification/lean/ReplicaAcquireProbe.lean) prevent a failed metadata lookup from permitting creation or selecting a partial scan winner. A retry alone does not establish durability.

[Linux recovery scan](verification/lean/ReplicaPinnedScan.lean) lists and checks entries relative to the synced directory. Acquisition rejects a detected root or lock replacement.

[Held replica root](verification/lean/ReplicaHeldRoot.lean) keeps the Linux directory handle across reads and publication. A detected root or lock mismatch stops the operation.

[Private stage allocation](verification/lean/ReplicaStageAt.lean) uses the held Linux directory for creation. Existing names are skipped and 32 collisions return an error.

[Stage validation](verification/lean/ReplicaStageGate.lean) requires an empty Linux staging directory on the same device, owned by the effective user with 0700 permission bits. Filesystems that cannot represent these permissions may reject publication.

[Extracted stage checks](verification/lean/ReplicaStatBridge.lean) connect the Linux device, inode, permission and navigation-entry predicates to the recovery proof.

[Stage lookup](verification/lean/ReplicaStageLookup.lean) derives missing manifest slots from complete stage enumeration and rejects iterator errors.

[Identity checks](verification/lean/ReplicaIdentityChecks.lean) connect root and lock checks to CTL recovery and show that a permitted retirement preserves the active directory.

[Partial retirement](verification/lean/ReplicaSweepLoop.lean) covers scan errors, failed unlinks with either effect and a final name recheck before directory removal.

[Stage cleanup](verification/lean/ReplicaFinishLoop.lean) derives the cleanup frame from publication outcomes and preserves both recovery options after an uncertain result.

[Rejected first publication](verification/lean/ReplicaRejectLoop.lean) leaves creation eligible even if an unsynced private directory reappears after cleanup.

[Stage allocation](verification/lean/ReplicaStageRetry.lean) selects the first free name in up to 32 attempts. A private directory left by failed validation does not change recovery selection.

[Stage identity and CTL](verification/lean/ReplicaBoundPin.lean) connects successful acquisition to the extracted validation checks and proves the write target differs from the current generation.

[Manifest slot lookup](verification/lean/ReplicaManifestNames.lean) recovers ordered voting rows from shuffled numbered files with missing slots and unrelated longer names.

[Decimal slot names](verification/lean/ReplicaDecimalSlots.lean) connects direct decimal lookup to recovery for both replica widths and proves part files cannot shadow manifest names.

[Part keys](verification/lean/ReplicaPartKeys.lean) uniquely identify arbitrary part numbers and slots 0–4. Lookup is independent of file order and detects absent keys.

[Named part reads](verification/lean/ReplicaNamedRead.lean) check reported and returned lengths independently and preserve voting width even when a slot fails.

[Per-part fault budgets](verification/lean/ReplicaNamedBudget.lean) derive the vote bound from successful writes and stable responses outside a minority of faulty slots.

[Named replay](verification/lean/ReplicaNamedChain.lean) proves that reading all parts from one directory recovers the current bytes of a valid log or differential timeline.

[Writer to named media](verification/lean/ReplicaNamedWriter.lean) derives the timeline and ordered frame witnesses from the writer and successful slot loops.

[Full manifest replay](verification/lean/ReplicaNamedFull.lean) loads voted descriptors and reads named parts independently of the placeholder slot data in those descriptors.

[Inode-backed part reads](verification/lean/ReplicaNamedInode.lean) derive retention from successful writes, healthy inode placement and a separate fault budget for each part.

[Interrupted staging](verification/lean/ReplicaNamedPrefix.lean) preserves the selected prior generation’s part data through every private staging prefix.

[Restart before publication](verification/lean/ReplicaNamedScan.lean) connects the scanned winner to the generation-bound manifest vote and named part reconstruction.

[Publication cuts and CTL](verification/lean/ReplicaNamedCut.lean) selects the old or new generation at each modeled cut and connects the winning named read to the recovery invariant.

[Folder selection](verification/lean/ReplicaFolderScan.lean) proves that a complete scan opens the winning folder from the same directory image, even after retirement.

[Folder-backed recovery](verification/lean/ReplicaFolderIO.lean) uses the selected folder for both manifest voting and part lookup under a local fault bound.

[Part placement](verification/lean/ReplicaBlockNames.lean) derives every in-range inode binding and the installed frame sequence from the ordered staging steps.

[Ordered writes through CTL](verification/lean/ReplicaBlockCTL.lean) derives successful edit writes, placement and the next private run’s protected IDs from one part trace.

[Named prior image](verification/lean/ReplicaNamedPrior.lean) reconstructs headers, blocks and current bytes from a single voted manifest for the next log or differential update.

[Next update](verification/lean/ReplicaNamedAdvance.lean) derives the next writer and edit origins from the recovered prior and proves guarded emission for successful ordered part steps.

[Repeated named updates](verification/lean/ReplicaNamedRounds.lean) proves by induction that full recovery and the next update’s prior image agree after every successful round.

[Repeated publication crashes](verification/lean/ReplicaNamedCrash.lean) keep the selected generation at or above the last acknowledged generation and preserve full and prior-image reads.

[Hidden staging](verification/lean/ReplicaHiddenRound.lean) preserves the active folder’s responses through partial private writes and reopens the same round after private name changes.

[Changing part faults](verification/lean/ReplicaRoundMask.lean) rebuilds the visible generation’s recovery witness for any new per-part minority of faulty inode positions.

[Interrupted updates with changing faults](verification/lean/ReplicaHiddenMask.lean) preserve generation selection and both reads as bounded part faults move between restarts.

[Manifest revoting](verification/lean/ReplicaRevote.lean) preserves crash history when replacing a vote for the same plan and commutes with part fault observation.

[Shared fault observations](verification/lean/ReplicaSharedMask.lean) derives a fresh manifest vote and part reads from the same inode image and fault set.

[Manifest isolation](verification/lean/ReplicaManifestFrame.lean) proves that writes within the allocated manifest range cannot change any referenced part response.

[Visible manifest writes](verification/lean/ReplicaPutSource.lean) derive the stored manifest responses and crash history from one publication run and the part allocation trace.

[Manifest vote](verification/lean/ReplicaSharedMask.lean) derives a read from sealed writes before a round is supplied.

[Bootstrap](verification/lean/ReplicaBootstrap.lean) constructs a visible successor and its vote from one publication.

The [visible restart proof](verification/lean/ReplicaBootstrap.lean) derives the prior image and generation growth from history and verifies the complete byte read above or at the acknowledged floor.

[Edit generation](verification/lean/ReplicaBootstrap.lean) derives the unique staged edits from the recovered prior and new bytes.

[Trailer generation](verification/lean/ReplicaBootstrap.lean) binds publication and disk output to the same four checksum bytes.

[Header generation](verification/lean/ReplicaBootstrap.lean) derives the exact publication prefix from the generation.

[Publication capacity](verification/lean/ReplicaBootstrap.lean) follows from the extracted envelope check on the visible path.

[All publication outcomes](verification/lean/ReplicaAllCuts.lean) cover rejection, uncertainty and publication with a full read after restart.

[Generation allocation](verification/lean/ReplicaAllCuts.lean) includes exhaustion and the guard requiring reopen after an uncertain publication.

[Linked slot loads](verification/lean/ReplicaComputedLoads.lean) derive staged reads from old file bytes and I/O outcomes.

[Recovery with computed loads](verification/lean/ReplicaComputedLoads.lean) covers visible and hidden publication outcomes for a fixed placement.

[Emission and recovery](verification/lean/ReplicaEmitGate.lean) derive ordered part writes from the publication gate.

[Global fault bound](verification/lean/ReplicaGlobalCuts.lean) derives each local minority check from a single sufficient bound.

[Manifest assembly](verification/lean/ReplicaEmittedPlan.lean) checks every descriptor field and the successful prefix on failure.

[Codec and recovery](verification/lean/ReplicaCodecCuts.lean) connect the emitted plan to publication and reject failed emission or encoding.

[Restart CTL](verification/lean/ReplicaReopenedCTL.lean) checks version and byte consistency across repeated reopen boundaries.

[Publication to CTL](verification/lean/ReplicaCodecCTL.lean) connects each callback result to a reachable restart and composes finite recovery traces.

[Request outcomes](verification/lean/ReplicaDriver.lean) include generation exhaustion and prove uniqueness of the observable callback result.

[Finite request sequences](verification/lean/ReplicaProgram.lean) yield a matching recovery log with CTL guarantees at every prefix.

[Physical backing](verification/lean/ReplicaBootstrap.lean) preserves old inode bytes below the allocation floor and includes the new manifest.

[Disk handoff](verification/lean/ReplicaCarry.lean) preserves the prior image on the successor disk before retirement.

[Backed publication](verification/lean/ReplicaPhysicalStep.lean) connects the callback outcome and protected disk image to the same CTL step.

[Repeated disk handoffs](verification/lean/ReplicaDiskProgram.lean) compose protected byte ranges and CTL safety across finite state-dependent requests.

[Inode footprint](verification/lean/ReplicaCarry.lean) protects referenced part and manifest IDs while permitting unrelated changes.

[Guarded reuse](verification/lean/ReplicaRecycle.lean) preserves retained images after any prefix of modeled inode changes.

[Retirement eligibility](verification/lean/ReplicaRelease.lean) checks the detached identity and the recovered generation list.

[Retirement and reuse](verification/lean/ReplicaPinCut.lean) retain shared IDs and connect guarded reuse to repeated recovery CTL.

[Retained images](verification/lean/ReplicaInventory.lean) carry their disk agreement across publication and guarded reuse.

[Repeated publication and reuse](verification/lean/ReplicaBatch.lean) carry protected images through arbitrary finite schedules of updates and cleanup cuts.

[Delayed release](verification/lean/ReplicaLedger.lean) distinguishes pending retirement from external readers and protects shared inode IDs.

[Ledger cycles](verification/lean/ReplicaLedgerRun.lean) preserve reader bytes during repeated publication, delayed release and guarded reuse.

[Publication latch](verification/lean/ReplicaCacheLatch.lean) links lost rename replies to the failed handle state.

[Handle recovery](verification/lean/ReplicaLatchRead.lean) connects uncertain publication, blocked handle access and the full read after reopen.

[Exact latch state](verification/lean/ReplicaExactLatch.lean) distinguishes lost rename, parent sync failure and retirement failure.

[Raw publisher recovery](verification/lean/ReplicaRawCTL.lean) covers every extracted latch return, including successful publication with failed cleanup.

[Universal read safety](verification/lean/ReplicaUniversal.lean) covers every matching finite observation trace, including intermediate restarts.

[Every ledger run](verification/lean/ReplicaAllLedger.lean) checks reader agreement and CTL safety at intermediate states and bounds backlog growth at each prefix.

[Publication error location](verification/lean/ReplicaTaggedLatch.lean) distinguishes the attempted operation from the projected failure barrier.

[Error traces](verification/lean/ReplicaTaggedTrace.lean) relate every lowered ledger step to the failing operation, handle state and reader safety.

[Replica handle verification](verification/lean/ReplicaHandleAdapter.lean) covers reply classification, blocking after an uncertain publication and recovery reads. It assumes direct recognition of the uncertainty marker.

[Handle traces](verification/lean/ReplicaHandleTrace.lean) check reuse decisions for every publication across finite reopen schedules, including generation exhaustion as a separate case.

[Blocked retries](verification/lean/ReplicaBlockedRetry.lean) supersedes the marker recognition assumption. Explicit barrier tags control reuse. Reopen after an uncertain publication before reading, writing or repairing.

[Typed failure decoding](verification/lean/ReplicaDecodedFailure.lean) proves that the Rust decoder preserves each error payload and classifies it independently of its contents.

[Publication barriers](verification/lean/ReplicaBarrierAdapter.lean) connect the extracted decoder at every publication step to the recovery trace.

[Failure sites](verification/lean/ReplicaFailureSite.lean) distinguish preflight rejection from uncertain rename or parent errors. Failed retirement leaves the new version committed.

[Publication paths](verification/lean/ReplicaCallPath.lean) show that parent synchronization is skipped after preflight rejection or an unacknowledged rename.

[Crash path reads](verification/lean/ReplicaPathImage.lean) distinguish a rename that never took effect from a lost reply after rename and check the recovered bytes after reuse.

[Paired recovery images](verification/lean/ReplicaPairedImages.lean) establish why the same uncertain response requires reopening even when the old and new versions differ.

[Generation selection](verification/lean/ReplicaImageGeneration.lean) distinguishes old and new generations even when they store identical bytes.

[Successor listings](verification/lean/ReplicaImageListing.lean) show that every permutation of the modeled complete directory selects the same generation.

[Interrupted listings](verification/lean/ReplicaListingError.lean) show that a reported enumeration error discards the partial winner. A fresh complete scan selects its own latest generation.

[Silent early EOF](verification/lean/ReplicaSilentEOF.lean) can hide the latest generation. A successful but truncated scan cannot distinguish a missing newer entry from its absence on disk.

### Rejecting stale generations

Use `ReplicatedBytes::open_at_least(path, minimum)?` with a positive generation previously saved independently for this same store. A selected older generation yields `InvalidData` with a `StaleGeneration` cause before reading payloads. An empty scan fails too. Ordinary `open` uses generation one. A stale minimum cannot detect rollback to or above it. [Proof and limits](verification/lean/ReplicaGenerationFloor.lean)

[Prior observations](verification/lean/ReplicaExecutionFloor.lean) prove that a generation observed earlier in the same execution remains a valid minimum for a later complete scan.

[Checked reopen](verification/lean/ReplicaOpenDecision.lean) verifies the extracted decision to reject missing or outdated generations and retain accepted layout metadata.

[Open and read](verification/lean/ReplicaOpenRead.lean) connects complete scans to recovered bytes and verifies that a failed payload read does not trigger fallback to an older generation in the model.

[Physical reopen](verification/lean/ReplicaPhysicalReopen.lean) checks the final modeled folder with a fresh manifest majority vote, including a minority of damaged manifest copies.

[Shared fault mask](verification/lean/ReplicaSplicedMask.lean) combines faults in the backed part observations and fresh manifest reads on one modeled disk.

[Fresh part faults](verification/lean/ReplicaRenewable.lean) cover new minority faults in both data and manifest copies on the constructed physical executions.

[Changing fault masks](verification/lean/ReplicaReobserve.lean) allow different replicas to be unreadable on successive reads, within the minority budget for each observation.

[Interleaved recovery](verification/lean/ReplicaInterleaved.lean) checks updates, reuse and changing read faults in any finite order while preserving pinned readers.

[Cumulative read faults](verification/lean/ReplicaCumulative.lean) require only a final minority bound per replica group when failed IDs accumulate on a fixed image.

[Persistent damage](verification/lean/ReplicaDamagedBytes.lean) models replaced or missing replica contents. Tests reopen after each corruption, truncation and removal of individual slots.

[Shared disk damage](verification/lean/ReplicaPinnedDamage.lean) checks pinned reads and current-generation recovery against the same changed bytes, with separate fault bounds for each image.

[Distinct inode bounds](verification/lean/ReplicaDistinctBudget.lean) count repeated edits to one inode once and cover that inode being shared by multiple protected generations.

[Mixed schedule damage](verification/lean/ReplicaMixedDamage.lean) checks the original pinned version and current generation at each state of a constructed update and observation schedule.

[Updates after damage](verification/lean/ReplicaVisibleDisk.lean) verify visible publication from damaged input. The Rust regression checks that a corrupt candidate is replaced before reuse.

[Update outcomes after damage](verification/lean/ReplicaDamagedStep.lean) cover visible and invisible publication, including uncertainty and exhausted generation numbers.

[Damage traces](verification/lean/ReplicaDamageTrace.lean) cover finite mixtures of bounded corruption and publication, with a recovery guarantee at each prefix.

[Byte replay](verification/lean/ReplicaDamageFrame.lean) identifies exactly which changes below the initial allocation ceiling can persist across generations.

[Pinned recovery](verification/lean/ReplicaLifetimePin.lean) covers the initial generation on the final modeled disk under a lifetime fault budget.

[Partial batches](verification/lean/ReplicaPinPrefixes.lean) use one lifetime bound for all prefix reads of a held generation.

[Manifest loss threshold](verification/lean/ReplicaPinThreshold.lean) gives explicit erasures defeating a held read at two of three or three of five copies.

[Exact tolerance](verification/lean/ReplicaPinMinimum.lean) proves a held read survives all changes to one distinct slot for three replicas or two for five on robust backing.

[Held intermediate generations](verification/lean/ReplicaHeldSuffix.lean) connect each logged generation to later reads and the final CTL guarantee.

[Scoped damage](verification/lean/ReplicaRowScope.lean) excludes unrelated addresses from the pinned-read budget.

[Recovery after repairs](verification/lean/ReplicaEndpointRepair.lean) counts only unresolved changes on the held generation’s footprint at a given observation.

[Interrupted repairs](verification/lean/ReplicaRepairCuts.lean) model known-good replacements and torn writes confined to previously damaged addresses.

[Repair source](verification/lean/ReplicaRepairSource.lean) connects the extracted majority index to an unchanged copy on a uniform replica row.

[Repair publication](verification/lean/ReplicaRepairPublish.lean) connects the recovered read to republication at the payload level. Rust repair creates a generation and does not patch live slots.

[Prior history gate](verification/lean/ReplicaPriorGate.lean) verifies the Rust decision to skip history during fresh publication and the single literal emission model for Log and Differential repair.

[Fresh staging](verification/lean/ReplicaFreshStage.lean) links Log and Differential literal emission to the new generation’s manifest and stage decision.

[Fresh generation reads](verification/lean/ReplicaFreshReady.lean) derive a readable initial Log or Differential image from literal staging and physical part placement.

[Fresh restart safety](verification/lean/ReplicaFreshCTL.lean) links visible fresh repair and hidden reboot outcomes to the prior CTL version floor.

[Fresh manifest vote](verification/lean/ReplicaFreshVote.lean) derives the repair vote and readable round from modeled slot writes and part placement.

[Physical repair recovery](verification/lean/ReplicaFreshRecovery.lean) derives the CTL floor from publication outcomes, staging and bounded damage.

[Repair from damaged storage](verification/lean/ReplicaDamagedRepair.lean) binds the recovered payload to fresh staging and handles exhausted generation numbers.

[Repair buffer bounds](verification/lean/ReplicaDamagedRepair.lean) follow from writer history for every recovered read.

[Repair acknowledgements](verification/lean/ReplicaRepairLedger.lean) distinguish the last successful client reply from a newer generation observed after an uncertain publication.

[Repair observations](verification/lean/ReplicaRepairUnique.lean) identify a unique public outcome for fixed callback inputs and recover the client ledger from successful replies alone.

[Repeated repair](verification/lean/ReplicaRepairSchedule.lean) constructs a restart sequence for every finite list of policies that can inspect the recovered world and earlier receipts.

[Repair disk image](verification/lean/ReplicaFreshVote.lean) ties a readable fresh generation to the resulting part and manifest bytes.

[Visible repair backing](verification/lean/ReplicaFreshRecovery.lean) reconstructs a reusable recovery state on the stored image after visible publication.

[Repeated repairs on carried storage](verification/lean/ReplicaRepairCarry.lean) preserve earlier protected bytes, held reads and client acknowledgement bounds.

[Damage between repairs](verification/lean/ReplicaRepairFaults.lean) combines bounded damage and repair on carried storage, keeping fault batches separate from client replies.

[Recovery at intermediate cuts](verification/lean/ReplicaRepairResolved.lean) checks the outstanding footprint damage at each selected cut, including partial fault batches.

[Update and repair receipts](verification/lean/ReplicaUpdateReceipt.lean) separate the visible payload from successful client acknowledgements.

[Unified recovery traces](verification/lean/ReplicaUnifiedTrace.lean) combine ordinary updates, fresh repairs and bounded damage on carried storage.

[Reopen after mixed traces](verification/lean/ReplicaUnifiedOpen.lean) connects the last acknowledged generation to the checked directory scan and payload read.

[Observed version floors](verification/lean/ReplicaUnifiedPrefix.lean) protect a generation witnessed at any completed command boundary, even when the client acknowledgement lags.

[Retry generation numbers](verification/lean/ReplicaGenerationReuse.lean) distinguish an unseen attempt from a generation already observed after restart.

[Private staging entries](verification/lean/ReplicaPrivateOpen.lean) can be added, removed and reordered without changing checked reopen after a mixed trace.

[Metadata probe failures](verification/lean/ReplicaProbeFailure.lean) stop checked reopen before any modeled payload read.

[Probe error precedence](verification/lean/ReplicaProbeCodes.lean) preserves the first observed metadata failure through the extracted scan.

[Lazy metadata scans](verification/lean/ReplicaLazyProbe.lean) count extracted loop iterations through the first failed probe.

[Raw directory iteration](verification/lean/ReplicaRawDirectory.lean) verifies navigation filtering and immediate propagation of directory errors in the modeled Linux scan.

[Directory name validation and recovery](verification/lean/ReplicaStrictDirectory.lean) covers valid listings and rejection of malformed UTF-8.

[Failed enumeration](verification/lean/ReplicaStrictDirectory.lean) prevents payload reads even when the listing is incomplete.

[Recovery and stale generation rejection](verification/lean/ReplicaRawSafety.lean) requires complete enumeration only for scans without reported probe errors.

[Raw recovery conditions](verification/lean/ReplicaRawSafety.lean) distinguish iterator, encoding and required metadata errors.

[Silent directory truncation](verification/lean/ReplicaStrictPrefix.lean) covers raw prefixes with a trusted minimum at or above the full winner.

[Unified recovery after silent EOF](verification/lean/ReplicaStrictPrefix.lean) returns the expected bytes or reads no payload under a head-matching saved floor and a faithfully extendible clean prefix.

[Head coverage](verification/lean/ReplicaHeadCoverage.lean) characterizes exact recovery with a potentially older saved floor.

[Raw head detection](verification/lean/ReplicaHeadCoverage.lean) uses the canonical directory name and its metadata result.

[Partial walks](verification/lean/ReplicaPartialWalk.lean) complete a directory proof using unseen rows without assuming future OS results.

[Interrupted walk recovery](verification/lean/ReplicaPartialWalk.lean) derives exact head coverage without assuming future successful directory reads.

[Partial walk safety](verification/lean/ReplicaWalkGap.lean) allows an older saved minimum when no observed generation can cause rollback or the head is present.

[Stale selection](verification/lean/ReplicaWalkGap.lean) gives necessary and sufficient conditions for accepting an older generation on an interrupted walk.

[Generation uncertainty](verification/lean/ReplicaFloorSlack.lean) bounds the difference between the saved floor and recovered generation from ordered model events.

[Boolean acknowledgement history](verification/lean/ReplicaFloorSlack.lean) bounds rollback distance without needing internal failure tags.

[Receipt intervals](verification/lean/ReplicaReceiptWindow.lean) verify a Rust kernel for tracking possible generations from ordered receipts.

[Interval recovery](verification/lean/ReplicaReceiptWindow.lean) verifies a conservative minimum for partial walks. The default open policy is unchanged.

### Reopening with trusted receipts

`ReplicatedBytes::open_with_receipts(path, 7, &[Some(8), None])` requires generation 9. Start with an independently verified exact checkpoint for this store. Persist one ordered entry per publication attempt, including repair and layout changes. Reserve `None` durably before attempting publication and replace it with the acknowledged generation on success. Serialize this bookkeeping and reopening with all writers. A missing attempt or the wrong checkpoint invalidates the guarantee. If the last attempt failed before advancing, reopening refuses generation 8. Investigate the trusted history before retrying. The library does not persist receipts for you.

[Lost confirmations](verification/lean/ReplicaTrustedOpen.lean) may leave reserved entries as None. Keep every reservation and allocate a new one for each retry.

[Unused reservations](verification/lean/ReplicaReservations.lean) can survive crashes before publication. Keep them as None even when this prevents reopening.

[Reservation protocol](verification/lean/ReplicaReservations.lean) proves the recovery invariant through reserve, publish, finish and repeated crashes.

[Joint runs](verification/lean/ReplicaJointRun.lean) derive receipt alignment from publication, reservation and crash transitions.

[Receipt file replacement](verification/lean/ReplicaReservationFile.lean) models interrupted byte writes and independent file and directory synchronization.

[Receipt save failures](verification/lean/ReplicaReservationFile.lean) cover both reservation and confirmation. A failed reservation must stop the publication attempt.

Use `receipt_codec::encode(&slots)` and `receipt_codec::decode(&bytes, max_slots)` for [versioned binary receipts](verification/lean/ReplicaReceiptCodec.lean). Store identity, initial generation and integrity protection remain separate.

[Receipt framing](verification/lean/ReplicaReceiptCodec.lean) rejects every truncated prefix. Complete but altered values can still be valid.

[Receipt file recovery](verification/lean/ReplicaWireRun.lean) connects binary encoding and repeated interrupted writes to the recovery theorem.

`ReplicatedBytes::open_with_receipt_bytes(path, initial, &bytes, max_slots)` [validates framing and the slot budget](verification/lean/ReplicaWireRun.lean) before accessing the store. The same trusted-history requirements apply.

[Verified receipt primitives](verification/lean/ReplicaWireScalar.lean) check tags, remaining bytes, capacity and little-endian arithmetic.

[Receipt decoding and replay](verification/lean/ReplicaWireLoop.lean) connects the extracted primitives to bounded decoding and recovery.

[Receipt decoder loop](verification/lean/ReplicaWireCursor.lean) verifies the extracted body loop with a fallible output cursor.

[Decoder dispatch](verification/lean/ReplicaCursorRecovery.lean) rules out replay on truncation, allocation failure or an insufficient slot budget in the model.

[Receipt input verification](verification/lean/ReplicaWireInput.lean) covers header rejection, tag consumption and little-endian word reads.

[Slice-based receipt recovery](verification/lean/ReplicaSliceRecovery.lean) verifies that every continuing decoder step consumes bytes and reduces the slot budget.

[Receipt output verification](verification/lean/ReplicaVecOutput.lean) relates vector append order and slot limits to the extracted decoder.

[Vector decoding and recovery](verification/lean/ReplicaVecRecovery.lean) proves exact head reads for valid runs whose last decoded slot is acknowledged, given successful allocation, sufficient budget and a clean listing containing the head.

The receipt decoder uses extracted Rust helpers for appending slots and releasing completed output. Rejection never exposes a partial vector.

The extracted decoder helper consumes the actual `try_reserve` result. It forwards the original error without adding a slot on failure. Allocator internals remain outside the proof.

For valid file histories, the allocation failure proof now locates a rejected slot in the encoded input strictly within the slot budget.

The recovery proof identifies the first rejected slot. Successful recovery needs reservations only along the actual input path.

[Receipt encoding](verification/lean/ReplicaWireEncoder.lean) verifies the Rust slot loop, little-endian words, header and terminator. The round trip requires a representable output length, sufficient decoding budget and successful allocations.

The encodedOpenCTL theorem connects the exact byte vector produced for a recovered history to the reopen and recovery guarantees.

A truncated receipt file yields no slots. Reopening stops before payload lookup, including when a generation contains a byte equal to the terminator.

[Receipt transfers](verification/lean/ReplicaWireTransfer.lean) connect short writes to decoder rejection. A failed flush retains the previous file even if all bytes were transferred.

Single-buffer publication preserves the receipt model’s acknowledgement and recovered bytes, including an unacknowledged rename that survives a crash.

The receipt cycle derives both acknowledgements from write events and crash cuts. Without a reservation acknowledgement the data state and update log stay unchanged.

[Receipt commands](verification/lean/ReplicaReceiptCommand.lean) derive write and repair steps after reservation and preserve the receipt history across modeled faults.

Starting with the empty receipt stream, every finite command sequence admits a modeled execution. The reopen guarantee holds at every command boundary of each such execution.

Use `receipt_codec::encode_bounded(&slots, max_bytes)` to reject oversized receipts before output allocation. The effective limit is the smaller of your budget and `isize::MAX`. The three framing bytes count toward the limit. An unconfirmed slot costs one byte and a confirmed slot costs nine. The function returns `None` on size rejection. It does not handle allocator exhaustion.

[Budgeted receipt commands](verification/lean/ReplicaBudgetCommand.lean) model independent byte limits for reservation and completion. Refusing completion leaves the pending receipt in place.

Each command boundary keeps its original budgets in the recovery proof. A refused reservation leaves both store and receipt file unchanged.

[Receipt replay](verification/lean/ReplicaReceiptReplayLoop.lean) verifies the validation loop used by `open_with_receipts`. A zero checkpoint or inconsistent generation is rejected before store access. The initial generation and receipt history must still be trusted.
