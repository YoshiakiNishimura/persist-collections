# Durable ordered-map trial

Compare pc with pc-pin to measure the effect of a pinned file and positional reads. Compare pc-pin with pc-fast for branch caching. Compare pc with pc-fast for batched updates.

## Measurements

Medians of three separate release processes per configuration on WSL Linux storage under the home directory, Intel i7-1355U, 15 GiB RAM, Rust 1.102.0-nightly. [Raw measurements](results.csv) include exact byte counts and peak resident memory. Times are milliseconds. Disk is the total logical file length after updates and close. MiB uses 1,048,576 bytes.

| Store | Rows | Load | 10k reads | 10k updates | Reopen + get | Disk MiB | Peak RSS MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| pc-row | 10,000 | 81.813 | 41.095 | 96.910 | 0.044 | 5.16 | 3.30 |
| pc | 10,000 | 5.461 | 36.277 | 80.923 | 0.040 | 2.90 | 3.34 |
| pc | 1,000,000 | 85.301 | 47.046 | 108.784 | 0.045 | 13.49 | 4.20 |
| pc | 10,000,000 | 828.293 | 65.106 | 146.858 | 0.045 | 94.70 | 13.32 |
| pc-pin | 10,000 | 4.819 | 12.774 | 76.608 | 0.058 | 2.90 | 3.50 |
| pc-pin | 1,000,000 | 89.226 | 23.673 | 111.474 | 0.053 | 13.49 | 4.08 |
| pc-pin | 10,000,000 | 826.176 | 31.271 | 143.363 | 0.054 | 94.70 | 13.36 |
| pc-fast | 10,000 | 5.748 | 5.058 | 9.042 | 0.085 | 0.11 | 3.59 |
| pc-fast | 1,000,000 | 88.157 | 11.530 | 34.159 | 0.048 | 9.35 | 4.79 |
| pc-fast | 10,000,000 | 815.560 | 21.440 | 61.118 | 0.045 | 90.36 | 13.34 |
| sqlite | 10,000 | 7.309 | 2.533 | 7.728 | 0.169 | 0.11 | 5.01 |
| sqlite | 1,000,000 | 268.633 | 15.017 | 76.217 | 0.131 | 12.21 | 6.86 |
| sqlite | 10,000,000 | 2841.321 | 14.544 | 248.549 | 0.127 | 131.91 | 6.90 |
| redb | 10,000 | 7.619 | 1.558 | 7.144 | 0.513 | 0.54 | 4.39 |
| redb | 1,000,000 | 384.663 | 6.846 | 48.104 | 0.604 | 34.00 | 37.12 |
| redb | 10,000,000 | 4107.942 | 10.808 | 102.239 | 1.135 | 272.00 | 211.72 |

Each process uses a new temporary directory. The keys run from zero up to the row count minus one. Values are 31 times the key plus seven. One durable batch loads the data. A deterministic stride of 7,919 selects ten thousand distinct keys. Reads verify the expected values. A second durable batch increments these values. After reopening, the program verifies every updated key. The timer for reopen includes the first lookup and excludes the remaining verification. OS caches are warm. This measures clean restart, not recovery time after a crash.

- **pc** uses `DurableBPlusTree<u64, u64, Postcard>` with `load_sorted` and then `publish`. **pc-row** uses ordinary `publish` for both batches at ten thousand rows. Its intermediate pages increase disk usage. Neither case compacts.
- **pc-pin** opens one MVCC view with caching disabled and updates with publish. **pc-fast** caches up to 4096 branch pages and 4 MiB encoded during that view. It uses begin_write and commit to merge sorted edits in one traversal. Timings include view creation and staging.
- **sqlite** uses bundled SQLite 3.54.1 through rusqlite 0.43, DELETE journaling, FULL synchronization, an integer primary key, prepared statements and a single read transaction.
- **redb** uses 5.0.1 with immediate durability, a u64 table and a single read transaction.
- Database handles and SQL or redb tables are created before timing. The first pc publication also creates the anchor and page file. The pc bulk builder takes advantage of sorted input. SQLite and redb receive the same ordered pairs through their normal APIs. Peak RSS includes caches, mapped pages and verification. These timings do not predict performance on random inserts, large values or other machines.

## Reproduction on Linux

Run from the repository root. Pick a directory on the filesystem being evaluated. The comparison dependencies are isolated from the library crate.

```sh
export TMPDIR="$(mktemp -d "$HOME/pc-trial.XXXXXX")"
cargo build --locked --release --manifest-path tools/bench/Cargo.toml
tools/bench/target/release/lab run sizes
cargo test --locked --test durable_load --example inventory
cargo build --locked --release --example inventory
cargo run --locked --release --manifest-path tools/bench/Cargo.toml --bin lab -- run soak 10000
rmdir "$TMPDIR"
```

Repeat the benchmark three times to compute the medians above. The inventory example stores both balances and an idempotency record in a single publication. Each process reopens the file. The test limits file growth to five extra bytes for one update and checks recovery. Next it races 100 moves against process termination. It checks the old or new balances, retries each request ID and verifies a single effect. The final loop completes 10,000 further moves. In the recorded run 98 writers were killed and 22 moves were visible before retries. Thus 20 killed writers had already published. Counts depend on scheduling.

The Rust tests also kill a child deterministically after a leaf write during initial import and between two changes to an existing store. They inject a StorageFull error through the codec. These checks do not simulate a power cut or an actual exhausted filesystem.

## Programs

Everything here is Rust. Three kinds of program take part in a measurement:

- **Measured programs** are the engine adapters in [examples/](examples) and, for RocksDB and LMDB, the `*_native` programs in [src/bin/](src/bin). Each runs one workload against one engine in a fresh directory and prints the times it measured itself.
- **`lab run <name>`** drives an experiment: it fixes the order of trials, generates the key trace, starts one measured program per trial with explicit arguments and environment, and writes one CSV. It times nothing inside a child. `lab runs` lists the drivers.
- **`lab chart <name>`** and **`lab summary <name>`** turn a CSV into an SVG, a Markdown table or a screening report. They read no clock and start no process, so an archived CSV always gives the archived chart. `lab charts` and `lab summaries` list them.

`preload_order` and `timed_probe` are small probes that a driver places inside a memory-capped group next to the measured program.

### RocksDB and LMDB

The compared engines are the libraries installed on the machine, not a copy built by Cargo. On Debian or Ubuntu install `librocksdb-dev` and `liblmdb-dev`, then build the programs with the `native-engines` feature, which is off by default so that everything else builds without them:

```sh
cargo build --locked --release --features native-engines \
  --bin five_native --bin cold_native --bin mixed_reads_native \
  --bin contend_native --bin register_native --bin blob_patch_native
```

The drivers take the path of the program they need (`target/release/five_native` and so on) as their second argument. If the libraries are not in a system directory, name it in `LIBRARY_PATH` when building and `LD_LIBRARY_PATH` when running.

[src/native](src/native/mod.rs) declares the C functions these programs call and nothing else. LMDB is called through `lmdb.h`; RocksDB through `rocksdb/c.h`, the C interface it ships, whose functions forward to the C++ methods of the same name. The wrappers add no buffer, cache or conversion:

- An LMDB read returns the bytes inside the memory map. The borrow ends with the transaction, so the compiler enforces what LMDB documents.
- A RocksDB read returns a pinned slice of the engine's own bytes. A program that keeps a value copies it once, as `DB::Get` into a `std::string` does.
- Read, write and transaction options are created before a clock starts and reused. Taking a snapshot inside a timed region stores one pointer.
- Conflicts of `OptimisticTransactionDB` are recognized from the status text, the only form in which the C interface reports them.

RocksDB keeps its build: version, compiler flags and allocator are those of the installed `librocksdb`, exactly as for a C++ program linked against it. These programs replaced C++ ones (in the repository up to commit `12b3f3d`), and the results recorded before that were measured with the C++ ones. [Measured differences](#differences-from-the-earlier-c-programs) are below.

`cargo test --features native-engines` runs every program against the real libraries with small inputs; each program checks every value it reads and the state after reopening.

#### Differences from the earlier C++ programs

Each Rust program was run alternately with the C++ program it replaced, on RocksDB 9.11.2 and LMDB 0.9.31, in every mode the drivers use. Output shape, every column that is not a time, exit status for rejected arguments and the LMDB data files were equal; RocksDB conflict retries were of the same size (for example 113 and 123 for four clients on one key).

Times were compared on the paths that do not wait for the disk, taking the fastest of 15 alternating runs per program on one pinned CPU. The same C++ program compared with itself differed by 2–5% on this machine, so smaller differences below are not resolved.

| Path | Rust time / C++ time |
| --- | ---: |
| LMDB cursor scan of 1,000 rows (6 ns a row) | 1.06 |
| RocksDB iterator scan of 1,000 rows | 1.00 |
| LMDB point read in a pinned snapshot | 0.99–1.04 |
| RocksDB point read in a pinned snapshot | 1.00–1.07 |
| Nine point reads in one snapshot, LMDB / RocksDB | 1.00 / 0.92 |
| Old and new snapshot ranges of 128 rows, LMDB / RocksDB | 0.98 / 0.99 |
| 1 KiB point read with an owned copy, LMDB / RocksDB | 1.01 / 1.02 |
| 16 keys per batch, LMDB reads / RocksDB `MultiGet` | 0.99 / 0.99 |
| Owned rows of a point or a 32-row range, LMDB / RocksDB | 0.91 / 0.85 |
| Range scans into owned rows (registration), LMDB / RocksDB | 0.79 / 0.96 |

Where the two differ beyond the noise:

- The LMDB scan is the tightest loop, and the Rust one spends about 0.4 ns more a row on returning each entry as a checked pair of slices.
- A RocksDB point read through the C interface allocates a small holder for the pinned value, where C++ pins on the stack. That is at most a few percent of a read.
- Programs that build owned rows are faster in Rust, by up to 15–20%. The engines do the same work; the rows are a `Vec` of fixed-size keys and byte vectors instead of a vector of `std::string` pairs. For these workloads (`mixed-reads` and the registration scans) the recorded RocksDB and LMDB times are therefore not directly comparable with new ones: rerun all engines together.

Writes that wait for `fsync` showed no difference beyond their run-to-run variation, which is several times larger than any of the above.

Other differences: an engine error ends a program with status 1 and a message instead of an abort; `register_native` always accepts `REGISTER_CLIENTS`, which the C++ program needed a separate build for; resident memory of a process is that of a Rust program, without the C++ runtime's own allocations.

The shared library ([src/lib.rs](src/lib.rs)) keeps the stages apart as functions over plain values: workload ([workload](src/workload.rs)), trial order ([schedule](src/schedule.rs)), child processes and counters ([process](src/process.rs)), host facts and Linux-only facilities ([host](src/host.rs), [platform](src/platform.rs), [strace](src/strace.rs)), aggregation ([stats](src/stats.rs)), CSV ([table](src/table.rs)) and SVG ([svg](src/svg.rs)). Earlier results were produced by Python scripts; [pyrandom](src/pyrandom.rs) and [pyfmt](src/pyfmt.rs) reproduce their generator and number formats so that new traces and files stay comparable with the archive.

`cargo test --lib --bins --tests` rebuilds every archived chart from its CSV and compares it with the archived SVG byte for byte.

## Scope

One physical tree and one generation are the atomic boundary here. Writers coordinate through the store lock and stale generations fail with WouldBlock. The example retries only observed generation conflicts. Do not treat an arbitrary I/O error as proof that nothing committed. Request receipts grow with use. Receipt retention, cross-store transactions, long-duration fault testing and a stable on-disk upgrade policy require further work. The benchmark and the new bulk loader are outside the existing Lean proof scope.

## MVCC conflict validation

Run from the repository root with a temporary directory on native Linux storage.

```sh
cargo test --release --locked --test history_latency -- --ignored --nocapture
```

Each process opens 52 VersionHistory readers on an empty tree, alternating
a point lookup at 4096 with an inclusive range over 0 through 8191. A writer
bulk loads all 8192 rows in one publication. The test times only commit,
checks that every transaction reports a conflict, discards the first pair
and prints each case's median over 25 attempts. OS caches are warm.

Five WSL release processes per revision, interleaved AB BA AB BA AB, used
the same harness and separate build directories. Times below are medians
of process medians, with their minimum and maximum in parentheses.

| Revision | Point (µs) | Range (ms) |
| --- | ---: | ---: |
| 8a5c811 | 47.604 (45.770–52.464) | 2.076 (2.007–2.140) |
| 9f27169 | 35.083 (33.531–38.683) | 1.331 (1.294–1.348) |

The combined buffer, seek and CRC changes reduced median conflict latency
by 26% and 36% in these two cases. This comparison does not isolate the
changes or measure successful commits, durability barriers or cold caches.

A second comparison used the same protocol for streaming repeated writes
instead of building a per-generation map. The baseline was remeasured.

| Version | Point (µs) | Range (ms) |
| --- | ---: | ---: |
| 9f27169 | 36.116 (33.868–36.359) | 1.313 (1.307–1.405) |
| Streaming fold | 34.349 (31.786–37.770) | 0.935 (0.930–1.009) |

Median range conflict latency fell 29%. The point samples overlap.

A third paired run compared the streaming fold with direct comparison for
keys first encountered at the pinned generation, using the same protocol.

| Version | Point (µs) | Range (ms) |
| --- | ---: | ---: |
| 83b467d | 33.652 (32.376–34.862) | 0.971 (0.947–0.992) |
| Direct comparison | 30.886 (29.582–35.611) | 0.572 (0.550–0.587) |

Median range conflict latency fell 41%. This workload has exactly one
generation to validate, so every key qualifies for direct comparison.
The point samples overlap. A long history can benefit less.

## Five-engine comparison on Linux

[Results, variability and limitations in Japanese](performance.ja.md#five265) · [Rust adapters](examples/five.rs) · [RocksDB and LMDB adapters](src/bin/five_native/main.rs). Use a local disk-backed TMPDIR with space for a fresh database per process. Dependencies are Rust, the [RocksDB and LMDB development libraries](#rocksdb-and-lmdb), and optionally strace. They stay outside the library's dependency graph.

```sh
# From tools/bench
export TMPDIR="$(mktemp -d "$HOME/pc-five.XXXXXX")"
cargo build --locked --release --features native-engines --example five --bin five_native --target-dir "$TMPDIR/build"
rust="$TMPDIR/build/release/examples/five"
native="$TMPDIR/build/release/five_native"
cargo run --release --bin lab -- run five "$rust" "$native" results-five.csv
cargo run --release --bin lab -- chart five results-five.csv results-five.svg
cargo run --release --bin lab -- run five "$rust" "$native" calls-five.csv --trace
cargo run --release --bin lab -- run five-sync "$rust" > sync-pc.csv
```

Each process loads sorted integer pairs (k,31k+7), looks up 10,000 keys, then overwrites 1,024 values with 31k+8. The permutation is (7919i+17) mod 100000. Each update transaction contains either 1 or 128 distinct keys. Both widths use identical work. Values are computed in the client, with no read-modify-write round trip. Reopening and validating every key is outside all timers. Commit percentiles include transaction creation, staging and the synchronous commit. For eight transactions p99 equals the maximum. File sizes are logical lengths after close, excluding directories. The trace runs are separate; the raw write-call column includes one stderr marker per measured phase. The sync count covers explicit fsync and fdatasync calls only. Synchronous file flags, internal background work and hardware barriers are not interchangeable with syscall counts.

To reproduce the bulk-load pairs, build the Rust example at c86ee94 and a06cae5 in separate target directories. Alternate the two binaries with `five pc FRESH_DIRECTORY 128` for seven pairs. For the million-row comparison run the existing `persist-bench pc-fast 1000000` at each revision in the same order. The experimental update patch in measurements applies on top of a06cae5 and was excluded from the library.

### Memory caps and random read targets

Run the five-engine point-read comparison under two memory budgets. This
requires Linux cgroup v2, a user systemd manager with memory control, CPU
affinity, an ext4 temporary directory, and LMDB and RocksDB development files.
Choose a CPU allowed by your current affinity. The example uses CPU 3.

```sh
export TMPDIR="$(mktemp -d "$HOME/pc-ram.XXXXXX")"
cargo build --locked --release --features native-engines --example cold --bin cold_native --target-dir "$TMPDIR/build"
ln -s "$TMPDIR/build/release/cold_native" "$TMPDIR/native"
cargo run --locked --release --bin lab -- run pressure "$TMPDIR/build/release/examples/cold" "$TMPDIR/native" \
  ram.csv 64,256 32768 3 --five-capacity
cargo run --release --bin lab -- chart ram-io ram.csv ram.svg
cargo run --release --bin lab -- summary size-reads --qps 10000 --p99-us 300 <ram.csv
cargo test --lib summaries::size_reads
```

For a quick trial, replace ram.csv in the sizing command with
measurements/ram363.csv. Both targets are illustrative. The tool counts
runs that met both thresholds on the same pass. It defaults to the second,
changed key trace. Use --phase 1 for the initial trace. Cap events cover
the whole process across both passes. The limit includes Linux file cache,
process memory and some kernel allocations. Setup runs outside the cap.

The estimated guest read rate is the measured read_bytes per lookup times
the target lookups per second, divided by 1,048,576. This assumes the same
locality, file layout, cache behavior and read amplification. Ranges are
observed extrema across trials. The timing covers lookup calls on a single
reader. Host caching, SSD queue depth, physical IOPS, DDR generation,
GPU use and service latency under concurrent load require separate tests.

### Hot-key locality at a fixed memory budget

Use the same binaries and working directory as above. To reproduce the
64 MiB comparison, run the following commands.

```sh
cargo run --locked --release --bin lab -- run pressure "$TMPDIR/build/release/examples/cold" "$TMPDIR/native" \
  locality.csv 64 32768 3 --locality
cargo run --release --bin lab -- chart ram-io locality.csv locality.svg
cargo run --release --bin lab -- summary size-reads --qps 20000 --p99-us 250 <locality.csv
```

The generator draws 90% of requests in expectation from the first tenth
of the key ranks. It permutes all key IDs for the scattered arm, preserving
the exact sequence of repeats. Clustered and scattered refer to numeric
key order. Each engine controls its own physical layout. Both passes use
one mapping per round. The CSV includes the actual hot counts, shared-key
count and SHA-256 of the space-separated ASCII trace fed to each engine.
The file is parsed before the timed reads. Results for one locality pattern
should not be used to size a different pattern.

### Caching individual values under the same cap

Use the binaries and temporary directory above. The workload uses the same
two hot-key traces as --locality. The native binary argument is retained
for CLI compatibility. Only the Rust engine participates here.

```sh
cargo run --locked --release --bin lab -- run pressure "$TMPDIR/build/release/examples/cold" "$TMPDIR/native" \
  values.csv 64 32768 3 --value-cache
cargo run --release --bin lab -- chart ram-io values.csv values.svg
```

The pread arm directly calls the binary lookup. Bypass passes through the
result-cache reader without storing values. Each other arm has a local
FIFO or LRU store. The numeric suffix is the maximum payload in MiB for
this benchmark's 1 KiB values. The API limit counts entries. Indexes,
allocator overhead and Linux file cache share the same process cap.
The four result counters ending in _both cover the entire two-pass run
and are repeated on both rows. Do not add them across passes.

### Choosing a value cache from observed locality

Run the value-cache command with --auto-cache in place of --value-cache.
Use the ram-io chart on its CSV. Short, medium and long use two consecutive
windows of 512, 2,048 and 8,192 probes respectively. These are experimental
window sizes, not library defaults. The example estimates available page
slots as the cgroup cap divided by the OS page size. This optimistic upper
bound ignores other memory charges. It compares those slots with 32,768
value entries. It receives no cluster label, hot-key set or future trace.

Each probe in a sampling window skips the result store. For n observations
the coverage score is min(n(n−1)/2, slots × matching pairs). A matching
pair is two references to the same key for the result store, or the same
leaf-start page for the OS cache. The reader proposes local FIFO only for
a strictly higher value score. Both proposals must agree to leave bypass.
The example holds the selected plan after these two windows. Window costs
are included in the first pass. The result counters cover both passes.

### Rechecking locality after a phase change

Use the same release binaries, Linux cgroup setup and native temporary directory
as above. Run the phase experiment separately from other benchmarks.

```sh
cargo run --locked --release --bin lab -- run pressure "$CARGO_TARGET_DIR/release/examples/cold" "$native" /tmp/ram368.csv 64 32768 3 --phase-cache
cargo run --release --bin lab -- chart ram-io /tmp/ram368.csv /tmp/ram368.svg
```

The layout column describes the **initial** distribution. After 7/8 of
pass one the hot ranks switch between contiguous and permuted keys, without
signalling the reader. The two passes use a continuous reader. Seeds differ
from the stationary experiment. Each pair of observation windows costs
2 × 2,048 uncached probes. medium samples once, repeat16 and repeat32
repeat every 16,384 or 32,768 probes. The decisions field records the plan
after each window (B bypass, F FIFO). Counters span both passes and include
all observation probes exactly once. The graph reports pass two, including
resampling and cache warm-up. The final table columns count runs ending
in FIFO and show elapsed microseconds per lookup over both passes.

### Page-cache handoff and five-engine controls

Use the phase-change command above with --five-phase for pread, repeat32,
LMDB (MDB_NORDAHEAD), redb, SQLite and RocksDB. All return owned bytes.
Use --handoff on Linux/glibc for the following controlled comparisons
(64 MiB limit, 32,768 lookups per pass). Rebuild the release example first.

- repeat32 uses random advice with a 32 MiB local value payload ceiling.
- trim additionally requests glibc malloc_trim(0) on exit from local caching.
  This affects the entire benchmark process. The library calls no allocator
  API itself. Choose a release callback only if that scope is appropriate.
- normal changes bypass advice to NORMAL. both combines normal and trim.
- reserve leaves 3/4 of the total outside the payload budget, which also
  changes controller scores. reserveTrim adds the trim request.

All handoff arms reassert file advice after each window, inside timing.
anon_kib is Linux RssAnon sampled once after both passes, while the reader
is still live. It includes other anonymous allocations. file_after is a
cgroup counter taken after process exit. Neither is peak cache occupancy.
The graph uses pass two; clustered means initially clustered.

For a preloaded control, run --warm-phase with 1024 instead of 64 MiB,
otherwise keeping --five-phase settings. After cold eviction, the wrapper
reads every database file inside the measured cgroup before starting the
engine. resident_before refers to the checkpoint before this warmup.
Check max_events and io_bytes as well as preloaded_bytes. This measures
a warm OS cache, not an in-memory storage engine. The repeat32 controller
receives the larger page budget, so its selected plans may change.

### Positioned vs mapped phase controls

Run the same --warm-phase command with --warm-map and --cold-map,
both at 1024 MiB. These replace repeat32 with a read-only mapping of the
same private, unchanging COW file used by pread. Both advise random access.
Cold runs begin after file eviction and warm runs additionally preload all
files inside the cgroup. Pass two inherits the state of pass one. The last
two table columns count runs with nonzero guest read_bytes in each direction.
Keep all runs including residual I/O. The warm and cold series are separate
runs, so host drift may affect cross-series comparisons.

### Include launch and preload costs

Use --startup instead of --warm-map (1024 MiB, 32768 probes per pass,
CPU 3). For every plan and trace the runner evicts the private database
before each arm and reverses demand/preload order on alternating rounds.
Run cargo run --release --bin lab -- chart startup /tmp/ram374.csv /tmp/ram374.svg
to validate the matrix and produce a table and SVG. Each two-row pair repeats
the same process totals. Count those times once. The timer starts inside
the pinned cgroup helper before enumerating files, includes optional cat,
engine process creation, both verified passes and shutdown, and excludes
database creation, eviction, systemd setup and helper startup. The helper
is the timed_probe program of this crate. The runner expects it beside lab,
so build both first with cargo build --locked --release --bins.
Preload reads all database files, not just reachable pages. The OS decides
how long to keep them. Neither measurement evicts the host page cache.

### Warm a pinned COW page prefix from Rust

Replace --startup with --prefix, keeping the same workload and CPU.
Only pread and mapped participate. Each has six trials per direction and
condition. The preload happens inside the Rust process before random file
advice and mapping. prefix_ns includes allocating and dropping the scratch
buffer. It is included in open_ns and process_ns, so do not add it again.
warmup_ns is the outer helper overhead in this mode. Scratch size for this
experiment is 32 filesystem blocks (128 KiB here), an experimental batching
choice, not a library default or alignment requirement. Run the startup chart
on the resulting CSV. The library accepts any positive scratch length.

On Unix, call `session.warm_prefix(byte_budget, &mut scratch)?` before the
lookup loop. The return value counts bytes read through the pinned end,
including obsolete pages. No mapped access is required. The kernel may
read additional pages or evict them; do not use this to enforce a RAM cap.

### Calibrated, optional prefix warming

On Unix call `session.warm_if_beneficial(policy, &mut scratch)?` with a
`WarmPolicy` for this particular file, host, access mode and workload.
It returns zero for an empty prefix, insufficient budget or a tie/loss.
Supply estimated cold touches, per-touch cold and hot nanoseconds, setup
nanoseconds and the remaining byte allowance. This is an estimate; callers
may handle warmup I/O errors separately from ordinary lookup failures.

Use --calibrated instead of --prefix with 128, 512 and 2048 probes per
pass. Seeds differ from the training series. The second arm invokes the
policy even when it skips. The warmed CSV flag identifies that arm;
prefix_bytes records actual work. prefix_ns includes the decision and
scratch management. Calibration uses each access mode's median per-pass
mean lookup time with and without warming and median setup in ram376-128.
The benchmark approximates every lookup as cold and allows the full cgroup
limit for the prefix, justified here only by the large headroom. Repeated
keys and pages can make this overpredict benefits. Do not copy these
parameters as production defaults.

### Skewed point mix including immediate readback

Rebuild the release five example and the five_native program. Run
cargo run --release --bin lab -- run point-mix with the Rust executable, native executable, output CSV
and skew as the final argument. Save as measurements/points378.csv and
run `lab chart points-skew`. TMPDIR must be on the Linux filesystem.
Each round uses the same write sequence for all widths. The first read
always checks the just-written key. Subsequent cycles also sample earlier
writes (with replacement) at positions 2, 12, 22, etc. Remaining draws
and writes target the first floor(16384/10) keys with probability 0.9.
Width 1 is a read-your-write test, not an independent random read.

### Rotation timing

Set TMPDIR to a native Linux working directory and CARGO_TARGET_DIR to
a separate absolute build directory for the instrumented binary. From
tools/bench run taskset -c 0-7 cargo run --locked --release --bin lab -- run rotation-profile measurements/rotation379.csv
then cargo run --release --bin lab -- chart rotation. The profiler modifies only a temporary
source copy and checks marker uniqueness. Timings are writer-side elapsed
intervals. The helper emits a line after the rotating append, outside the
last interval. Use the original binary for end-to-end results.

Pass split after the output path of rotation-profile for per-put
write_all and sync_data intervals. Use measurements/rotation380.csv
and cargo run --release --bin lab -- chart rotation-io. Markers are emitted after the append; the split
build is diagnostic only. Do not compare its wall time to a normal build.

For the uninstrumented comparison build the release five example and run
taskset -c 0-7 cargo run --release --bin lab -- run prime-spare "$CARGO_TARGET_DIR/release/examples/five" measurements/prime381.csv
then cargo run --release --bin lab -- chart spare-io. Use a native Linux TMPDIR. The opt-in
PipelinedRedo::with_fixed_priming applies only to future fixed spares
created by preparation. It does not change existing files or disable sync.

Run the point-mix driver with prime instead of skew and `lab chart points-prime` to compare
the move configuration against the identical one with fixed-spare priming,
plus four other engines. Use measurements/points382.csv. Run cargo run --release --bin lab -- run point-rotation
with that CSV to compare the first four batches after each of the second
and third log rotations with later batches. The first point (readback)
is excluded. The redb control uses the same step boundaries as the Rust
pipeline; these boundaries have no special meaning to redb.

Run the same benchmark and plot with inherit for points383.csv. Both Rust
arms prime fixed spares. Only inherit enables with_pinned_page_reuse.
The pipeline must acquire a fresh root with the old arena still pinned;
both guards and page descriptors must match by device and inode. A new
generation and append-only extension must retain the same cache policy.
The default drops the old pool. The optional transfer keeps FIFO order
(including unreachable entries) and counts occupancy against the same
budget; hit, miss and eviction counters restart. Explicit checkpoints,
independent readers and reopened handles do not inherit these pages.

### Cache misses after rotation

Build the release five example at 3fa87f5 and save a copy, then build the
current example. Run taskset -c 0-7 cargo run --release --bin lab -- run rotation-cache OLD NEW
measurements/cache384.csv with the two absolute executable paths and
TMPDIR on native Linux, then run cargo run --release --bin lab -- chart rotation-cache. The driver rotates
all six orders twice, with the same trace, fixed-spare priming and stats.
fresh disables cross-generation reuse, inherit uses the previous root slot,
retag removes that entry and assigns the slot to the new root. The recorded
epochs are the second and third rotations. The point list excludes the
immediate readback, but the batch timer and counter deltas include it.

### Classify the recorded point-read tails

Run cargo run --release --bin lab -- run point-classes with the absolute release five binary and
measurements/classes385.csv, then `lab chart classes`. Set TMPDIR to native
Linux and pin the runner to CPUs 0–7. This replays fresh and retag traces
on separate private databases. No timing from the replay is used. The
class strings join to measurements/cache384.csv by plan, round, width,
epoch and batch age, one character per retained point. O means a redo
overlay lookup, H a base lookup with all pages cached, M at least one
decoded-page cache miss. This assumes deterministic cache routing. Each
batch's hit/miss totals must match the original run and every overlay
answer must match the independently replayed current or sealed keys.

Run cargo run --locked --release --bin lab -- run miss-profile
measurements/misses386.csv on CPUs 0–7 using the
private target and TMPDIR setup from Rotation timing, then
`lab chart misses`.
The temporary source copy times miss stages. Its timing overhead and thread
scheduling make the numbers diagnostic. The plot checks every miss against
the class labels from the separate replay and includes only lookup points
that needed at least one uncached page.

### Mapped frozen redo views

Use mapping as the final argument to the point-mix driver, writing
measurements/points387.csv, then run `lab chart points-mapping`. Both Rust arms reuse decoded pages
and prime fixed spares. Only mapping uses unsafe with_frozen_mapping with
random advice. The harness exclusively owns the private DB directory.
The mapping is installed at rotation, before starting the publication
worker. Its cost is part of the rotating write. The first active epoch
still uses positioned reads. Do not use this mode if another process can
write, truncate, replace or punch holes in a mapped file. Mapping faults
can terminate a process. Use the default positioned reads in that case.

### Frozen mapping prefault (§388)

Linux, from this directory, with TMPDIR on native storage and CPUs 0–7 available.
The last argument is a request limit in bytes. Fault counters cover each child
process and repeat on each step, so take one observation per trial.

```sh
cargo build --locked --release --example five
taskset -c 0-7 cargo run --release --bin lab -- run prefault "${CARGO_TARGET_DIR:-target}/release/examples/five" results.csv 4194304
cargo run --release --bin lab -- chart prefault results.csv results.svg
```

### Preload under memory pressure

Use the cold and native binaries and TMPDIR from “Memory caps and random
read targets”. Each arm evicts private files and reads them sequentially
inside the capped group before launching the probe. Unlike --warm-map,
--preload-sweep accepts reclaim during preload. Never infer residency
from bytes requested. Look at read_bytes during searches and max_events
for the whole group. DB opening and preload are outside search timing.

```sh
cargo run --locked --release --bin lab -- run pressure "$TMPDIR/build/release/examples/cold" "$TMPDIR/native" \
  ram.csv 256,384,512 4096 3 --preload-sweep
cargo run --release --bin lab -- chart preload-sweep ram.csv ram.svg
```

### Bounded prefix under pressure

Use the cold executable from the memory cap instructions. This PC-only
run does not call the native executable. CSV warmed values 0, 1 and 2
mean no warmup, whole committed prefix and one quarter of the cap.
This fraction is an experimental setting. Launch and exit are timed.
The summary checks that the whole file exceeds the cap.

```sh
cargo run --locked --release --bin lab -- run pressure "$TMPDIR/build/release/examples/cold" - \
  prefix.csv 256 4096 3 --bounded-prefix
cargo run --release --bin lab -- chart bounded-prefix prefix.csv prefix.svg
```

### Reverse the hot keys

Use the same setup as the bounded prefix experiment, reflecting every
key k to 262143-k, preserving reuse distances. The three warmed codes
now denote demand (0), the final quarter-cap bytes (1), and the initial
quarter-cap bytes (2) of the published page file. The trace columns
first_hot and second_hot still count draws from the original hot ranks
before layout permutation and reflection. Offsets do not identify keys
across arbitrary trees or compactions.

```sh
cargo run --locked --release --bin lab -- run pressure "$TMPDIR/build/release/examples/cold" - \
  reverse.csv 256 4096 3 --reverse-range
cargo run --release --bin lab -- chart bounded-prefix-reverse reverse.csv reverse.svg
```

### Compare physical packing under preload

Same binaries and setup as the preload sweep. Both readers map the file
with random advice. Each layout has its own sorted bulk load. Only mapped
uses OS-page boundary padding. Both keep the same leaf byte budget.

```sh
cargo run --locked --release --bin lab -- run pressure "$TMPDIR/build/release/examples/cold" - \
  packing.csv 256,288,384 4096 3 --packing
cargo run --release --bin lab -- chart preload-sweep-packing packing.csv packing.svg
```

### Budgeted leaf placement

Use the same OS page size and data as the packing comparison. The pilot
file lengths in measurements/ram392.csv are estimates for the two layouts
of this exact sorted input. Here the cache budget is the entire group
limit, an optimistic assumption. Real callers should subtract other
memory needs. A separate load per automatic budget verifies actual
database length before each trial. Search keys have fresh seeds.

```sh
cargo run --locked --release --bin lab -- run pressure "$TMPDIR/build/release/examples/cold" - \
  placement.csv 256,288,384 4096 3 --placement
cargo run --release --bin lab -- chart preload-sweep-placement placement.csv placement.svg
```

Pass a measured physical unit and workload-specific estimates before
loading. The decision affects new leaves only. Reapply after reopening.

```rust
let policy = LeafPlacement::Adaptive {
    unit: os_page_size,
    budget: cache_allowance,
    dense_bytes: estimated_dense,
    boundary_bytes: estimated_aligned,
};
let selected_boundary = policy.boundary();
let tree = tree.with_leaf_placement(policy);
```

Dense and Boundary(unit) are explicit alternatives. The estimate
does not enforce a memory cap or guarantee cache residency.

### Estimate leaf placement before creating a database

Build the cold binary as above. The standalone estimate command accepts
sample rows, measured physical unit and extra bytes. It prints dense
bytes, boundary-aware bytes and elapsed nanoseconds, including sample
generation. No database is opened. Use the same format and predicted
leaf budget as the intended load. The example reserves the benchmark's
4 MiB branch budget. Choose your own allowance for non-leaf costs and
sample uncertainty.

```sh
cold="$TMPDIR/build/release/examples/cold"
"$cold" pc - estimate 4096 "$(getconf PAGESIZE)" 4194304
cargo run --locked --release --bin lab -- run pressure "$cold" - sample.csv 256,288,384 4096 3 --sampled 4096 4194304
cargo run --release --bin lab -- chart preload-sweep-placement sample.csv sample.svg
```

The runner samples every 64th row of the 262144 sorted records before
loading. The five estimate columns repeat a single observation. Actual
file lengths are checked against explicit layouts only after selection.
A periodic workload may alias with systematic sampling. The library
accepts any ordered sample, including stratified samples.

```rust
let policy = LeafPlacement::estimate_predicted::<u64, Vec<u8>, Postcard>(
    sample, total_rows, leaf_budget, os_page_size, available_bytes, reserve_bytes,
)?;
let tree = tree.with_predicted_leaf_budget(leaf_budget).with_leaf_placement(policy);
```

### Sample contiguous blocks across strata

Use stratified_blocks(total, strata, block, draw) to generate ordered
ranges, flatten the iterator and map row positions to sample records.
Pass a source of independent random words for randomized offsets.
A zero draw selects the beginning of each stratum. A block of one
randomizes individual positions. Larger blocks retain local ordering.
Choose the block size with respect to correlation and rare records.

```sh
cargo build --release --locked --example layout_sample
taskset -c 3 "${CARGO_TARGET_DIR:-target}/release/examples/layout_sample" \
  "$(getconf PAGESIZE)" >sample.csv
cargo run --release --bin lab -- chart layout-sample sample.csv sample.svg
```

Set TMPDIR to native storage. Actual sizes are published page lengths
after reopening. They are used only in retrospective evaluation.

### Estimate with known payload totals

Use the layout_sample setup above with an extra --payload argument.
The block, known and scan arms use identical contiguous sample positions
per round. Known starts from an existing total. Scan sums an existing
in-memory array of u64 lengths inside timing. Creating that array is
excluded. Both supply (population payload bytes, sample payload bytes)
to LeafPlacement::estimate_with_payload. Use only a byte contribution
that is additive in the encoded leaves. Postcard byte vectors have
this property for the bytes themselves, excluding their length prefixes.
Leave the option empty for codecs without such a component.

```sh
taskset -c 3 "${CARGO_TARGET_DIR:-target}/release/examples/layout_sample" \
  "$(getconf PAGESIZE)" --payload >payload.csv
cargo run --release --bin lab -- chart layout-sample payload.csv payload.svg
```

### Five-engine dense layout and advice controls

Use native TMPDIR and rebuild both binaries as in “Memory caps and random
read targets”. All four PC arms share a dense sorted file. Dense uses
random access hints on both file and mapping. Normal changes both hints,
positioned skips mapping, and no-branch disables decoded branch caching.
Each trial reads all files before engine startup in its own capped group.
Anonymous RSS is sampled from /proc/self/status after both passes while
the reader is live, repeated on both CSV rows. It is neither peak memory
nor a measure of all cgroup charges.

```sh
cargo run --locked --release --bin lab -- run pressure "$TMPDIR/build/release/examples/cold" "$TMPDIR/native" \
  advice.csv 256,272 4096 3 --advice
cargo run --release --bin lab -- chart preload-sweep-advice advice.csv advice.svg
```

### Cross file and mapping advice

Same setup as the dense five-engine experiment. Use --crossed instead
of --advice, with a single cap of 256 MiB. The native executable is
unused. Chart it with preload-sweep-crossed. File-normal only
changes the file descriptor hint. Map-normal only changes the mapping
hint. Both settings are issued before the first lookup.

### Rotate warmup order on a pinned file

Linux with memory cgroups as above, native TMPDIR, CPU 3. Forward and
rotate both read the published page file once in the probe process.
The pivot is one tenth of its length rounded down to the scratch width.
The first and last physical bands are proxies for the two hot regions in
this sorted bulk load, not key-to-page mappings for arbitrary trees.
The process timer includes the mincore observation. Only run with private
immutable files. After each run, the two consecutive CSV rows correspond
to the two passes. Startup counters repeat.

```sh
cargo build --locked --release --example cold
cargo run --locked --release --bin lab -- run rotated-warm "${CARGO_TARGET_DIR:-target}/release/examples/cold" rotate.csv 3 256
cargo run --release --bin lab -- chart rotated-warm rotate.csv rotate.svg
```

### Matched external warming across five engines

Use the same binaries, TMPDIR and cgroup prerequisites as the advice
controls. The helper runs inside the capped group pinned to the probe CPU.
It sorts regular file paths lexically, treats them as one byte stream and
reads each byte once. The rotate arm moves the first tenth (rounded down
to 32 OS pages) to the end. It checks residency using mincore before
launching the engine. The first tenth need not contain the same keys in
different engines. Reopen may change engine logs, so inspect db_bytes
per run. wall_ns starts inside the helper before enumeration and ends
after the child exits. Preload and residency counters repeat per pass.
Neither this nor the forward arm measures a cold start without preload.

```sh
cargo build --locked --release --bin preload_order
cargo run --locked --release --bin lab -- run pressure "$TMPDIR/build/release/examples/cold" "$TMPDIR/native" \
  order.csv 256 4096 3 --orders "$TMPDIR/build/release/preload_order"
cargo run --release --bin lab -- chart preload-order order.csv order.svg
```

### Warm from a prior leaf histogram

Use the same Linux build and private TMPDIR as the rotation test.

```sh
cargo run --locked --release --bin lab -- run rotated-warm "${CARGO_TARGET_DIR:-target}/release/examples/cold" heat.csv 3 256 --learn
cargo run --release --bin lab -- chart leaf-heat heat.csv heat.svg
```

For Unix Postcard binary reads, create a histogram with
`let mut heat = reader.leaf_heat(bins)?;` and call
`reader.observe_binary(&key, page_size, &mut heat)?` during an observation
window. A new reader on the same physical version can then call
`let pivot = next.observed_pivot(&heat, minimum, alignment)?;` followed by
`next.warm_rotated(pivot, &mut scratch)?;`. All size arguments to the
histogram and decision API are nonzero. The histogram retains a file
handle until dropped. For a new observation session create a fresh
histogram. Reset clears counts within the originating session.

This experiment uses ten equal byte bins, 128 prior lookups and 128 KiB
alignment. All arms perform the same training, including the two fixed
controls. Evaluation uses separate draws. The prior can be stale even
with the same physical file. No automatic warming occurs on open.

### Check a corrective read against history only

The online arm gathers a separate ten-bin profile on the first 128
evaluation requests. It calls warm_correction once with the actual pivot
and a caller-supplied byte limit for both the at-risk extent and the read
budget. Only this experiment executes a suggested range synchronously
inside request 128. The library planner does not read page data.
max_ns records the worst probe latency including this work, across both
passes. extra_ns includes planning even if the result was empty.

```sh
cargo build --locked --release --example cold
cargo run --locked --release --bin lab -- run rotated-warm "${CARGO_TARGET_DIR:-target}/release/examples/cold" online.csv 3 256 --online 8388608
cargo run --release --bin lab -- chart leaf-heat-online online.csv online.svg
```

### Synchronous patches to a binary object

Linux release build, native TMPDIR and LMDB/RocksDB development files as
above. Use an available CPU. The runner creates a fresh directory for
each arm. Do not pass an existing database to the adapters.

```sh
cargo build --locked --release --features native-engines --example blob_patch --bin blob_patch_native
taskset -c 3 cargo run --release --bin lab -- run blob-patch "${CARGO_TARGET_DIR:-target}/release/examples/blob_patch" "${CARGO_TARGET_DIR:-target}/release/blob_patch_native" blob.csv
cargo run --release --bin lab -- chart blob-patch blob.csv blob.svg
```

The object is one 1 MiB value or 256 independent 4 KiB values. Each
patch replaces one aligned chunk. Whole-value mode reads the current
value and replaces the selected slice before writing. Only one writer
exists. The read and write are separate operations, unsuitable for
concurrent read-modify-write. No native partial BLOB APIs are used.
Each synchronous update is timed separately, excluding load, teardown
and full byte verification in a new process. Output blocks are Linux
ru_oublock deltas over the writer lifetime including load and close,
repeated on each row. They do not measure SSD writes.

## Ordered range folds

[Sections 333–336](performance.ja.md) compare four writers performing 256
updates at three interval widths. The Rust driver launches a fresh process
and temporary directory per trial. It needs Linux and GNU timeout for
measurement. The plot command only reads numeric CSV and writes SVG and a
Markdown table. Both commands require fresh output paths.

From tools/bench, reproduce the archived figures or run a new comparison.

```sh
cargo test --locked --release --example range_fold
cargo build --locked --release --example contend --example range_fold
driver=target/release/examples/range_fold
"$driver" plot fold measurements/fold333.csv /tmp/fold333-replay.svg
"$driver" measure fold /tmp/new-fold.csv
"$driver" plot fold /tmp/new-fold.csv /tmp/new-fold.svg
```

| Mode | Section | Comparison | Trials |
| --- | ---: | --- | ---: |
| fold | 333 | Materialization, direct fold, read-ahead | 54 |
| gather | 334 | Group formation and drain timing | 54 |
| summary | 335 | Reuse of aggregate results | 48 |
| plan | 336 | Scan, incremental and automatic selection | 108 |

The historical settings use a 180 µs certification window (zero for
drain), 16 KiB read-ahead for buffered folds, and a probe interval of 16 groups
for auto. These are experiment parameters. The inline history limit comes
from the host page size. Timing includes the workload measured by contend.
The replay test checks the archived CSV order and exact SVG bytes.

## Batches of ranges

A caller often holds several key ranges at once. [`examples/multi_range.rs`](examples/multi_range.rs)
measures how one pinned B+ tree session answers such a batch, in eleven ways.

The input is a batch of inclusive ranges in the order the caller hands them over. The result is,
for each range in that order, its rows in ascending key order. A range that overlaps another
receives the shared rows too, so the number of delivered rows is part of the result. All eleven
return the same rows to the same ranges and differ only in how they read. None promises an
order between rows of different ranges.

Three are built here from single-range scans, in [`src/ranges.rs`](src/ranges.rs). They are the
reference the library is compared with:

| Strategy | Scans | Stored rows read |
| --- | --- | --- |
| each | one per range, in the order given | every row once per range that holds it |
| ascending | one per range, by first key | the same |
| coalesced | one per run of ranges that overlap or touch | every row once |

Four are the schedules of the library's `ReadSession::try_visit_ranges`:

| Strategy | Call | Scans |
| --- | --- | --- |
| api-given | `RangeBatch::Given` | one per range, in the order given |
| api-ascending | `RangeBatch::Ascending` | one per range, by lower bound |
| api-auto | `RangeBatch::Auto` | one per run of ranges that overlap |
| api-auto-bridge | `try_visit_ranges_by` with `Auto` and a bridge for adjacent integers | one per run of ranges that overlap or touch |

Four more, `cached-given` to `cached-auto-bridge`, are the same schedules through
`try_visit_ranges_cached`, which reuses the caller's buffers and the branches a `Branches`
session holds. They are reported under [Sessions that cache](#sessions-that-cache).

A batch varies in three ways:

| Parameter | Values | Meaning |
| --- | --- | --- |
| layout | dense, scattered | one run of ranges, or runs of `degree` ranges in separate strata of the key space |
| keys per range | 16 and 1024, or 16 and 256 | the shorter pair for values above 8 bytes |
| degree | 1, 4, 16 | a range starts `len / degree` keys after its neighbour; 1 means the ranges touch without sharing a key |

The rows are generated: the key is a `u64` and the value is computed from the key. No
application data is involved. The value size is chosen when the store is built:

| Value | Rows | Keys per range | Store |
| --- | ---: | --- | ---: |
| 8 bytes, a `u64` | 2^22 | 16, 1024 | 34 MiB |
| 256 bytes | 2^18 | 16, 256 | 66 MiB |
| 1 KiB | 2^18 | 16, 256 | 257 MiB |
| 4 KiB | 2^18 | 16, 256 | 1026 MiB |

A batch has 256 ranges and is shuffled. Every case runs for as many rounds as there are
strategies, with a new batch each, and every strategy takes every position once. Every trial
opens a new session. The runs in this part were made with the seven strategies of the first
two tables, before the `cached-` ones existed, so they have seven rounds.

Every case runs in two cache states, with the same batches in both:

- **warm**: the whole store is in the operating system's page cache.
- **cold**: before each trial the files of the store are synced and dropped from the page cache,
  and the trial is rejected unless none of their pages is left. Only the files below the store's
  directory are dropped, which hold nothing but the generated rows. The dense and the scattered
  layout go through the same eviction, rounds and rotation.

After the clock has stopped, the program compares what each range received with the generated
rows: the number of rows and a digest of keys and values that depends on their order. A
strategy that delivers another row, or the same rows in another order within a range, fails
the run. Of a byte value the digest takes the length and the first and last eight bytes.
`pages` is how many pages of the store entered the page cache during a trial, by `mincore`.
It includes what the kernel read ahead, so it can exceed what a strategy asked for and varies
a little from run to run.

```sh
cargo test --locked --lib -- ranges summaries::multi_range
cargo build --locked --release --example multi_range --bin lab
mkdir /tmp/multi-range
target/release/examples/multi_range /tmp/multi-range build 8
target/release/examples/multi_range /tmp/multi-range measure 8 plain > /tmp/multi-range.csv
target/release/lab summary multi-range < /tmp/multi-range.csv
```

`build` and `measure` take the value size in bytes. The runs reported here are stored as
`measurements/multi-range-<bytes>.csv` and `measurements/multi-range-sessions-<bytes>.csv`;
`lab summary multi-range` prints the tables of any of them.

All runs: a 13th Gen Core i7-1355U, Linux 6.18 under WSL2, ext4 on a virtual disk, with a load
average of 3.5 to 4.5 from other work. Every size was run twice with a session that caches
nothing. The ratios below are to each and span both runs; the table is the first run with
8-byte values.

Values of 8 B in a store of 35 MiB, session none

Page cache warm: milliseconds, and the ratio to each

| layout | keys per range | degree | rows per key | each | ascending | coalesced | api-given | api-ascending | api-auto | api-auto-bridge |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| dense | 16 | 1 | 1.00 | 0.728 | 0.738 (1.01) | 0.063 (0.09) | 0.721 (0.99) | 0.693 (0.95) | 0.712 (0.98) | 0.065 (0.09) |
| dense | 16 | 4 | 3.95 | 0.753 | 0.722 (0.96) | 0.028 (0.04) | 0.706 (0.94) | 0.704 (0.93) | 0.026 (0.04) | 0.027 (0.04) |
| dense | 16 | 16 | 15.11 | 0.725 | 0.697 (0.96) | 0.020 (0.03) | 0.715 (0.99) | 0.698 (0.96) | 0.019 (0.03) | 0.018 (0.03) |
| dense | 1024 | 1 | 1.00 | 3.584 | 3.419 (0.95) | 3.379 (0.94) | 3.553 (0.99) | 3.580 (1.00) | 3.813 (1.06) | 3.686 (1.03) |
| dense | 1024 | 4 | 3.95 | 3.516 | 3.378 (0.96) | 1.071 (0.30) | 3.891 (1.11) | 3.337 (0.95) | 1.124 (0.32) | 1.058 (0.30) |
| dense | 1024 | 16 | 15.11 | 3.286 | 3.321 (1.01) | 0.516 (0.16) | 3.487 (1.06) | 3.468 (1.06) | 0.467 (0.14) | 0.454 (0.14) |
| scattered | 16 | 1 | 1.00 | 1.196 | 1.082 (0.90) | 0.987 (0.83) | 1.268 (1.06) | 1.123 (0.94) | 1.143 (0.96) | 1.122 (0.94) |
| scattered | 16 | 4 | 2.29 | 0.830 | 0.773 (0.93) | 0.270 (0.32) | 0.832 (1.00) | 0.835 (1.01) | 0.286 (0.34) | 0.266 (0.32) |
| scattered | 16 | 16 | 8.26 | 0.754 | 0.739 (0.98) | 0.085 (0.11) | 0.738 (0.98) | 0.755 (1.00) | 0.088 (0.12) | 0.081 (0.11) |
| scattered | 1024 | 1 | 1.00 | 3.795 | 3.933 (1.04) | 4.269 (1.13) | 4.021 (1.06) | 3.774 (0.99) | 3.833 (1.01) | 3.757 (0.99) |
| scattered | 1024 | 4 | 2.29 | 3.846 | 3.673 (0.95) | 1.894 (0.49) | 3.636 (0.95) | 3.745 (0.97) | 2.051 (0.53) | 1.925 (0.50) |
| scattered | 1024 | 16 | 8.26 | 3.439 | 3.344 (0.97) | 0.736 (0.21) | 3.355 (0.98) | 3.300 (0.96) | 0.742 (0.22) | 0.721 (0.21) |

Page cache cold: milliseconds, and the ratio to each

| layout | keys per range | degree | rows per key | each | ascending | coalesced | api-given | api-ascending | api-auto | api-auto-bridge |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| dense | 16 | 1 | 1.00 | 3.456 | 2.330 (0.67) | 1.628 (0.47) | 2.870 (0.83) | 2.642 (0.76) | 2.379 (0.69) | 1.390 (0.40) |
| dense | 16 | 4 | 3.95 | 2.438 | 2.173 (0.89) | 1.061 (0.44) | 2.533 (1.04) | 2.666 (1.09) | 0.987 (0.40) | 1.236 (0.51) |
| dense | 16 | 16 | 15.11 | 2.377 | 2.791 (1.17) | 1.040 (0.44) | 2.709 (1.14) | 2.330 (0.98) | 1.039 (0.44) | 1.139 (0.48) |
| dense | 1024 | 1 | 1.00 | 30.082 | 10.612 (0.35) | 9.155 (0.30) | 32.072 (1.07) | 8.869 (0.29) | 9.942 (0.33) | 9.548 (0.32) |
| dense | 1024 | 4 | 3.95 | 11.527 | 7.118 (0.62) | 4.194 (0.36) | 13.151 (1.14) | 7.563 (0.66) | 4.031 (0.35) | 4.236 (0.37) |
| dense | 1024 | 16 | 15.11 | 8.851 | 6.978 (0.79) | 3.414 (0.39) | 8.671 (0.98) | 6.704 (0.76) | 2.590 (0.29) | 2.611 (0.30) |
| scattered | 16 | 1 | 1.00 | 183.351 | 127.882 (0.70) | 115.249 (0.63) | 177.859 (0.97) | 127.401 (0.69) | 122.881 (0.67) | 121.891 (0.66) |
| scattered | 16 | 4 | 2.29 | 73.908 | 68.367 (0.93) | 58.535 (0.79) | 65.024 (0.88) | 57.945 (0.78) | 61.359 (0.83) | 62.617 (0.85) |
| scattered | 16 | 16 | 8.26 | 18.457 | 18.306 (0.99) | 18.949 (1.03) | 21.950 (1.19) | 17.299 (0.94) | 15.374 (0.83) | 14.667 (0.79) |
| scattered | 1024 | 1 | 1.00 | 206.773 | 144.987 (0.70) | 189.962 (0.92) | 190.072 (0.92) | 136.729 (0.66) | 150.845 (0.73) | 156.737 (0.76) |
| scattered | 1024 | 4 | 2.29 | 79.574 | 65.505 (0.82) | 54.464 (0.68) | 75.094 (0.94) | 60.693 (0.76) | 51.334 (0.65) | 58.162 (0.73) |
| scattered | 1024 | 16 | 8.26 | 29.726 | 24.509 (0.82) | 26.577 (0.89) | 27.467 (0.92) | 34.117 (1.15) | 22.951 (0.77) | 18.195 (0.61) |

Page cache cold: pages read

| layout | keys per range | degree | rows per key | each | ascending | coalesced | api-given | api-ascending | api-auto | api-auto-bridge |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| dense | 16 | 1 | 1.00 | 85 | 84 | 21 | 85 | 84 | 84 | 21 |
| dense | 16 | 4 | 3.95 | 83 | 83 | 20 | 83 | 83 | 20 | 20 |
| dense | 16 | 16 | 15.11 | 20 | 20 | 20 | 21 | 20 | 20 | 20 |
| dense | 1024 | 1 | 1.00 | 3400 | 1736 | 1518 | 3400 | 1736 | 1736 | 1721 |
| dense | 1024 | 4 | 3.95 | 2487 | 869 | 381 | 2487 | 885 | 381 | 383 |
| dense | 1024 | 16 | 15.11 | 371 | 352 | 101 | 371 | 347 | 201 | 88 |
| scattered | 16 | 1 | 1.00 | 4133 | 4629 | 4629 | 4133 | 4629 | 4629 | 4629 |
| scattered | 16 | 4 | 2.29 | 1153 | 1178 | 1149 | 1153 | 1178 | 1149 | 1149 |
| scattered | 16 | 16 | 8.26 | 324 | 346 | 307 | 324 | 346 | 307 | 307 |
| scattered | 1024 | 1 | 1.00 | 4595 | 4634 | 4634 | 4595 | 4634 | 4634 | 4634 |
| scattered | 1024 | 4 | 2.29 | 2937 | 4073 | 1205 | 2937 | 4073 | 1205 | 1205 |
| scattered | 1024 | 16 | 8.26 | 867 | 1225 | 751 | 867 | 1174 | 756 | 751 |

### What the runs showed

No more than these runs. Cold ratios of single cases moved by up to 0.3 between the two runs.

Agreement:

- **Results.** Every trial passed the comparison: seven strategies, four value sizes, warm and
  cold, 1176 trials a run. So did the later runs with all eleven strategies: 9240 trials in
  each interleaved run and 28800 in each run of kept sessions.
- **Schedules.** api-given followed each, api-ascending followed ascending and api-auto-bridge
  followed coalesced, at every value size. A schedule of the library was at most 1.44 times
  its reference in a single case, and the case was another one in each run.

`Auto` and the bridge, for dense ranges of 16 keys that only touch:

| Value | warm api-auto | warm api-auto-bridge | cold api-auto | cold api-auto-bridge |
| --- | ---: | ---: | ---: | ---: |
| 8 bytes | 0.98 to 1.05 | 0.08 to 0.09 | 0.68 to 0.69 | 0.40 to 0.46 |
| 256 bytes | 1.06 to 1.17 | 0.38 to 0.47 | 0.35 to 0.42 | 0.24 to 0.31 |
| 1 KiB | 0.93 to 1.02 | 0.50 to 0.51 | 0.47 to 0.51 | 0.28 to 0.29 |
| 4 KiB | 1.00 to 1.03 | 0.51 to 0.52 | 0.70 to 0.73 | 0.41 to 0.42 |

`Auto` joins ranges that overlap; ranges that only touch are joined when the caller passes a
bridge. The gain of the bridge is largest for small values, where the time of a short range is
mostly the descent to its first leaf, and stays near a half for large ones.

By value size, the three strategies that join ranges (coalesced, api-auto, api-auto-bridge)
where ranges overlap (degree 4 and 16):

| Value | warm | cold |
| --- | ---: | ---: |
| 8 bytes | 0.03 to 0.60 | 0.26 to 1.16 |
| 256 bytes | 0.03 to 0.45 | 0.13 to 0.89 |
| 1 KiB | 0.04 to 0.45 | 0.08 to 0.73 |
| 4 KiB | 0.03 to 0.53 | 0.07 to 0.73 |

- **Overlap.** Joining reads a shared row once. Warm, the ratios are alike at every value
  size. Cold, the best ratio falls from 0.26 at 8 bytes to 0.07 at 4 KiB.
- **Nothing to share.** For scattered ranges that share no key, warm, the joining strategies
  took 0.83 to 1.22 of each at 8 bytes and 0.89 to 1.08 at the larger sizes: nothing is gained.
- **Order alone, warm.** ascending, api-ascending and api-given stayed within 0.69 to 1.26 of
  each at every size.
- **Order alone, cold.** For dense ranges that touch, api-ascending took 0.28 to 0.29 of each
  with 8-byte values and 1024 keys, 0.52 to 0.67 at 256 bytes and 1 KiB, and 0.80 to 0.85 at
  4 KiB, each with 256 keys. With 8-byte values it read half the pages; at the larger sizes it
  read as many pages as each and was still faster.
- **Layout, cold.** The time follows the pages read. With 8-byte values the same 256 ranges of
  16 keys, read one by one, took 3 ms dense and 180 to 190 ms scattered, with 85 and 4133
  pages. At 4 KiB they took 64 to 71 ms and 390 to 410 ms, with 6821 and 75762 pages.

### Sessions that cache

`try_visit_ranges` reads through `try_visit_range`, which does not consult a session's cache.
`try_visit_ranges_cached` reads through `try_visit_range_cached`: it reuses the caller's
buffers and, in a `Branches` session, the branches the session holds, for the descent to the
first leaf of a scan. The four `cached-` strategies are its schedules; the reference strategies
scan through `try_visit_range_cached` too where the table says so.

`measure <bytes> sessions` runs five kinds of session. Every trial opens a new one, so a cache
holds only what the batch itself brought in.

| Session | Policy | Reference strategies | Held, 8 bytes | Held, 1 KiB |
| --- | --- | --- | ---: | ---: |
| none | `Disabled` | `try_visit_range` | 0 | 0 |
| all | `All`, 64 MiB | `try_visit_range` | 39 B, the root | 41 B, the root |
| reuse | `Branches`, 0 bytes | cached scan, nothing admitted | 0 | 0 |
| branches-small | `Branches`, 64 KiB | cached scan | 64 KiB | 40 KiB |
| branches-large | `Branches`, 64 MiB | cached scan | 74 KiB | 40 KiB |

The 55 arms, five sessions with eleven strategies, answer the same batch one after the other,
and the first arm moves by one from trial to trial, so no session has a time of its own. One
run a value size, stored as `measurements/multi-range-interleaved-<bytes>.csv`. Each cell is cached-given
in that session divided by api-given in the session without a cache, as a range over the six
cases of that length:

| Value | Cache state | Keys per range | none | all | reuse | branches-small | branches-large |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 bytes | warm | 16 | 0.88 to 1.04 | 0.90 to 1.41 | 0.90 to 1.01 | 0.38 to 0.88 | 0.36 to 0.94 |
| 8 bytes | warm | 1024 | 0.87 to 1.14 | 0.91 to 1.05 | 0.93 to 1.16 | 0.78 to 1.14 | 0.80 to 1.02 |
| 8 bytes | cold | 16 | 0.89 to 1.69 | 0.83 to 1.64 | 0.88 to 1.46 | 0.65 to 1.22 | 0.59 to 1.11 |
| 8 bytes | cold | 1024 | 0.73 to 0.99 | 0.65 to 1.16 | 0.76 to 0.95 | 0.77 to 0.96 | 0.73 to 1.04 |
| 256 bytes | warm | 16 | 0.96 to 1.00 | 0.94 to 1.02 | 0.90 to 1.22 | 0.77 to 1.14 | 0.73 to 1.00 |
| 256 bytes | warm | 256 | 0.92 to 1.04 | 0.87 to 1.13 | 0.88 to 1.01 | 0.86 to 1.09 | 0.87 to 1.06 |
| 256 bytes | cold | 16 | 0.89 to 1.02 | 0.97 to 1.14 | 0.89 to 1.01 | 0.92 to 1.07 | 0.86 to 1.05 |
| 256 bytes | cold | 256 | 0.86 to 1.13 | 0.90 to 1.11 | 0.93 to 1.14 | 0.96 to 1.15 | 0.92 to 1.12 |
| 1 KiB | warm | 16 | 0.91 to 1.22 | 0.73 to 1.19 | 0.71 to 1.31 | 0.74 to 1.30 | 0.79 to 1.03 |
| 1 KiB | warm | 256 | 0.93 to 1.28 | 0.90 to 1.16 | 0.78 to 1.08 | 0.85 to 1.18 | 0.94 to 1.22 |
| 1 KiB | cold | 16 | 0.88 to 1.33 | 0.89 to 1.62 | 0.96 to 1.52 | 0.96 to 1.33 | 0.91 to 1.32 |
| 1 KiB | cold | 256 | 0.84 to 1.09 | 0.66 to 1.11 | 0.90 to 1.30 | 0.74 to 1.40 | 0.82 to 1.14 |
| 4 KiB | warm | 16 | 0.96 to 1.01 | 0.91 to 1.00 | 0.93 to 1.04 | 0.88 to 1.05 | 0.95 to 1.08 |
| 4 KiB | warm | 256 | 0.91 to 1.11 | 0.92 to 1.13 | 0.92 to 1.02 | 0.91 to 1.08 | 0.99 to 1.21 |
| 4 KiB | cold | 16 | 0.82 to 1.17 | 0.75 to 1.09 | 0.78 to 1.07 | 0.82 to 1.07 | 0.89 to 1.17 |
| 4 KiB | cold | 256 | 0.98 to 1.38 | 0.92 to 1.15 | 0.91 to 1.09 | 0.93 to 1.10 | 0.86 to 1.12 |

The `Branches` sessions held 39 KiB with 256-byte values and 43 KiB with 4 KiB. The run with
256 bytes is the second of two: the first ran beside another load on the machine, its ratios
spread from 0.57 to 1.78, and it is not stored.

- **Where the branch cache helps.** Warm, with 8-byte values and ranges of 16 keys, cached-given
  took as little as 0.36 of api-given. In the same session it stayed within 0.93 to 1.08 of
  each read through the cached scan: the library's call gets what the reference gets.
- **Where it does not show.** For long ranges, for values of 256 bytes and above, and cold,
  the `Branches` columns are not apart from the columns that cache nothing.
- **Buffers alone, and `All`.** reuse and all stayed within what none shows. An `All` session
  held its root and nothing else.
- **Capacity.** A limit below the branches of the batch (64 KiB of 74 KiB) gained about as
  much as a limit above them.

### Sessions kept over batches

`measure <bytes> kept` keeps one session per arm over the 50 batches of a case, each batch
with new ranges, as a long-lived reader would. The arms are a session without a cache, read
through `try_visit_ranges`, and `Branches` sessions with limits of 4 KiB, 16 KiB, 64 KiB, 1 MiB
and 16 MiB, read through `try_visit_ranges_cached`; each with `Given` and with `Auto` and the
bridge. A case is a layout, a range length, a degree of 1 or 16 and 16, 64 or 256 ranges. All
arms answer the same batch one after the other, and the first arm moves by one from batch to
batch. Cold, the files of the store are dropped before every trial; the session keeps its
branches.

The hit rates of this part and the next two are derived, because the runs were made before
the session counted the probes of a scan: a batch needs its scans times the branch levels
below the root (4 with 8-byte values, 3 with the larger ones), and the branches it did not
admit to the cache it already had. The example now writes the `hits` and `misses` of
`scan_cache_stats`, and the summaries use them where a run has them; see
[Counted hit rates](#counted-hit-rates) for how the two differ.

```sh
target/release/examples/multi_range /tmp/multi-range measure 8 kept > /tmp/kept.csv
target/release/lab summary multi-range-kept < /tmp/kept.csv
target/release/lab summary multi-range-break-even < /tmp/kept.csv
```

`multi-range-kept` prints for every arm what its cache held, the hit rate over all batches
and over the last ten, the pages read, and the median and the 95th percentile of the batch
time. `multi-range-break-even` prints the time of every limit as a ratio to the session
without a cache, the ratio of the 95th percentiles in brackets. One run each with values of
8 bytes, 256 bytes, 1 KiB and 4 KiB is stored as `measurements/multi-range-kept-<bytes>.csv.gz`.
The run with 4 KiB has batches of 16 and 64 ranges only: a batch of 256 long ranges reads a
quarter of a gibibyte. With 8-byte values and `Given`:

Values of 8 bytes, page cache warm, schedule given

| layout | keys per range | degree | ranges | none ms | 4 KiB | 16 KiB | 64 KiB | 1 MiB | 16 MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| dense | 16 | 1 | 16 | 0.048 | 0.50 (0.60) | 0.49 (0.54) | 0.48 (0.49) | 0.47 (0.53) | 0.47 (0.52) |
| dense | 16 | 1 | 64 | 0.188 | 0.48 (0.44) | 0.44 (0.38) | 0.45 (0.39) | 0.45 (0.41) | 0.46 (0.45) |
| dense | 16 | 1 | 256 | 0.760 | 0.44 (0.50) | 0.45 (0.51) | 0.46 (0.56) | 0.47 (0.53) | 0.45 (0.51) |
| dense | 16 | 16 | 16 | 0.049 | 0.50 (0.44) | 0.46 (0.54) | 0.46 (0.46) | 0.46 (0.52) | 0.47 (0.55) |
| dense | 16 | 16 | 64 | 0.190 | 0.42 (0.51) | 0.43 (0.55) | 0.42 (0.53) | 0.42 (0.38) | 0.43 (0.38) |
| dense | 16 | 16 | 256 | 0.731 | 0.42 (0.38) | 0.42 (0.42) | 0.41 (0.36) | 0.41 (0.37) | 0.41 (0.37) |
| dense | 1024 | 1 | 16 | 0.216 | 0.97 (0.59) | 0.96 (0.63) | 0.94 (0.61) | 0.95 (0.75) | 0.93 (0.96) |
| dense | 1024 | 1 | 64 | 0.873 | 0.93 (0.95) | 0.93 (1.01) | 0.92 (0.91) | 0.91 (0.91) | 0.92 (0.99) |
| dense | 1024 | 1 | 256 | 3.751 | 0.97 (1.10) | 0.93 (0.83) | 0.92 (0.99) | 0.91 (1.04) | 0.93 (1.13) |
| dense | 1024 | 16 | 16 | 0.207 | 0.90 (0.91) | 0.90 (0.96) | 0.90 (0.83) | 0.89 (1.02) | 0.88 (0.83) |
| dense | 1024 | 16 | 64 | 0.827 | 0.90 (0.69) | 0.92 (0.81) | 0.90 (0.78) | 0.90 (0.72) | 0.89 (0.77) |
| dense | 1024 | 16 | 256 | 3.348 | 0.91 (0.87) | 0.88 (0.92) | 0.87 (0.83) | 0.88 (0.86) | 0.88 (0.81) |
| scattered | 16 | 1 | 16 | 0.066 | 1.05 (1.25) | 1.03 (1.23) | 0.92 (1.12) | 0.84 (1.05) | 0.88 (0.84) |
| scattered | 16 | 1 | 64 | 0.249 | 0.93 (0.92) | 0.98 (1.03) | 0.91 (0.93) | 0.81 (0.80) | 0.80 (0.82) |
| scattered | 16 | 1 | 256 | 1.534 | 0.90 (0.88) | 0.85 (0.81) | 0.86 (0.83) | 0.79 (0.67) | 0.74 (0.71) |
| scattered | 16 | 16 | 16 | 0.049 | 0.49 (0.57) | 0.47 (0.55) | 0.47 (0.52) | 0.46 (0.53) | 0.47 (0.54) |
| scattered | 16 | 16 | 64 | 0.227 | 0.50 (0.60) | 0.47 (0.51) | 0.45 (0.51) | 0.48 (0.57) | 0.46 (0.52) |
| scattered | 16 | 16 | 256 | 1.035 | 0.69 (0.70) | 0.47 (0.48) | 0.47 (0.42) | 0.48 (0.47) | 0.46 (0.40) |
| scattered | 1024 | 1 | 16 | 0.306 | 1.00 (1.12) | 0.98 (1.22) | 0.95 (1.39) | 0.98 (0.99) | 0.94 (1.40) |
| scattered | 1024 | 1 | 64 | 1.000 | 0.96 (0.87) | 0.98 (0.86) | 0.96 (0.89) | 0.94 (0.85) | 0.96 (0.81) |
| scattered | 1024 | 1 | 256 | 4.214 | 0.98 (1.51) | 0.96 (0.97) | 0.97 (1.10) | 0.91 (1.25) | 0.94 (0.92) |
| scattered | 1024 | 16 | 16 | 0.304 | 0.91 (1.93) | 0.95 (0.96) | 0.89 (0.97) | 0.90 (0.93) | 0.97 (1.16) |
| scattered | 1024 | 16 | 64 | 1.081 | 0.89 (0.80) | 0.88 (0.74) | 0.89 (0.80) | 0.87 (0.71) | 0.88 (0.70) |
| scattered | 1024 | 16 | 256 | 4.170 | 0.97 (0.95) | 0.93 (1.22) | 0.90 (1.17) | 0.90 (1.15) | 0.90 (1.05) |

Values of 8 bytes, page cache cold, schedule given

| layout | keys per range | degree | ranges | none ms | 4 KiB | 16 KiB | 64 KiB | 1 MiB | 16 MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| dense | 16 | 1 | 16 | 1.484 | 0.80 (0.85) | 0.86 (0.77) | 0.77 (0.84) | 0.80 (0.96) | 0.77 (0.76) |
| dense | 16 | 1 | 64 | 2.182 | 0.88 (0.86) | 0.76 (0.97) | 0.76 (1.09) | 0.78 (0.98) | 0.80 (1.01) |
| dense | 16 | 1 | 256 | 3.392 | 0.86 (0.73) | 0.79 (1.17) | 0.80 (0.78) | 0.75 (0.79) | 0.76 (0.77) |
| dense | 16 | 16 | 16 | 1.666 | 0.89 (0.78) | 0.78 (0.81) | 0.77 (0.79) | 0.80 (0.67) | 0.76 (0.72) |
| dense | 16 | 16 | 64 | 2.080 | 0.83 (1.20) | 0.78 (0.77) | 0.78 (0.76) | 0.72 (0.66) | 0.74 (0.72) |
| dense | 16 | 16 | 256 | 2.779 | 0.66 (0.65) | 0.65 (0.68) | 0.67 (0.79) | 0.66 (0.77) | 0.63 (0.73) |
| dense | 1024 | 1 | 16 | 3.067 | 1.02 (0.68) | 1.00 (0.57) | 1.00 (0.80) | 1.03 (0.75) | 0.98 (0.81) |
| dense | 1024 | 1 | 64 | 11.018 | 0.99 (1.09) | 0.98 (1.06) | 0.99 (1.46) | 1.04 (1.28) | 0.99 (1.12) |
| dense | 1024 | 1 | 256 | 26.081 | 0.99 (0.90) | 1.04 (1.03) | 1.01 (0.91) | 1.00 (0.97) | 1.03 (1.02) |
| dense | 1024 | 16 | 16 | 1.488 | 1.03 (0.80) | 0.86 (0.74) | 0.86 (0.84) | 1.00 (0.82) | 0.87 (0.78) |
| dense | 1024 | 16 | 64 | 2.424 | 0.93 (1.13) | 0.90 (1.96) | 0.87 (0.89) | 0.91 (0.88) | 0.91 (0.73) |
| dense | 1024 | 16 | 256 | 7.310 | 0.91 (1.02) | 0.85 (0.97) | 0.89 (0.85) | 0.88 (0.97) | 0.86 (0.84) |
| scattered | 16 | 1 | 16 | 13.045 | 1.11 (0.86) | 1.01 (0.85) | 0.98 (0.83) | 0.88 (0.76) | 0.87 (0.74) |
| scattered | 16 | 1 | 64 | 83.490 | 0.94 (0.98) | 0.99 (1.04) | 1.02 (0.99) | 0.90 (0.95) | 0.94 (0.89) |
| scattered | 16 | 1 | 256 | 236.143 | 0.87 (1.03) | 1.00 (1.10) | 0.93 (1.03) | 0.87 (0.95) | 0.74 (1.00) |
| scattered | 16 | 16 | 16 | 1.057 | 0.78 (1.10) | 0.71 (0.86) | 0.83 (0.97) | 0.84 (0.89) | 0.74 (0.93) |
| scattered | 16 | 16 | 64 | 5.857 | 0.91 (1.18) | 0.93 (0.99) | 0.80 (0.78) | 0.80 (0.75) | 0.90 (3.04) |
| scattered | 16 | 16 | 256 | 17.066 | 0.98 (0.81) | 0.94 (0.65) | 0.98 (0.67) | 0.87 (0.70) | 0.89 (0.70) |
| scattered | 1024 | 1 | 16 | 14.898 | 1.06 (1.11) | 1.02 (0.97) | 0.99 (1.65) | 1.02 (1.03) | 0.99 (0.96) |
| scattered | 1024 | 1 | 64 | 72.945 | 0.97 (1.11) | 0.93 (0.94) | 1.01 (1.15) | 0.91 (1.06) | 0.99 (0.96) |
| scattered | 1024 | 1 | 256 | 197.461 | 1.07 (1.18) | 1.13 (1.20) | 1.01 (1.30) | 1.02 (1.17) | 0.99 (1.09) |
| scattered | 1024 | 16 | 16 | 1.667 | 0.91 (0.96) | 0.92 (1.04) | 0.86 (0.86) | 0.89 (0.94) | 0.87 (0.90) |
| scattered | 1024 | 16 | 64 | 6.588 | 1.02 (1.14) | 0.98 (0.63) | 0.98 (0.60) | 0.95 (0.67) | 0.95 (0.71) |
| scattered | 1024 | 16 | 256 | 36.115 | 0.91 (0.85) | 0.93 (1.04) | 0.94 (0.98) | 0.88 (0.92) | 0.94 (0.84) |

### Kept sessions in the steady state

In 50 batches of scattered ranges the larger caches were still filling. `measure <bytes>
steady` runs 400 batches of the case where a cache fills slowest, scattered ranges that share
nothing, with 16 and with 256 ranges; cold, with the short ranges only.
`lab summary multi-range-steady` cuts the batches of a case into four quarters and prints the
hit rate and the time against the session without a cache for each, with the batch by which
the cache held 98 % of the most it came to hold. One run each with 8 bytes, 256 bytes and
1 KiB, stored as `measurements/multi-range-steady-<bytes>.csv.gz`. Ranges of 16 keys:

Values of 8 bytes, page cache warm, schedule given

| keys per range | ranges | limit | held | filled by batch | hit rate, Q1 | ratio, Q1 | hit rate, Q2 | ratio, Q2 | hit rate, Q3 | ratio, Q3 | hit rate, Q4 | ratio, Q4 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 16 | 4 KiB | 4 KiB | 1 of 400 | 0.16 | 1.00 | 0.16 | 0.96 | 0.16 | 0.94 | 0.16 | 0.98 |
| 16 | 16 | 16 KiB | 16 KiB | 3 of 400 | 0.33 | 0.94 | 0.33 | 0.99 | 0.33 | 0.98 | 0.33 | 1.01 |
| 16 | 16 | 64 KiB | 64 KiB | 15 of 400 | 0.49 | 0.89 | 0.49 | 0.95 | 0.49 | 0.97 | 0.50 | 0.97 |
| 16 | 16 | 1 MiB | 812 KiB | 388 of 400 | 0.62 | 0.86 | 0.76 | 0.80 | 0.80 | 0.83 | 0.82 | 0.84 |
| 16 | 16 | 16 MiB | 812 KiB | 388 of 400 | 0.62 | 0.84 | 0.76 | 0.79 | 0.80 | 0.83 | 0.82 | 0.82 |
| 16 | 256 | 4 KiB | 4 KiB | 2 of 400 | 0.17 | 0.94 | 0.18 | 0.93 | 0.17 | 0.92 | 0.17 | 0.92 |
| 16 | 256 | 16 KiB | 16 KiB | 1 of 400 | 0.32 | 0.91 | 0.32 | 0.91 | 0.32 | 0.88 | 0.32 | 0.93 |
| 16 | 256 | 64 KiB | 64 KiB | 1 of 400 | 0.47 | 0.88 | 0.47 | 0.96 | 0.47 | 0.91 | 0.46 | 0.98 |
| 16 | 256 | 1 MiB | 1024 KiB | 34 of 400 | 0.81 | 0.80 | 0.84 | 0.82 | 0.84 | 0.80 | 0.84 | 0.83 |
| 16 | 256 | 16 MiB | 2214 KiB | 240 of 400 | 0.86 | 0.76 | 0.97 | 0.74 | 0.99 | 0.72 | 1.00 | 0.75 |

- **All branches.** The branches of the store are 2.2 MiB with 8-byte values (6 % of 34 MiB)
  and 130 KiB with 256 bytes and with 1 KiB. A limit above that reached a hit rate of 1.00:
  by batch 240 with 256 ranges a batch and 8-byte values, by batch 14 with the larger values.
  With 16 ranges a batch and 8-byte values, 400 batches were not enough: 0.82, still filling.
- **What a full cache gives.** With scattered ranges of 16 keys, warm: 0.75 of the time
  without a cache for 8-byte values, 0.88 to 0.91 for 256 bytes, 0.92 to 1.02 for 1 KiB.
  That is less than for dense ranges (0.41 to 0.50 with 8 bytes), where the leaves the
  ranges end in are near each other too.
- **A limit below the branches** is steady from its first batches, at a hit rate it keeps:
  with 256 ranges and 8-byte values 0.17 at 4 KiB, 0.32 at 16 KiB, 0.47 at 64 KiB, 0.84 at
  1 MiB, for 0.92, 0.93, 0.98 and 0.83 of the time. Below about half of the branches the gain
  is not apart from the noise.
- **Cold, few ranges.** With 16 ranges a batch a full cache took 0.70 to 0.78 cold at every
  value size: the batch reads few pages, and the branches are a share of them. With 256
  ranges the cold ratios of the larger values are within the noise.
- **Long ranges.** 0.94 to 1.03 in the last quarter, at every limit and value size.

### When the branch cache pays

From the kept sessions, as the median batch time against the session without a cache. A
ratio within 0.9 to 1.1 is not a finding: arms that differ in nothing moved that much.

| Condition | Effect on the gain |
| --- | --- |
| Schedule | `Given` gains. `Auto` with the bridge stayed within 0.91 to 1.14 where it joins ranges, and gains like `Given` where it cannot |
| Keys per range | 16 keys gain; 1024 keys with 8-byte values stayed at 0.87 to 1.00 |
| Value size | 8 bytes: 0.41 to 0.50 for dense ranges of 16 keys, warm. 256 bytes: 0.84 to 0.95. 1 KiB: 0.93 to 0.99. 4 KiB: 0.92 to 1.02 |
| Layout | dense ranges share their branches: hit rate 0.93 to 1.00 at every limit. Scattered: 0.15 to 0.98, by limit and ranges |
| Limit, dense | 4 KiB gained as much as 16 MiB |
| Limit, scattered | with 8-byte values, 16-key ranges of degree 1, warm: 0.90 to 1.05 at 4 KiB, 0.79 to 0.84 at 1 MiB, 0.74 to 0.88 at 16 MiB |
| Ranges in a batch | scattered, at 16 MiB: 0.88 with 16 ranges, 0.80 with 64, 0.74 with 256. Dense: the same at every count |
| Degree | with `Given`, overlapping ranges gain like touching ones: the scans are as many |
| Cache state | cold, dense ranges of 16 keys with 8-byte values: 0.63 to 0.89. Elsewhere cold ratios are within the noise |

- **Break-even.** No limit made a case slower beyond the noise: the worst median was 1.14, for
  a schedule that gains nothing. The cache pays where a batch makes many scans whose time is
  mostly the descent: one scan per range, short ranges, small values. There a limit of 4 KiB is
  enough when the ranges lie together. When they are scattered, the limit has to be near all
  the branches of the store, 2.2 MiB of a 34 MiB store with 8-byte values, and half of that
  gains little.
- **Pages read.** The cache barely changes them: 4180 without a cache and 4064 with 16 MiB for
  256 scattered ranges of 16 keys, cold. Branches are few beside the leaves, so the gain is in
  decoding, not in I/O.
- **95th percentile.** It follows the median where the gain is clear (0.36 to 0.60 for dense
  ranges of 16 keys with 8-byte values, warm). Elsewhere it moved between 0.32 and 3.04 with 50
  batches a case, and says nothing.
- **Filling.** With scattered ranges the cache was still growing after 50 batches: 1.2 MiB
  held of a limit of 16 MiB, and a hit rate of 0.65 to 0.98 over the last ten batches. The
  steady state is in the part before this one.
- **4 KiB values.** No limit and no schedule left the noise warm: 0.92 to 1.04. Cold, `Auto`
  with the bridge on dense ranges of 16 keys took 0.81 to 1.02.
- **Memory.** A limit counts the encoded bytes of the pages, and the heap is more; see
  [Heap of the caches](#heap-of-the-caches).

The four parts that follow were measured with the library at `fb0b08d`.

### Counted hit rates

`ReadSession::scan_cache_stats` counts the branch probes of the descents of cached scans.
`measure <bytes> kept` and `steady` write them per trial, and `multi-range-kept` and
`multi-range-steady` use them where the run has them; each report ends with a line that says
whether its rates are counted or derived. `lab summary multi-range-hit-rates` prints both for
a run that has the counts. Two runs were repeated with them, 8-byte values kept and 1 KiB
values steady, stored as `measurements/multi-range-kept-8-counted.csv.gz` and
`measurements/multi-range-steady-1024-counted.csv.gz`.

- **The two differ by the root.** A descent probes the root and one branch on each level
  below it. The session holds the root from its start, so that probe always hits, and the
  derived rate left it out. In all 540 arms of the two runs
  `counted = (derived · levels + 1) / (levels + 1)`, to the last digit, and the counted misses
  are the admissions the derived rate was made from.
- **Size of the difference.** Up to 0.17 with four levels and 0.19 with three; the counted
  rate is the higher one. A derived 0.17 is a counted 0.34, a derived 0.84 a counted 0.87.
- **Which to read.** The counted rate is what the library reports and what the
  [cost model](cache-cost-model.md) uses. The derived rate says how much of the cache beyond
  the root was of use. The tables above stay as they were measured, derived.

### Leaf memos

`try_visit_range_memoized` reads a range through a caller's `ScanMemo`, which keeps decoded
leaves. A leaf is reused only when the bytes just read equal the bytes the memo holds, so
the memo saves decoding and never a read, and it can pay only when leaves come again.
`measure <bytes> memo` keeps sessions over 48 batches of 64 ranges that come from a pool of
one batch, of eight in turn, or are new every time. The arms answer each batch one after the
other, rotated: no cache and a branch cache of 16 MiB, both with `Given`, which lends the
rows as the memo does, and memos of 1 MiB, 16 MiB and 256 MiB. Cold, with the short ranges
only.

```sh
target/release/examples/multi_range /tmp/multi-range measure 1024 memo > /tmp/memo.csv
target/release/lab summary multi-range-memo < /tmp/memo.csv
```

A cell is the median batch time over the second half of the batches as a ratio to the
session without a cache; for a memo, with what it held at the end and the leaves it reused
in a batch. One run each with 8 bytes, 256 bytes, 1 KiB and 4 KiB, stored as
`measurements/multi-range-memo-<bytes>.csv`. With 1 KiB values:

Values of 1024 bytes, page cache warm

| layout | keys per range | batches | none ms | branches | 1m | 16m | 256m |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| dense | 16 | the same batch | 2.102 | 0.95 | 0.70 (1014 KiB, 63 leaves) | 0.25 (1046 KiB, 128 leaves) | 0.26 (1046 KiB, 128 leaves) |
| dense | 16 | 8 batches in turn | 2.079 | 0.94 | 0.69 (1014 KiB, 63 leaves) | 0.26 (8365 KiB, 128 leaves) | 0.26 (8365 KiB, 128 leaves) |
| dense | 16 | new every time | 2.114 | 0.97 | 0.71 (1014 KiB, 63 leaves) | 0.71 (16374 KiB, 63 leaves) | 0.93 (41676 KiB, 63 leaves) |
| dense | 256 | the same batch | 17.590 | 1.03 | 1.06 (1014 KiB, 5 leaves) | 1.10 (16375 KiB, 63 leaves) | 0.30 (16488 KiB, 1088 leaves) |
| dense | 256 | 8 batches in turn | 18.123 | 0.96 | 1.01 (1014 KiB, 6 leaves) | 1.07 (16375 KiB, 63 leaves) | 0.29 (94194 KiB, 1088 leaves) |
| dense | 256 | new every time | 17.186 | 0.99 | 1.11 (1014 KiB, 7 leaves) | 1.12 (16375 KiB, 63 leaves) | 0.32 (238456 KiB, 1088 leaves) |
| scattered | 16 | the same batch | 2.157 | 0.95 | 1.12 (1014 KiB, 0 leaves) | 0.32 (1979 KiB, 123 leaves) | 0.32 (1979 KiB, 123 leaves) |
| scattered | 16 | 8 batches in turn | 2.463 | 1.06 | 1.16 (1014 KiB, 0 leaves) | 0.33 (15731 KiB, 125 leaves) | 0.31 (15731 KiB, 125 leaves) |
| scattered | 16 | new every time | 2.186 | 0.98 | 1.11 (1014 KiB, 0 leaves) | 1.07 (16374 KiB, 6 leaves) | 0.97 (80726 KiB, 29 leaves) |
| scattered | 256 | the same batch | 17.884 | 0.99 | 1.02 (1014 KiB, 0 leaves) | 1.12 (16374 KiB, 0 leaves) | 0.28 (17452 KiB, 1085 leaves) |
| scattered | 256 | 8 batches in turn | 17.278 | 1.00 | 1.06 (1014 KiB, 0 leaves) | 1.13 (16374 KiB, 21 leaves) | 0.28 (112556 KiB, 1085 leaves) |
| scattered | 256 | new every time | 17.838 | 1.00 | 1.08 (1014 KiB, 0 leaves) | 1.13 (16374 KiB, 31 leaves) | 0.49 (245957 KiB, 990 leaves) |

- **Large values that recur.** Where the memo held what recurs, a batch took 0.23 to 0.33 of
  the time with values of 1 KiB and 4 KiB and 0.42 to 0.49 with 256 bytes, in both layouts
  and both range lengths. The branch cache gave 0.85 to 1.06 there.
- **A memo that reuses nothing** costs: 1.02 to 1.44 with values of 256 bytes and above,
  where it was smaller than what recurs or where nothing recurs. It copies every leaf it
  reads and evicts it unused.
- **Small values.** With 8-byte values a recurring batch of 16-key ranges took 0.88 to 0.95,
  and ranges of 1024 keys took 2.03 to 3.76 times as long as without a memo, reused or not.
  The memoized scan reads every leaf by itself, where the other scans read several leaves in
  one window; with small values that costs more than the decoding saved.
- **"New every time" can recur.** Dense batches of long ranges share leaves from batch to
  batch: a memo of 256 MiB reused 1088 leaves a batch there and took 0.32 with 1 KiB values.
- **Cold.** The ratios follow the way of reading, not the memo: scattered ranges of 16 keys
  with 8-byte values took 0.59 to 0.66 whether the memo reused 124 leaves a batch or two, and
  dense ranges with 256-byte values took 1.59 to 2.26.
- **What it holds.** Up to its limit and not above it in any row: 256 MiB with 4 KiB values.

### Heap of the caches

The limits of `Branches` and of `ScanMemo` count encoded bytes, and both hold decoded pages.
`cache_memory` fills each on stores that differ in the key type, the value size and the
number of rows, and counts the heap the cache added with a counting allocator: as the bytes
asked for, and as the bytes the system allocator gave.

```sh
target/release/examples/cache_memory /tmp/cache-memory > /tmp/cache_memory.csv
target/release/lab summary cache-memory < /tmp/cache_memory.csv
```

One run of 48 stores, stored as `measurements/cache-memory.csv`. A branch cache that holds
every branch of a store of 2 million rows with 8-byte values:

| Key | Pages | Encoded per page | Heap per page | Heap / encoded |
| --- | ---: | ---: | ---: | ---: |
| `u64` | 8739 | 122 | 372 | 3.05 |
| text, 16 bytes | 8739 | 346 | 1012 | 2.92 |
| text, 64 bytes | 8739 | 1115 | 1779 | 1.60 |
| text, 12 to 75 bytes | 8739 | 787 | 1444 | 1.84 |

- **The heap follows the links, not the encoded bytes.** 116 bytes a page and, for each of
  its 16 links, the link and the heap of its key give 372, 1012 and 1780 bytes for the first
  three rows. The ratio to the encoded size falls as keys grow, from 3.05 to 1.60.
- **The value size does not enter.** Branches hold keys only: the heap per page of a key
  type was within 3 % from 8 bytes to 4 KiB, for stores of the same number of rows.
- **Small caches cost more per byte.** With 17 branches, 6.0 to 7.5 times the encoded size
  for `u64` keys: the tables of the cache are part of the heap.
- **Leaf memo.** 2.01 to 2.25 times its encoded bytes for values of 256 bytes and above: it
  keeps a leaf encoded, to compare, and decoded. With 8-byte values, held as byte strings,
  6.2 to 6.6 times for `u64` keys and 3.0 times for keys of 64 bytes.
- **Asked and given.** The allocator gave 2 % to 16 % more than was asked for in the branch
  caches of the table.

The numbers are those of this allocator. A value type that holds its bytes inline takes less
in a memo than the byte strings of this run.

From `5ffd6a0` a session can also be given a budget of decoded bytes, `configure_cache` with
a `MemoryBudget` and a `Sizing`. That budget charges a page, its vector and the heap the
caller reports for its keys and values. Of the 372 bytes a page of `u64` keys above, that is
the 256 bytes of its links and the page; the tables of the cache and the rounding of the
allocator stay outside it, as its documentation says. This run did not use that budget.

### The copy on a hit

At `fb0b08d`, where the runs of this part were made, a session gave the scan a copy of all
the links of a branch on every hit. The library has changed since: from `5c08e9e` a hit lends
the held branch and copies only the links the range spans, which is the change measured
below. Its own measurement is in
[Borrowing cached branches](../../docs/pinned-scans.md#borrowing-cached-branches). The two
measurements here were made apart from it, at the earlier revision, and take the step apart.

`branch_copy` times the step alone, outside the library, on 65536 branches of 16 links in a
scattered order, four ways: copy every link; copy the one link used; share the links behind
a counted pointer; borrow. One run, stored as `measurements/branch-copy.csv`:

```sh
target/release/examples/branch_copy > /tmp/branch_copy.csv
target/release/lab summary branch-copy < /tmp/branch_copy.csv
```

| key | way | ns per hit | least | most | beyond borrow |
| --- | --- | ---: | ---: | ---: | ---: |
| u64 | copy-all | 75.9 | 73.2 | 88.3 | +34.3 |
| u64 | copy-used | 38.4 | 35.8 | 44.0 | -3.2 |
| u64 | share | 47.7 | 44.2 | 54.5 | +6.1 |
| u64 | borrow | 41.6 | 39.3 | 67.1 | +0.0 |
| text-16 | copy-all | 525.3 | 503.3 | 554.4 | +307.3 |
| text-16 | copy-used | 329.2 | 318.2 | 354.5 | +111.2 |
| text-16 | share | 211.7 | 207.2 | 233.2 | -6.3 |
| text-16 | borrow | 218.0 | 214.4 | 241.5 | +0.0 |
| text-64 | copy-all | 608.8 | 592.5 | 632.7 | +333.0 |
| text-64 | copy-used | 351.5 | 328.3 | 371.9 | +75.7 |
| text-64 | share | 290.6 | 272.1 | 357.3 | +14.8 |
| text-64 | borrow | 275.8 | 255.8 | 326.2 | +0.0 |

The second measurement is in the library: a copy of it outside this repository in which a
hit copies only the links the range spans, against the library as it is, on the same store
in the same process, the arms taking turns within every batch of 256 ranges. Two runs:

| Keys | Keys per range | Branch cache / no cache | Links used / all links |
| --- | ---: | ---: | ---: |
| `u64`, dense | 1 | 0.25 to 0.26 | 1.04 to 1.05 |
| `u64`, dense | 16 | 0.43 to 0.46 | 1.01 to 1.02 |
| `u64`, scattered | 1 | 0.48 to 0.51 | 1.00 to 1.02 |
| `u64`, scattered | 16 | 0.64 to 0.71 | 0.97 to 0.99 |
| `u64` | 1024 | 0.89 to 0.94 | 1.00 to 1.01 |
| text of 16 bytes, dense | 1 | 0.54 to 0.56 | 0.53 |
| text of 16 bytes, dense | 16 | 0.66 to 0.71 | 0.65 to 0.72 |
| text of 16 bytes, scattered | 1 | 0.63 to 0.66 | 0.64 |
| text of 16 bytes, scattered | 16 | 0.77 to 0.80 | 0.78 to 0.79 |

- **Integer keys: the copy is not a cost that shows.** Copying one link instead of sixteen
  changed nothing beyond the spread. The copy of a branch of `u64` keys is one allocation and
  256 bytes; the changed library still allocates. `branch_copy` puts the whole copy at 34 ns
  a hit beyond borrowing, which for five probes is 170 ns of a scan that took 500 ns to
  3.7 µs here: an upper bound of what borrowing or sharing could save, reached only if the
  allocation is the whole of it.
- **Text keys: the copy is most of a hit.** A copy of a branch allocates for every key.
  Copying only the links used took 0.53 to 0.79 of the time of the scan, and `branch_copy`
  puts the copy at 307 ns a hit beyond borrowing, against 111 ns for one link and nothing
  for sharing.
- **What the change needs.** Copying the links used needs no other type for a held branch.
  Sharing or borrowing avoids the last allocation too, which matters for keys that own heap.
- **Agreement with the library's measurement.** For text keys and ranges of one key the
  library reports 0.47 to 0.51 of the earlier time where the branches stay held; this run
  has 0.53 for dense ranges and 0.64 for scattered ones.
- **A pitfall of the comparison.** A first run gave the changed library a copy of the store
  in another file; it came out 7 % to 35 % slower with integer keys. With both on the same
  file the difference went away. The table is of the runs on the same file.

A [cost model](cache-cost-model.md) for choosing between no cache, a branch cache and a leaf
memo from these measurements is proposed apart from this report.

### Leaves in the session's pool

From `6bc41f2` a session whose policy is `All` keeps decoded leaves in its pool, and
`try_visit_range_borrowed` lends their rows to the scan. A leaf that is held is neither read
nor decoded. `AdaptiveRanges` (`6f51e0a`, calibrated from `b0f3c10`) chooses for every range
between a scan without a cache, the branch cache and the pool of leaves.

```sh
target/release/examples/multi_range "$dir" measure 1024 pool > /tmp/pool.csv
target/release/lab summary multi-range-pool < /tmp/pool.csv
```

The batches are those of the memo run: 64 ranges, read 48 times out of a pool of one batch,
of eight, or new every time. One run per value size with the library at `b0f3c10`, stored as
`measurements/multi-range-pool-<bytes>.csv.gz`. The ratios are to the session without a
cache, over the second half of the batches, warm.

| values | keys per range | batches | leaves in the pool, 256 MiB | leaf memo, 256 MiB | leaves in the pool, 1 MiB |
| --- | ---: | --- | ---: | ---: | ---: |
| 8 bytes | 16 | recurring | 0.08 to 0.19 | 0.83 to 1.00 | 0.08 to 0.20 |
| 8 bytes | 1024 | recurring | 0.28 to 0.71 | 2.09 to 2.65 | 0.30 to 1.59 |
| 8 bytes | 1024 | new | 1.50 to 1.64 | 3.21 to 3.32 | 1.67 to 1.78 |
| 256 bytes | 16 and 256 | recurring | 0.06 to 0.12 | 0.42 to 0.48 | 0.06 to 1.17 |
| 1 KiB | 16 and 256 | recurring | 0.02 to 0.05 | 0.26 to 0.36 | 0.54 to 1.06 |
| 4 KiB | 16 | recurring | 0.01 | 0.19 to 0.24 | 0.90 to 1.04 |
| 256 bytes to 4 KiB | 16 | new | 0.64 to 0.86 | 0.90 to 0.96 | 0.53 to 1.17 |

- **Where the ranges come again and fit, the pool is the fastest reader measured here.** It
  takes a tenth to a fifth of the memo's time, since a memo still reads the bytes of a leaf
  to compare them. Cold, a recurring batch takes 0.00 to 0.02 of the time without a cache,
  because nothing is read.
- **Long ranges of small values.** The memo reads leaf by leaf and is two to three times
  slower; the borrowed scan reads through the window and is not. With new ranges it is
  still 1.50 to 1.78 times slower than no cache: every leaf is admitted, and none comes
  again.
- **A pool that is too small** costs 1.00 to 1.17 where nothing fits (1 MiB against 256-key
  ranges of 256 bytes and more).
- **"New" is not always new.** With 1 KiB values and 256 keys the pool of 256 MiB reads new
  batches in 0.05 to 0.13: after some batches it holds 233 MiB of a store of 258 MiB.
- **Through a `Branches` session** the borrowed scan is the cached scan: 0.42 to 1.09
  against 0.41 to 1.04 over all warm cases.

The adaptive dispatcher was given no costs at all: every `RangeCosts` field zero, a budget of
256 MiB, calibration with weight 1/4. It learns the decoding time and the sizes itself; the
costs of a descent, a probe and a fill are the caller's to give, and with zero the branch
path is never chosen.

| batches | history 64, every scan measured | history 512, every scan | history 512, one scan in 8 |
| --- | ---: | ---: | ---: |
| dense, the same batch | 0.01 to 0.43 | 0.01 to 0.44 | 0.01 to 0.43 |
| dense, 8 batches in turn | 0.99 to 1.42 | 0.01 to 0.89 | 0.01 to 0.88 |
| scattered, the same batch | 1.06 to 1.87 | 1.06 to 1.82 | 0.01 to 0.42 |
| scattered, 8 batches in turn | 0.99 to 1.42 | 0.04 to 1.99 | 0.02 to 1.23 |
| new, 16 keys, 8-byte values | 1.19 to 1.24 | 1.19 to 1.31 | 1.10 to 1.19 |
| new, 1024 keys, 8-byte values | 1.54 to 1.56 | 1.56 to 1.58 | 1.19 to 1.24 |
| new, values of 256 bytes and more | 0.97 to 1.09 | 0.96 to 1.12 | 0.99 to 1.14 |

- **Dense batches that recur** are read as by the fixed pool, once the history is as long
  as the recurrence. A history of 64 ranges does not see a batch that returns after 512.
- **Scattered batches that recur, every scan measured:** 58 to 62 of the 64 ranges of a
  batch go by the leaf path, and the batch is slower than without a cache. While a pool
  fills, every probe misses, the smoothed hit fraction falls towards zero, the forecast
  saving with it, and the dispatcher leaves the leaf path before the ranges return. A
  change of path empties the pool. Measuring one scan in eight lets the fraction fall more
  slowly, which is why that column works for one batch and only partly for eight.
- **The dispatcher itself** costs 10 to 31 % on ranges of 16 keys with small values, where
  a scan takes 3 to 5 µs, and up to 58 % on long ranges when it measures every scan. From
  256 bytes a value it is within 14 %.

### Ranges that change on the way

```sh
target/release/examples/multi_range "$dir" measure 1024 shift > /tmp/shift.csv
target/release/lab summary multi-range-shift < /tmp/shift.csv
```

Two sequences of 48 batches of 64 ranges, warm, with the library at `bdd650b`; one run,
stored as `measurements/multi-range-shift-<bytes>.csv`:

- `shift`: the same dense batch 16 times, 16 batches of new scattered ranges, the first
  batch 16 times again.
- `hot`: every batch has 56 ranges out of a fixed set of 64 scattered ones and 8 new ones.

Two dispatchers: one told nothing, as above with a history of 512 and one scan in eight
measured; one that is also given a prior of branch hits (`with_branch_prior`, `bdd650b`)
with the branch pages of each level, and the cost of a descent. That cost is measured by
the program at its start, as the time a full branch cache saves a scattered scan, and was
2.0 to 8.7 µs (84 µs for 256 keys of 4 KiB, and 0 for 16 keys of 4 KiB, where the prior
then changes nothing). Ranges of 16
keys, ratios to no cache:

| values | sequence | batches | branches | leaves, 256 MiB | told nothing | with the prior |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| 8 bytes | shift | hot | 0.39 | 0.09 | 0.29 | 0.65 |
| 8 bytes | shift | new | 0.81 | 0.91 | 1.05 | 1.03 |
| 8 bytes | shift | hot again | 0.49 | 0.10 | 0.36 | 0.76 |
| 8 bytes | hot | last 32 | 0.59 | 0.24 | 1.26 | 0.83 |
| 256 bytes | shift | hot | 0.86 | 0.06 | 0.13 | 0.97 |
| 256 bytes | shift | new | 0.90 | 1.13 | 1.08 | 0.98 |
| 256 bytes | shift | hot again | 0.82 | 0.06 | 0.14 | 0.92 |
| 256 bytes | hot | last 32 | 0.84 | 0.21 | 1.18 | 0.95 |
| 1 KiB | shift | hot | 0.87 | 0.02 | 0.04 | 0.83 |
| 1 KiB | shift | new | 0.91 | 1.16 | 0.99 | 0.96 |
| 1 KiB | shift | hot again | 0.77 | 0.02 | 0.04 | 1.00 |
| 1 KiB | hot | last 32 | 1.09 | 0.16 | 1.08 | 1.04 |

- **A change of concentration is followed** by the dispatcher that is told nothing: it
  reads the hot batch by leaves (59 to 62 of 64 ranges), the new ranges without a cache,
  and the hot batch by leaves again. On the way back it pays to refill, since leaving the
  leaf path emptied the pool.
- **A partly hot batch is not.** 51 to 55 of its 64 ranges go by the leaf path and the
  batch takes 1.07 to 1.62 times the time without a cache in the last 32 batches, where a
  fixed pool of leaves takes 0.12 to 0.60. The eight new ranges of every batch are enough to make the dispatcher
  leave and re-enter the leaf path, and every change empties the pool.
- **With the prior the leaf path is not chosen at all** (0 of 64 ranges in every batch that
  had a descent cost). The branch path is chosen from the second range on and kept, which
  is right for new ranges (0.96 to 1.11) and loses the hot ones (0.65 to 1.00 for ranges
  of 16 keys, where leaves take 0.02 to 0.10). The forecast credits a branch hit to every scan of the horizon, and a
  leaf only to the scans of the history that overlap the range asked for; with 64 ranges
  in turn that is one scan in 64.

The load average was 4.2 to 6.7 during this run, so differences of a tenth between the
branch column and 1.00 are not resolved; the findings above are the ones of a factor.

Apart from the timing, tests kept outside the repository ran the dispatcher by its
counters, with costs in fixed proportions (a descent 1500, a decoding 3000, a leaf probe
300, a branch probe 100):

- **A cycle of ranges is read by leaves only while it is shorter than decoding cost over
  probe cost.** With that ratio at 10: cycles of 4, 8 and 9 ranges, all 1024 scans by
  leaves; cycles of 16 and 64, none, although a fixed pool hits on every probe. The saving
  of a leaf is counted for the overlapping scans of the history, the probe cost for all.
- **A seed that is too pessimistic for leaves is corrected** by calibration when the cycle
  is short: a decoding time of zero, or a working set above the budget, both end with all
  scans by leaves. Without calibration they stay on branches.
- **A prior that is too pessimistic for branches is not corrected.** The forecast cannot
  fall below one hit in (levels + 1), the root. Where a probe costs more than that share of
  a descent, branches are never tried, and a fixed branch session hits on 0.99 of its
  probes on the same ranges. The library's documentation says that it does not explore.
- **The solver of the prior** agrees with an independent floating-point solution of the
  same equations within 0.0003 over 20,000 random trees and capacities, stays within its
  bounds at the extremes of its arguments and grows with the capacity.
- **Rows.** 6400 dispatcher scans with arbitrary, extreme and lying estimates, all
  budgets, with and without calibration and failing callbacks, and 1260 mixed reads over
  pins of 14 generations under seven limits returned the rows of a model; budgets and
  limits held. Damage under a warm session never made it fail where a session without a
  cache reads, and never made it return other rows.

### One pool for every path

The two sections above found three places where the dispatcher could not choose or keep
the leaf path. Three opt-in settings of `AdaptiveRanges` answer them; see
[Keeping pages across a change of path](../../docs/pinned-scans.md#keeping-pages-across-a-change-of-path).
`Retention::Keep` keeps the pool when the path changes, `Evaluation::Window` counts savings
and probe costs over the same queries and does not count the misses that fill a pool as
eviction, and `with_shadow_descents` lets buffered scans show what a branch cache would hold.

```sh
target/release/examples/multi_range "$dir" measure 1024 adapt > /tmp/adapt.csv
target/release/lab summary multi-range-adapt < /tmp/adapt.csv
```

Seven readers answer the same batches one after the other, rotated, warm: no cache; a branch
cache; a pool of leaves read through `try_visit_range_borrowed`; the dispatcher as it was
(`current`); with only the pool kept (`keep`); with only the window evaluation (`window`);
and with both and shadow descents of 4096 pages (`improved`). Every caching reader is held
to the same budget of decoded bytes, the fixed sessions by `configure_cache`. The
dispatchers have a history of 512 ranges, measure one scan in eight, and are told one
cost: what a full branch cache saved a scattered scan at the start of the run, 0.2 to 4.7 µs
over the twelve runs. Every other cost is zero.

A scenario is 96 batches of 64 scattered ranges of 16 keys. It fixes how many ranges of a
batch come from a hot set, spread evenly among new ones (0, 32, 56 or 64), the size of that
set (64, 256 or 2048 ranges, the last beyond the history) and the budget (0, 1, 16 or 256
MiB). Three runs per value size, stored together as
`measurements/multi-range-adapt-<bytes>.csv.gz`; the load average was 2.7 to 3.6 from other
work on the host. The figures are medians over the later 48 batches of the three runs, as
ratios to the session without a cache. The summary also prints the 95th percentile, the
share of probes that hit, the decoded bytes held, and the changes of path per batch.

Budgets of 16 and 256 MiB, hot sets of 64 and 256 ranges:

| values | hot of 64 | leaves, fixed | current | keep | window | improved |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 bytes | 32 | 0.56 to 0.61 | 1.15 to 1.22 | 0.82 to 0.86 | 1.15 to 1.18 | 0.77 to 0.79 |
| 8 bytes | 56 | 0.27 to 0.30 | 1.25 to 1.38 | 0.45 to 0.47 | 1.27 to 1.36 | 0.45 to 0.49 |
| 8 bytes | 64 | 0.09 to 0.14 | 0.26 to 1.13 | 0.25 to 0.28 | 0.25 to 0.28 | 0.26 to 0.29 |
| 256 bytes | 32 | 0.49 to 0.54 | 1.09 to 1.12 | 0.65 to 0.67 | 1.09 to 1.10 | 0.61 to 0.62 |
| 256 bytes | 56 | 0.24 | 1.21 to 1.23 | 0.29 to 0.31 | 1.20 to 1.22 | 0.29 to 0.30 |
| 256 bytes | 64 | 0.10 to 0.11 | 0.16 to 0.19 | 0.15 to 0.16 | 0.16 to 0.17 | 0.15 to 0.16 |
| 1 KiB | 32 | 0.47 to 0.90 | 1.02 to 1.05 | 0.56 to 0.58 | 1.03 to 1.04 | 0.54 to 0.56 |
| 1 KiB | 56 | 0.18 to 0.19 | 1.10 to 1.11 | 0.20 to 0.21 | 1.09 to 1.11 | 0.20 to 0.21 |
| 1 KiB | 64 | 0.05 | 0.06 to 0.07 | 0.06 to 0.07 | 0.06 to 0.07 | 0.06 to 0.07 |
| 4 KiB | 32 | 0.44 to 1.02 | 1.00 to 1.04 | 0.51 to 1.03 | 1.00 to 1.09 | 0.52 to 1.00 |
| 4 KiB | 56 | 0.15 to 1.02 | 1.02 to 1.10 | 0.15 to 1.01 | 1.03 to 1.06 | 0.15 to 1.00 |
| 4 KiB | 64 | 0.01 to 1.03 | 0.02 to 1.06 | 0.02 to 1.02 | 0.02 to 1.06 | 0.02 to 0.99 |

- **Partly hot ranges.** The dispatcher as it was is no faster than no cache, 1.00 to 1.38.
  At 56 hot ranges it reads 48 to 49 of them through the leaf path and each new range
  empties the pool; at 32 it reads 0 to 4. With the pool kept it takes 0.15 to 0.49 at 56
  hot ranges and 0.51 to 0.86 at 32, near the fixed pool of leaves, and it holds less: at
  256 bytes 0.7 to 3.3 MiB against 7 to 24 MiB, since it reads new ranges buffered and
  admits only the hot ones. The upper ends at 4 KiB are the budget of 16 MiB with a set of
  256 ranges, whose leaves do not fit: the improved dispatcher then stays with branches.
- **Which setting does it.** Keeping the pool alone gives nearly all of it. The window
  evaluation alone changes nothing here: with one cost told and the rest zero, the leaf path
  is proposed either way, and what fails is keeping it. What the window evaluation and the
  shadow add shows on new ranges and at small budgets below.
- **Ranges that alternate.** In a trial at 256 bytes a first version of `Keep` read 2 to 4
  of 32 hot ranges through leaves when every other range was new: the controller holds the first proposal
  of a path that costs more memory until the next request repeats it, and here the next
  request never did. A kept pool has nothing to refill, so a path whose pages are resident
  is now taken at its first proposal. That costs 60 to 64 changes of path per batch of 64
  and no page.
- **All ranges hot.** All dispatchers follow the fixed pool at 1.2 to 3 times its time, which
  is the dispatcher's own cost on a batch that takes 0.02 to 0.1 ms. The dispatcher as it
  was reached 1.13 in one cell of 8-byte values, a set of 256 under 16 MiB, where it had
  left the leaf path while the pool filled.

New ranges, a small budget, and a hot set beyond the history:

| values | case | branches, fixed | leaves, fixed | current | improved |
| --- | --- | ---: | ---: | ---: | ---: |
| 8 bytes | no hot range, 16 and 256 MiB | 0.75 to 0.85 | 0.96 | 1.15 to 1.17 | 0.96 to 0.98 |
| 8 bytes | hot set of 2048, 16 and 256 MiB | 0.63 to 0.76 | 0.29 to 0.75 | 1.15 to 1.28 | 0.80 to 0.94 |
| 8 bytes | 1 MiB, 32 to 64 hot | 0.47 to 0.87 | 0.10 to 0.93 | 0.26 to 1.39 | 0.26 to 1.04 |
| 256 bytes | no hot range, 16 and 256 MiB | 0.88 to 0.89 | 0.86 | 1.08 | 0.99 |
| 256 bytes | hot set of 2048, 16 and 256 MiB | 0.86 to 0.89 | 0.15 to 1.02 | 1.07 to 1.10 | 0.96 to 0.99 |
| 256 bytes | 1 MiB, 32 to 64 hot | 0.81 to 0.89 | 0.10 to 1.04 | 0.16 to 1.22 | 0.16 to 0.98 |
| 1 KiB | hot set of 2048, 16 and 256 MiB | 0.95 to 0.97 | 0.06 to 1.06 | 1.01 to 1.05 | 0.98 to 1.00 |
| 4 KiB | hot set of 2048, 16 and 256 MiB | 0.97 to 0.99 | 0.02 to 1.04 | 1.00 to 1.04 | 0.98 to 1.04 |

- **New ranges.** Told nothing about probes, the dispatcher as it was stays buffered and
  pays for itself, 1.07 to 1.17 with small values. The shadow sees that the descents repeat
  and the improved one takes the branch path: 0.96 to 1.02, hit rate 0.84 to 1.00. It does
  not reach the fixed branch cache, 0.75 to 0.89.
- **A budget too small for the hot leaves.** With 1 MiB and a set of 256 ranges of 256
  bytes, the dispatcher as it was fills the pool, evicts and reads at 1.20 to 1.22. The
  improved one measures that the leaves it expects are gone and stays with branches, 0.94
  to 0.98. In no cell did a reader hold more than its budget.
- **A hot set beyond the history** is not seen as hot by any dispatcher: a set of 2048
  ranges returns after 2048 to 4096 ranges, and the history holds 512. The improved one
  reads by branches, 0.80 to 1.00, where a fixed pool of 256 MiB reaches 0.02 to 0.30. The
  history is the caller's to size, and every range is compared with all of it.
- **The dispatcher itself**, with a budget of zero and so nothing to choose: 9 to 20 % on
  8-byte values, where a batch takes 0.22 to 0.35 ms, 3 to 9 % at 256 bytes, 1 to 3 % at
  1 KiB, and within the noise at 4 KiB. The improved one costs up to 3 points more than
  the one it replaces at 8 bytes and the same from 256 bytes.
- **Where the improved one is slower than the one it replaces** by more than 3 %: only at
  a budget of zero with 8-byte values (1.14 to 1.20 against 1.09 to 1.15), and in three
  cells of 4 KiB values that differ by 4 to 7 % in either direction between arms that
  choose the same path.

What limits this: one host, a virtual disk, warm only, ranges of 16 keys, and a load of
2.7 to 3.6 from other work, so differences below a tenth are not shown to be real. The
descent cost told to the dispatchers came out between 0.2 and 4.7 µs from run to run.
The decoded bytes are what the budget charges, not the resident set of the process. The
defaults of `AdaptiveRanges` are unchanged; these settings are opt-in.

### The settings apart, with measured probe and fill costs

The section above told the dispatchers one cost and left the rest at zero. Here the four
combinations of `Retention` and `Evaluation`, without shadow descents, are told five costs
measured at the start of each run: what a descent saves, a probe of a branch cache and of a
pool of leaves, and filling either.

```sh
target/release/examples/multi_range "$dir" measure 1024 costs > /tmp/costs.csv
target/release/lab summary multi-range-adapt < /tmp/costs.csv
```

Each cost is the median of nine paired differences between two fixed readers of the same
batch of 64 new ranges, divided by 64; a difference below zero counts as zero. The batches
are those of the section above, with hot sets of 64 and of 448 ranges: a cycle of 448 is
seven batches long, inside the history of 512. Warm under 16 and 256 MiB with 96 batches;
then cold, every file of the store dropped from the page cache before every reader, the
costs measured cold, under 256 MiB with 48 batches. Three runs per value size, in
`measurements/multi-range-costs-<bytes>.csv.gz`, at a load average of 3.8 to 7.7.

**The costs could not be measured to the precision the choice needs.** Over the twelve
runs, per range:

| page cache | descent | branch probe | full probe | branch fill | full fill |
| --- | ---: | ---: | ---: | ---: | ---: |
| warm | 0.8 to 55 µs | 0 to 1.7 µs | 0 to 14.7 µs | 0 to 5.7 µs | 0 to 9.9 µs |
| cold | 37 to 207 µs | 0 to 128 µs | 0 to 107 µs | 0 to 109 µs | 0 to 100 µs |

A probe costs well under a microsecond and a batch varies by more than that per range, so
half of the probe and fill costs came out as zero and the rest as noise. Cold, a difference
is one page read more or less. The figures below are therefore ranges over the three runs
and both budgets of ratios to no cache, over the later half of the batches, and show how
each combination behaves under costs that are wrong in either direction.

Warm:

| values | hot of 64, set | leaves, fixed | discard, recurrences | keep, recurrences | discard, window | keep, window |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 8 bytes | 32, 64 | 0.52 to 0.60 | 1.09 to 1.20 | 0.75 to 1.15 | 1.12 to 1.26 | 0.76 to 0.92 |
| 8 bytes | 56, 64 | 0.23 to 0.32 | 1.18 to 1.32 | 0.45 to 0.88 | 1.19 to 1.42 | 0.41 to 0.48 |
| 8 bytes | 56, 448 | 0.25 to 0.37 | 0.95 to 1.42 | 0.49 to 0.84 | 0.94 to 1.66 | 0.37 to 0.48 |
| 8 bytes | 64, 448 | 0.14 to 0.18 | 0.73 to 1.05 | 0.24 to 0.83 | 0.22 to 0.36 | 0.22 to 0.32 |
| 256 bytes | 32, 64 | 0.40 to 0.50 | 0.98 to 1.11 | 0.54 to 1.03 | 0.94 to 1.11 | 0.62 to 0.71 |
| 256 bytes | 56, 64 | 0.19 to 0.24 | 1.06 to 1.32 | 0.26 to 0.99 | 1.18 to 1.30 | 0.27 to 0.29 |
| 256 bytes | 56, 448 | 0.19 to 0.24 | 0.96 to 1.22 | 0.26 to 0.98 | 1.09 to 1.24 | 0.26 to 0.31 |
| 256 bytes | 64, 448 | 0.09 to 0.12 | 0.93 to 1.29 | 0.15 to 0.98 | 0.15 to 0.17 | 0.14 to 0.17 |
| 1 KiB | 32, 64 | 0.39 to 0.65 | 0.98 to 1.04 | 0.50 to 0.60 | 1.02 to 1.11 | 0.54 to 0.64 |
| 1 KiB | 56, 64 | 0.16 to 0.20 | 1.00 to 1.28 | 0.16 to 0.24 | 1.08 to 1.25 | 0.18 to 0.21 |
| 1 KiB | 56, 448 | 0.16 to 1.03 | 1.00 to 1.14 | 0.21 to 1.06 | 1.08 to 1.19 | 0.18 to 0.21 |
| 1 KiB | 64, 448 | 0.04 to 0.06 | 0.99 to 1.19 | 0.06 to 1.04 | 0.06 to 0.08 | 0.06 to 0.08 |
| 4 KiB | 32, 64 | 0.41 to 0.72 | 0.90 to 1.16 | 0.51 to 1.04 | 0.95 to 1.18 | 0.50 to 0.59 |
| 4 KiB | 56, 64 | 0.14 to 0.18 | 1.00 to 1.14 | 0.15 to 1.02 | 1.02 to 1.12 | 0.14 to 0.15 |
| 4 KiB | 56, 448 | 0.12 to 1.06 | 1.00 to 1.10 | 0.12 to 1.06 | 0.93 to 1.16 | 0.14 to 1.06 |
| 4 KiB | 64, 448 | 0.01 to 1.05 | 0.94 to 1.10 | 0.02 to 1.06 | 0.02 to 1.11 | 0.02 to 1.06 |

Cold, 256 MiB:

| values | hot of 64, set | leaves, fixed | discard, recurrences | keep, recurrences | discard, window | keep, window |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 8 bytes | 56, 64 | 0.14 to 0.15 | 1.00 to 1.05 | 0.16 to 0.63 | 1.00 to 1.13 | 0.16 |
| 8 bytes | 64, 448 | 0.00 | 0.00 to 0.69 | 0.00 to 0.68 | 0.00 | 0.00 |
| 256 bytes | 56, 64 | 0.13 to 0.14 | 0.91 to 1.04 | 0.15 to 0.94 | 0.96 to 1.02 | 0.15 to 0.93 |
| 256 bytes | 64, 448 | 0.00 | 0.00 to 0.95 | 0.00 to 0.94 | 0.00 to 0.91 | 0.00 to 0.90 |
| 1 KiB | 56, 64 | 0.13 to 0.15 | 1.03 to 1.21 | 0.16 to 1.20 | 1.03 to 1.17 | 0.16 to 0.18 |
| 1 KiB | 64, 448 | 0.00 | 0.00 to 0.98 | 0.00 to 0.97 | 0.00 | 0.00 |
| 4 KiB | 56, 64 | 0.13 | 0.98 to 1.02 | 0.14 to 0.97 | 0.99 to 1.04 | 0.14 to 0.15 |
| 4 KiB | 64, 448 | 0.00 | 0.97 to 1.01 | 0.92 to 0.99 | 0.00 | 0.00 |

- **Recurrences depends on the full probe coming out near zero.** It credits a leaf only
  for the ranges that overlap the one asked for, so any probe cost above that small credit
  rules the leaf path out, also when every range is hot: the upper ends near 1 in both
  columns are the runs where a probe cost was measured, the lower ends those where it came
  out as zero. With the pool kept and a probe cost of zero it equals keep with window.
- **Window without keeping** takes the leaf path when all ranges are hot, 0.02 to 0.36 in
  every run but one, and loses it to every new range when some are not: 0.93 to 1.66, the
  pool emptied 15 to 16 times a batch.
- **Keep with window** is the only combination that reached the fixed pool of leaves in
  partly hot batches in every warm run with values up to 1 KiB, at 14 to 15 MiB held where
  the fixed pool holds 25 to 36 MiB. Its upper ends: 4 KiB with a set of 448 under 16 MiB,
  where the hot leaves do not fit; and cold with 256 bytes, two runs where the full probe
  was measured at 36 and 75 µs, above what a leaf was seen to save, and it stayed with
  branches at 0.86 to 0.97.
- **A long cycle** of 448 ranges, all hot, is taken by window in all runs and by
  recurrences in the runs with a zero probe cost.
- **Half of the ranges hot out of 448**: a hot range returns after 14 batches, and no
  combination reads it through leaves, 0.90 to 1.29 against 0.39 to 0.63 for the fixed
  pool where that fits. The window takes every query to reuse what one earlier query
  covered, and here one in two does.
- **New ranges only**: 0.88 to 1.27 for all four; none is told enough to take the branch
  path, which a fixed branch cache does at 0.69 to 1.17. The shadow descents of the section
  above are what finds it.
- **Cold**, a batch takes 43 to 140 ms without a cache, and a pool that holds the hot
  leaves answers without reading: 0.00 to 0.18 where the leaf path is taken.
- **The 95th percentile** follows the median where the leaf path is held: keep with window
  0.19 to 0.84 at 56 hot ranges up to 1 KiB against 1.11 to 6.18 for the two that discard.
- **Changes of path** per batch of 64: 0 with new ranges or all hot, 15 to 16 at 56 hot
  ranges for all four, and 62 to 64 at 32 hot ranges with the pool kept, where every
  change costs no page.
- No reader held more decoded bytes than its budget in any of the 117 thousand rows.

What limits this: one host and a virtual disk, under a load that moved the descent cost by
a factor of up to fifteen between runs of one value size; three runs; ranges of 16 keys;
costs measured once at the start and not again. A caller that cannot measure a probe to a
tenth of a microsecond is in the position of these runs, which is the case for not
requiring the probe costs at all. The defaults of `AdaptiveRanges` are unchanged.

### The dispatcher measuring its own probe and fill costs

The runs above could not measure a probe from outside: the difference between two readers
of a batch is smaller than the batch varies. `AdaptiveRanges::with_measured_costs` measures
inside the scan instead. A sampled scan reads the clock around every pool lookup and every
admission; a scan's cost is the median of those spans, less what two adjacent readings of
the clock differ by, times their number. A cost that comes out smaller than the clock's
own time is reported as below that limit and planned with as the limit, not as zero. Scans
that are not sampled read no clock.

```sh
target/release/examples/multi_range "$dir" measure 1024 gauge > /tmp/gauge.csv 2> /tmp/gauge.err
target/release/lab summary multi-range-adapt < /tmp/gauge.csv
```

Five dispatchers with the pool kept and the window evaluation, all told the measured
descent cost, beside the fixed readers, under 256 MiB, on the batches of the section above:
`zero` is told that probes and fills cost nothing, `told` the costs measured from outside
as above, `self` nothing, measuring on one scan in eight; `zero-every` and `self-every`
sample every scan, so that pair differs only in the clock readings. Three runs per value
size at a load average of 3.1 to 5.9, in `measurements/multi-range-gauge-<bytes>.csv.gz`;
what each self-measuring dispatcher held at the end of each scenario is in
`measurements/multi-range-gauge-states.csv`, 264 lines.

What was measured, per scan of 16 keys:

| | clock | branch probe | full probe | branch fill | full fill |
| --- | ---: | ---: | ---: | ---: | ---: |
| warm, observed | 15 to 52 ns | 0.19 to 1.7 µs | 0.10 to 1.9 µs | 0.45 to 39 µs | 0.36 to 6.3 µs |
| cold, observed | 14 to 61 ns | 0.19 to 2.6 µs | 0.10 to 2.7 µs | 0.91 to 15 µs | 1.2 to 15 µs |
| below the limit | | 2 of 264 | 24 of 264 | 1 of 264 | 0 |
| unobserved | | 0 | 0 | 3 of 264 | 3 of 264 |

From outside, the same costs came out as zero in 55 of 96 measurements and as up to
136 µs in the rest. The full probe is the one nearest the limit: two to four lookups of
some tens of nanoseconds each, against a clock of 15 to 52 ns. Twice the smoothed clock
stood at 343 and 488 ns after an interrupted reading; the clock is now the smaller of two
readings, which these runs do not have. The three unobserved fills are scenarios of 8-byte
values where the dispatcher stayed buffered at the end.

Ratios to no cache, medians over the later half, ranges over the three runs:

| values | page cache, hot of 64, set | leaves, fixed | zero | told | self | zero-every | self-every |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 bytes | warm, 32, 64 | 0.54 to 0.62 | 0.78 to 0.92 | 0.78 to 1.24 | 0.86 to 0.97 | 0.78 to 0.79 | 0.83 to 0.93 |
| 8 bytes | warm, 56, 64 | 0.25 to 0.29 | 0.39 to 0.45 | 0.40 to 0.81 | 0.43 to 0.48 | 0.41 to 0.46 | 0.50 to 0.59 |
| 8 bytes | warm, 56, 448 | 0.25 to 0.27 | 0.38 to 0.50 | 0.42 to 0.80 | 0.43 to 0.49 | 0.44 to 0.53 | 0.54 to 0.56 |
| 8 bytes | warm, 64, 64 | 0.09 to 0.10 | 0.25 to 0.27 | 0.24 to 0.27 | 0.26 to 0.28 | 0.26 to 0.27 | 0.36 to 0.37 |
| 8 bytes | warm, 64, 448 | 0.15 to 0.18 | 0.29 to 0.31 | 0.28 to 0.30 | 0.31 to 0.33 | 0.30 to 0.32 | 0.41 to 0.44 |
| 256 bytes | warm, 56, 64 | 0.21 to 0.22 | 0.28 to 0.31 | 0.27 to 0.32 | 0.26 to 0.30 | 0.28 to 0.29 | 0.32 to 0.34 |
| 256 bytes | warm, 64, 64 | 0.09 to 0.10 | 0.15 to 0.16 | 0.14 to 0.15 | 0.15 to 0.16 | 0.14 to 0.16 | 0.19 to 0.21 |
| 256 bytes | cold, 56, 64 | 0.14 | 0.15 to 0.16 | 0.15 to 1.00 | 0.16 to 0.18 | 0.16 to 0.18 | 0.15 to 0.16 |
| 256 bytes | cold, 64, 448 | 0.00 | 0.00 | 0.00 to 0.89 | 0.00 | 0.00 | 0.00 |
| 1 KiB | warm, 56, 64 | 0.18 to 0.19 | 0.20 | 0.20 | 0.20 to 0.21 | 0.20 to 0.21 | 0.22 |
| 1 KiB | warm, 64, 64 | 0.04 to 0.05 | 0.06 to 0.07 | 0.06 to 0.07 | 0.06 to 0.07 | 0.06 to 0.07 | 0.08 to 0.09 |
| 4 KiB | warm, 56, 64 | 0.12 to 0.14 | 0.15 | 0.14 to 0.15 | 0.13 to 0.15 | 0.14 to 0.15 | 0.15 to 0.16 |
| 4 KiB | warm, 64, 64 | 0.01 | 0.02 | 0.02 | 0.02 | 0.02 | 0.02 |

- **The self-measuring dispatcher chose as the one told zero** in every scenario and run:
  the same ranges through leaves within four of 64 a batch, where the one told the outside
  costs read no hot range through leaves in one run of 8-byte values and one cold run of
  256-byte values, at 0.80 to 1.24 and 0.89 to 1.00. The measured probes, 0.1 to 2.7 µs,
  are below what a resident leaf saves here, so measuring them confirms the choice that
  zero assumes; it does not yet show a case where they overturn it.
- **What measuring costs at one scan in eight**: `self` against `zero` is within the spread
  of the runs from 256 bytes, 0.00 to 0.02 either way, and 0.01 to 0.08 above it with
  8-byte values, where a batch of 64 all-hot ranges takes 0.1 ms.
- **What the clock readings cost on every scan**: `self-every` against `zero-every` is
  0.10 to 0.13 of the uncached time more on all-hot 8-byte values, a third to a half of
  the batch; 0.04 to 0.07 at 256 bytes; 0.02 at 1 KiB; nothing to see at 4 KiB or cold.
  Sampling every scan without those readings costs nothing over one in eight where the
  leaf path runs, and 0.08 to 0.11 on new 8-byte ranges, where every decoding is timed.
- **One interruption**: in a trial, a lookup measured at 28 µs after an interrupted span
  took the dispatcher off the leaf path, where no scan measured it again. A scan's cost is
  now the median of its spans, and what was measured on a path is forgotten after a whole
  history of calls without a sample of it.
- **Where none of them helps** is unchanged: new ranges only, 0.98 to 1.33, and half of
  the ranges hot out of 448, 0.94 to 1.37.
- No reader held more decoded bytes than its budget in any of the 83 thousand rows.

What limits this: one host under load, a virtual disk, three runs, ranges of 16 keys. The
fill cost covers admission and eviction, not the reads and the decoding that filling
repeats. A cost is measured only on a path that runs: with a caller's value above what
the path saves, it is never tried. The descent cost is still the caller's. Off by default.

### Where a measured probe overturns the choice

In the section above no measured probe was dear enough to change a choice. Here the ranges
are made so that one can be: each range follows the one before through the keys and shares
a fixed part with it, a half, a sixteenth, or nothing. The history always holds an
overlapping query, so the leaf path has something to save, but a scan finds only the shared
part resident and looks up every page of the rest.

```sh
target/release/examples/multi_range "$dir" measure 8 slide > /tmp/slide.csv 2> /tmp/slide.err
target/release/lab summary multi-range-adapt < /tmp/slide.csv
```

The dispatcher with the pool kept and the window evaluation, told that probes and fills
cost nothing (`zero`) and measuring them on one scan in eight (`self`), both told the
measured descent cost, beside the fixed readers. Warm, 96 batches of 64 ranges of 16, 256
and, with 8-byte values, 4096 keys, under 16 MiB: less than the store, so that a range met
again after the keys wrap around is no longer resident. Three runs per value size at a
load average of 4.6 to 6.1, in `measurements/multi-range-slide-<bytes>.csv.gz`, with what
`self` held at the end of each scenario in `measurements/multi-range-slide-states.csv`.
Ratios to no cache, medians over the later half, ranges over the three runs; in
parentheses the ranges of a batch of 64 read through leaves.

| values | keys, shared | leaves, fixed | zero | self | full probe measured | full fill measured |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 8 bytes | 16, half | 0.16 to 0.20 | 0.33 to 0.46 (64) | 0.48 (64) | 0.15 µs or below 0.22 | 1.1 to 2.9 µs |
| 8 bytes | 16, sixteenth | 0.26 to 0.31 | 0.51 to 0.53 (64) | 0.54 to 0.57 (64) | below 0.24 µs | 0.8 to 2.0 µs |
| 8 bytes | 256, half | 0.78 to 1.04 | 0.96 to 1.17 (64) | 1.01 to 1.26 (64) | 1.4 to 1.5 µs | 3.2 to 5.8 µs |
| 8 bytes | 256, sixteenth | 1.21 to 1.31 | 1.38 to 1.55 (64) | 0.83 to 0.98 (0 to 9) | 2.9 to 3.1 µs | 4.0 to 5.2 µs |
| 8 bytes | 4096, half | 1.03 to 1.24 | 0.97 to 1.30 (64) | 1.05 to 1.28 (0 to 64) | 11 to 117 µs | 76 to 110 µs |
| 8 bytes | 4096, sixteenth | 2.06 to 2.09 | 2.17 to 2.27 (64) | 1.03 to 1.07 (0 to 1) | 15 to 30 µs | 23 to 53 µs |
| 256 bytes | 16, sixteenth | 0.47 to 0.52 | 0.53 to 0.61 (64) | 0.54 to 0.63 (64) | 0.22 to 0.25 µs or below 0.14 | 4.8 to 5.7 µs |
| 256 bytes | 256, half | 0.60 to 0.62 | 0.63 to 0.67 (64) | 0.64 to 0.66 (64) | 0.66 to 1.1 µs or below 0.49 | 9.8 to 19 µs |
| 256 bytes | 256, sixteenth | 0.95 to 1.09 | 1.06 to 1.12 (64) | 1.03 to 1.18 (64) | 0.62 to 0.83 µs or below 0.57 | 10 to 14 µs |
| 1 KiB | 256, sixteenth | 0.95 to 1.08 | 1.01 to 1.04 (64) | 0.98 to 1.04 (64) | 1.7 µs or below 0.72 | 16 to 21 µs |
| 4 KiB | 256, sixteenth | 0.96 to 1.04 | 0.96 to 1.04 (64) | 0.97 to 1.02 (64) | 1.3 to 2.3 µs | 59 to 107 µs |

- **The choice changes where the probe is what the leaf path loses by.** With 8-byte values
  and a sixteenth shared, the dispatcher told zero reads every range through leaves at
  1.38 to 1.55 and 2.17 to 2.27 of the uncached time. The one that measures finds the full
  probe at 2.9 to 3.1 µs and 15 to 30 µs a scan, above a told descent of 2.6 to 3.7 µs and
  0.9 to 4.1 µs plus a sixteenth of the decoding, and reads through branches: 0.83 to 0.98
  and 1.03 to 1.07, in all three runs, holding 7.5 and 4.1 MiB in place of 16.
- **It does not change where filling is what the leaf path loses by.** With a half shared
  and 256 keys of 8 bytes, and with a sixteenth shared and values of 256 bytes, both
  dispatchers keep the leaf path at 0.96 to 1.26, no better than no cache. The probe,
  0.6 to 1.5 µs, is below the saving; what the path pays is admitting the new part of
  every range, measured at 3.2 to 14 µs a scan. The plan charges filling once and nothing
  once the pool is kept, so a fill that recurs with every scan is measured and not used.
- **Where the leaf path wins**, ranges of 16 keys and any range with half shared from 256
  bytes, both choose it and `self` is 0.00 to 0.15 above `zero`, the upper end with 8-byte
  values.
- **Ranges that only touch** share no key; both stay buffered and nothing is measured.
- The full probe was below the limit at the end of 19 of the 81 scenarios, all with ranges of
  16 or 256 keys.
- No reader held more decoded bytes than its budget in any of the 39 thousand rows.

What limits this: the load is built to show the case; one host under load, three runs,
warm only. The saving the probe is compared with rests on the caller's descent cost,
which the outside measurement here gave as 0.9 to 4.1 µs with 8-byte values.

Not measured: a device with a real seek time (this disk is virtual); kept sessions with 4 KiB
values and 256 ranges a batch; the steady state with 4 KiB values; hot ranges that come in
runs and not evenly spread; the kept pool with ranges longer than 16 keys or cold; a
dispatcher that measures the descent cost too; a plan that charges a fill that recurs
with every scan; shadow descents together with measured costs; a prior together with the kept pool; a prior
under a capacity that does not hold every branch; a memo together with a branch cache; the
heap of a memo or of a pool whose values are not byte strings; concurrent readers; other
engines.
