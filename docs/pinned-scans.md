# Pinned B+ tree scans

## Earlier cursor-only plan at 5c3fb9c

A single synthetic WSL Linux run with Rust 1.101.0, release profile, all features,
positioned reads, no mapping and `CachePolicy::Disabled`. The temporary tree
contains 131,072 sorted u64 keys starting at zero with values equal to key mod 97.
Each query consumes the entire selected interval and checks a sum. Both sides of
the self-join use one pinned session. The benchmark rotates five execution paths,
warms up for five rounds and times 20 more. The OS page cache stays warm.

| Operation | 32 rows median / p95 (µs) | 131,072 rows median / p95 (µs) |
| --- | ---: | ---: |
| Existing visitor, 16 KiB | 3.370 / 3.458 | 1359.727 / 1605.610 |
| Plan, page reads | 2.952 / 3.055 | 3756.840 / 4760.735 |
| Plan, 16 KiB | 3.310 / 3.566 | 1763.930 / 2016.989 |
| Self-join, page reads | 5.932 / 6.085 | 7597.697 / 8528.045 |
| Self-join, 16 KiB per side | 6.703 / 6.887 | 3600.455 / 4144.934 |

The existing visitor was fastest for a full scan. The typed plan with read-ahead
used 53% less elapsed time than the page-at-a-time plan for the full scan.
The short interval (keys 1234 through 1265) took 12% longer with read-ahead.
The self-join consumed two inputs and used two independent windows. Its elapsed
time fell by 53% for the full range and rose by 13% for the short interval.
Use a zero window for short reads when measurements support it. These results
do not predict cold disk performance, fragmented trees or larger values.

```sh
cargo +stable test --release --locked --all-features --test durable_load compare_pinned_scans -- --ignored --nocapture
```

## Direct visitor for typed scans

The earlier full-range typed plan took 1.764 ms against 1.360 ms for the visitor,
a 30% penalty even with read-ahead. The new plan pushes rows into unary operators.
Merge still pulls from two cursors. Both use the same pinned page reader. A window
miss that cannot fit the record again uses the original full-page fallback.

Seven separate runs after other builds finished, same synthetic input and toolchain
as above. Each rotates seven paths, warms up for seven rounds and measures 28
rounds. Columns show the median of run medians and median of run p95s in µs.
The two unbuffered paths explicitly request zero bytes.

| Operation | 32 rows median / p95 | 131,072 rows median / p95 |
| --- | ---: | ---: |
| Existing visitor | 3.056 / 3.783 | 1127.281 / 1514.658 |
| Typed plan, unbuffered | 2.741 / 3.545 | 2942.403 / 3904.839 |
| Typed plan, 16 KiB | 3.138 / 3.620 | 1155.361 / 1610.936 |
| Self-join, unbuffered | 5.645 / 6.759 | 6486.332 / 7774.478 |
| Self-join, 16 KiB per side | 6.427 / 7.745 | 2889.718 / 3477.429 |
| Pull cursor, 16 KiB | 3.227 / 3.894 | 1431.386 / 1915.980 |
| Pull plus per-row order check | 3.116 / 3.930 | 1407.776 / 1581.103 |

The full typed scan took 2.5% longer than the existing visitor by aggregate medians.
Paired run differences ranged from −1.5% to +7.1%. A first set of seven runs
with concurrent build activity gave 1422.457 vs 1386.114 µs (+2.6%).
The pull path includes iterator state, range checks and per-row error handling.
An extra comparison and copy per u64 key had no consistent penalty across the
two sets. This experiment cannot isolate the cost of Result or of cloning strings.

`Auto.try_scan` takes the estimated range size and a workload-specific threshold.
The two measured lengths cannot identify a universal break-even count. Layout
units, observed rows per leaf and budget determine the planned bytes above it.
The benchmark measures the execution paths directly, excluding estimation time.

```sh
for i in 1 2 3 4 5 6 7; do
  cargo +stable test --release --locked --all-features --test durable_load compare_pinned_scans -- --ignored --nocapture
done
```

## Sizing and feedback

A short range can benefit from a small window. Start with a **16–64 KiB
per-input cap** for this layout and measure locally. A cap is an upper bound,
not a request to always read that many bytes. Overestimating both rows and
budget is costly. For 32 rows the 1 MiB window took about 15 times as long
as 1 KiB. On the full scan it saved about 12% relative to 16 KiB.

One WSL Linux release run at 87a247a, same warm synthetic tree, fixed window
order, seven warm-ups then 40 samples per cell. Median microseconds for
the typed fold, excluding planning. These measurements predate feedback.

| Rows | Page reads | 1 KiB | 4 KiB | 16 KiB | 64 KiB | 1 MiB |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 32 | 2.793 | 2.439 | 2.684 | 3.075 | 5.760 | 36.796 |
| 256 | 7.935 | 4.030 | 4.160 | 4.758 | 7.375 | 38.358 |
| 2,048 | 44.106 | 18.721 | 17.367 | 17.535 | 20.191 | 49.111 |
| 16,384 | 341.883 | 139.117 | 129.360 | 127.117 | 129.012 | 146.995 |
| 131,072 | 2788.993 | 1270.264 | 1125.473 | 1083.683 | 1074.694 | 950.536 |

```sh
cargo test --release --locked --all-features --test pinned_scan_agreement sweep_windows -- --ignored --nocapture
```

`ScanEstimate::new` leaves the cutoff at zero. Override `break_even_rows`
if measurements support one. A zero row estimate or a budget below one
layout unit still disables speculation. `Auto.try_scan` only reads the prior
or a sample from a previous scan. `Auto.try_scan_learning` shares the
interior-leaf estimator with `try_visit_range_planned`. A successful scan
of at least three leaves updates the next plan. Partial consumption and
input errors discard that input's sample. A successful join side can train
even if the other side fails. The caller still supplies the estimated
range size, the physical unit and the budget. Mapped and non-Unix
sessions keep their existing access paths.
