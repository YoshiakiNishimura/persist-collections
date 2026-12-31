# Pinned B+ tree scans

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
