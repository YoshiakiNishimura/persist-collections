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

## Borrowing cached branches

On a branch hit, the [buffered reader](../src/durable_bplus_tree/session.rs)
validates the incoming fence before choosing children. A single selected
link survives the next cache admission even if the parent is evicted.
For a wider window the reader owns just that slice of links. The
[visitor](../src/durable_bplus_tree.rs) starts at its first entry without
searching for the lower bound again. Misses still populate the original
cache. Scratch copies are outside the retained payload budget.

[BorrowedDescent.exactRange](../lean/DurableSessions.lean) proves that
these choices on a valid tree return the ordered range of its flattened
rows. The handwritten model allows hits to vary by depth and models
partition points by sorted prefix lengths. It assumes the same pinned
pages. Rust allocation, decoding and physical failures are outside it.

### Measurement against 5ffd6a0

Each time is the median in milliseconds for a batch of 2,048 distributed
closed ranges. The ratio is the median of the ten **paired** new/old
times, which can differ from dividing the two column medians. Wins count
pairs in which the new reader took less time.

| Rows per range | Decoded budget | Old ms | New ms | Paired ratio | Wins |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | Unmetered | 13.242 | 6.680 | 0.473 | 10/10 |
| 1 | 4 KiB | 27.602 | 25.058 | 0.928 | 6/10 |
| 1 | 4 MiB | 13.989 | 6.997 | 0.507 | 10/10 |
| 16 | Unmetered | 16.405 | 15.310 | 0.907 | 7/10 |
| 16 | 4 KiB | 35.715 | 32.421 | 0.902 | 7/10 |
| 16 | 4 MiB | 18.876 | 14.536 | 0.705 | 8/10 |
| 256 | Unmetered | 59.429 | 65.845 | 0.915 | 7/10 |
| 256 | 4 KiB | 77.541 | 83.842 | 1.053 | 4/10 |
| 256 | 4 MiB | 61.710 | 65.552 | 1.030 | 4/10 |

The clearest gain is for singleton ranges when branches stay hot.
With 4 MiB the cache retained 279,552 decoded payload bytes for 152,042
encoded bytes and hit on 61,167 of 61,440 probes. With 4 KiB it hit on
10,240. Hits, misses and both occupancy counters agreed across versions
for every condition. Wide scans showed no consistent benefit.

WSL Linux, Rust 1.100.0, one pinned CPU, shared host with concurrent
builds. Each process generated 65,536 String keys and u64 values in a
Postcard tree of fanout 16. Each condition used a fresh branch session,
one warm-up and the median of nine timed passes including value and
count checks. We alternated the order of the two binaries between pairs.
No OS cache flush. Small differences may reflect host load. These timings
do not measure point get, cold disk, or total process memory.

Use the [same benchmark](../tests/branch_reuse.rs) on both revisions
(copy it into the baseline checkout). Run the release binaries on the
same available CPU, alternating versions.

```sh
cargo +1.100.0 test --release --locked --all-features --test branch_reuse -- --ignored --nocapture
```

## Repeated leaf scans under a decoded budget

For repeated ranges on one pinned version, [try_visit_range_borrowed](../src/durable_bplus_tree/session/borrowed.rs)
can reuse validated pages from point lookups and previous scans. Configure
the pool **once** before scanning. Reconfiguration clears it.

```rust
use persist_collections::{
    CachePolicy, PageEviction, Postcard, ReadSession, ScanBuffers,
    cache_capacity::{MemoryBudget, Plan, Sizing},
};

fn totals(view: &mut ReadSession<String, u64, Postcard>,
          policy: CachePolicy, budget: MemoryBudget,
          ranges: &[(String, String)]) -> std::io::Result<Vec<u128>> {
    view.configure_cache(
        Plan { policy, eviction: PageEviction::BranchPriority },
        budget,
        Sizing { key: |s| Some(s.capacity()), value: |_| Some(0) },
    );
    let mut buffers = ScanBuffers::dual(16 * 1024, 0)?;
    ranges.iter().map(|(lo, hi)| {
        let mut total = 0u128;
        view.try_visit_range_borrowed(lo, hi, &mut buffers, |_, value| {
            total += u128::from(*value);
            Ok(())
        })?;
        Ok(total)
    }).collect()
}
```

Choose `CachePolicy::All` for reuse. With `Branches`, leaves are decoded
again. With `Disabled`, only scratch space is reused. Budgets cover retained
page payloads. Scratch windows, pending child links and cache bookkeeping
are additional. Callbacks must treat rows as immutable. Hits trust the
pinned version, so they do not recheck disk bytes. Use the existing
`try_visit_range_cached` for one-off scans that should bypass leaf admission.

### First pass and repeated passes

Each row covers 65,536 consecutive String keys mapping to u64 values.
The first pass starts with an empty session pool on a warm OS cache.
The existing owned visitor uses branch caching on the first descent.
The borrowed visitor probes the pool at every level. Read counts are
Linux read system calls, including speculative reads, not physical I/O.

| Visitor | Policy | Payload budget | Window | First ms | Repeat ms | Repeat reads | Repeat leaf decodes |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Owned | Branches | 8 MiB | 0 | 3.924 | 3.792 | 6,414 | 4,096 |
| Owned | Branches | 8 MiB | 16 KiB | 2.452 | 2.414 | 354 | 4,096 |
| Borrowed | Branches | 8 MiB | 16 KiB | 2.716 | 2.651 | 84 | 4,096 |
| Borrowed | All | 64 KiB | 16 KiB | 2.704 | 2.827 | 357 | 4,096 |
| Borrowed | All | 8 MiB | 16 KiB | 5.605 | 0.276 | 0 | 0 |

With read-ahead, leaf decoding took about 60% of the instrumented owned
scan. Branch hits alone reduced reads but left this cost intact. At
64 KiB the working set churned. At 8 MiB the pool charged 3,495,200
bytes after the first pass and the repeat was 8.7 times faster than the
owned 16 KiB baseline. Including population, the measured medians favor
reuse from the third pass. For 4,096 rows the same comparison was
135 versus 12 microseconds on repeat, with 219,200 bytes retained.
These break-even points depend on the layout, codec, load and access pattern.

Run the [benchmark](../tests/leaf_reuse.rs) with no concurrent tests.

```sh
cargo +1.100.0 test --locked --release --all-features --test leaf_reuse -- --ignored --nocapture
```

WSL Linux, one pinned CPU, seven processes in fixed condition order.
Times use native Postcard, taking the median of the seven first passes
and the median of seven within-process medians of eleven repeats. Each
callback checks the value sequence. A separate profiling pass wraps the
same codec, timing leaf decoding including allocations but excluding
fence checks. It samples the process read counter before and after each
scan and subtracts the probe read. Timing probes add overhead. The OS
cache was never flushed. No cold disk or production workload is implied.

[LeafReuse.cached_range](../lean/DurableSessions.lean) connects the
capacity model to a completed [stack traversal](../src/durable_bplus_tree/session/borrowed.rs). It proves equality to
filtering the flattened valid tree, including order. It assumes the
uncached trace resolves to that pinned tree. This is a handwritten model.
It does not prove the Rust codec, I/O, callback effects or memory sizing.

## Adaptive range selection

Keep one [AdaptiveRanges](../src/durable_bplus_tree/session/capacity/ranges.rs)
per pinned version. It starts empty and uses the existing constrained latency
controller. Pass per-query estimates and an interval mass function, such as
a histogram estimate. For dense integer keys this can be the inclusive width.

```rust
use persist_collections::{Postcard, ReadSession, ScanBuffers};
use persist_collections::cache_capacity::{
    AdaptiveRanges, MemoryBudget, RangeCosts, RangeStrategy, Sizing,
};
use std::num::NonZeroUsize;

pub fn count_ranges(
    view: ReadSession<u64, u64, Postcard>,
    budget: MemoryBudget,
    history: NonZeroUsize,
    queries: &[(u64, u64, RangeCosts)],
    scratch: &mut ScanBuffers,
) -> std::io::Result<Vec<(RangeStrategy, usize)>> {
    let sizing = Sizing { key: |_| Some(0), value: |_| Some(0) };
    let mut scans = AdaptiveRanges::new(view, budget, sizing, history);
    queries.iter().map(|(lo, hi, costs)| {
        let mut count = 0;
        let decision = scans.try_visit(
            lo, hi, scratch, *costs,
            |a, b| b.saturating_sub(*a).saturating_add(1),
            |_, _| { count += 1; Ok(()) },
        )?;
        Ok((decision.strategy, count))
    }).collect()
}
```

The forecast replays the last N successful nonempty ranges, bounded by
the configured history. Frequency is measured per query, independent of
wall time. Each positive intersection saves one estimated descent.
For leaves the additional saving is the decode estimate times the fraction
of the current range covered by that prior query, capped at one and rounded
down per intersection. Repeated intervals count repeatedly. Unknown or zero
mass contributes no savings. Each candidate pays its per-query probe cost
over the horizon plus a one-time fill cost on entry. The decision exposes
the three predicted avoidable costs before filtering. Fixed callback work
is omitted. History stores two cloned bounds per entry outside the pool.

The controller filters on estimated decoded bytes and normally requires
two consecutive proposals to switch. Switching clears the pool and keeps
the pin. The actual admission checks still enforce decoded, encoded and
page limits even with optimistic estimates. Stale statistics can waste
work. The caller calibrates times and sizes, which are not measured on
each production read. A callback error may follow a prefix and a policy
change, but does not add history.

### Keeping pages across a change of path

Three opt-in settings separate the choice of path from what happens to
the pool. The defaults above are unchanged.

- `with_retention(Retention::Keep)`: a change of path keeps the resident
  pages. The pool only widens to what the new path admits, so leaves read
  for hot ranges survive the buffered scans of new ones. A path that uses
  fewer kinds of page than the pool holds gives the others back once it
  has run for a whole history of consecutive calls: leaves when the branch
  path stays, everything when the buffered path stays. Admission enforces
  the decoded, encoded and page limits as before. `retained()` reports the
  widest path whose pages may still be resident.
- `with_evaluation(Evaluation::Window)`: savings and probe costs span the
  same queries. Every query of the history is taken to reuse what the
  request can, the widest part of it that one earlier query covered, for
  the descent and for the leaves alike. With a branch forecast the leaf
  path is credited with the same descent saving as the branch path. A
  leaf that no earlier scan of the current pool read is a miss that fills
  the pool, and no longer lowers the measured reuse. Only misses on leaves
  expected to be resident do.
- `with_shadow_descents(pages)`: while the buffered path runs, sampled
  descents record the addresses of the branches they decoded in a
  first-in first-out set of that many pages. The smoothed fraction found
  again replaces a lower forecast, so a pessimistic branch estimate is
  revisited without trying the path. Scans that are not sampled are not
  seen, which can only lower the fraction. Needs calibration.

The controller takes a path that is cheaper in time and in memory at
once, and holds the first proposal of one that costs more memory until
the next request proposes it again. That damps refilling an emptied pool.
A kept pool is not emptied, so under `Retention::Keep` a path whose pages
are resident is taken at its first proposal, and a wider one at its second
proposal since the pool last narrowed, adjacent or not. Each wider path
counts its own proposals, so two of them proposed in turn are both taken.

`with_measured_costs` has the dispatcher measure the probe and fill costs on
its sampled scans instead of taking them from the caller: it reads the clock
around every pool lookup and admission of such a scan. A cost smaller than
the clock's own time is reported as `MeasuredCost::BelowLimit` and planned
with as that limit, not as zero; a cost no scan has paid is `Unobserved` and
the caller's value stands. Measured in
[tools/bench](../tools/bench/README.md#the-dispatcher-measuring-its-own-probe-and-fill-costs). Hot ranges that
alternate with new ones are then each read by their own path.

[AdaptiveRanges.retention_agrees](../lean/DurableSessions.lean) extends the
model below to one pool that outlives the requests. Before each request any
part of it may be given back, and each request may take any of the three
paths. Completed scans of the same intervals then return the same ordered
lists as scans that start from an empty pool. `release_valid` shows that
giving pages back passes no limit. The model is handwritten. It covers
neither the choice of path nor the Rust queues that move between the
branch-only and all-page layouts. The
[tests](../tests/session_pool_review.rs) force every order of paths under
each limit, and [these](../tests/adaptive_focus.rs) check the choices by
counters. See the [measurements](../tools/bench/README.md).

### End-to-end comparison

The four-plan results below are from `6f51e0a`. The command now runs the seven plans in the next section.

Median milliseconds per 48-query batch, including selection, population,
switches and cleanup. The last column counts buffered, branch and leaf
choices in one adaptive batch.

| Pattern | Budget | Buffered | Branches | Leaves | Adaptive | Choices |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Disjoint within history | 512 KiB | 6.863 | 6.777 | 8.051 | 6.987 | 48 / 0 / 0 |
| Repeated | 512 KiB | 6.499 | 6.299 | 0.984 | 1.413 | 3 / 0 / 45 |
| Alternating with 50% overlap | 512 KiB | 6.695 | 6.511 | 1.125 | 1.555 | 3 / 0 / 45 |
| Repeated | 64 KiB | 6.880 | 6.607 | 7.104 | 6.641 | 3 / 45 / 0 |
| Repeated, disjoint, repeated | 512 KiB | 7.022 | 6.781 | 3.754 | 4.294 | 23 / 0 / 25 |

Use a fixed leaf plan for known, stable reuse that fits. The adaptive
plan pays for exploration but avoids keeping leaves for disjoint ranges.
The three phases last 16 queries each. A small timing gap is inconclusive.

WSL Linux, Rust 1.100.0 release, one pinned CPU, warm OS cache. Five
processes each ran 12 rotations of four plans per condition, giving 60
samples per cell. Each starts with a fresh session on a generated
65,536-row Postcard tree. Each scan checks 4,096 ordered values using a
16 KiB window. Session opening and scratch allocation are outside timing.
The eight-query history is shorter than the disjoint cycle of 16.
The estimates use the preceding 4,096-row measurements as a guide:
84 microseconds for decoding, 12 for full probing, 100 for population,
2,400 branch bytes and 219,200 total bytes. The assumed descent, branch
probe and branch fill costs are 2, 0.2 and 2 microseconds. These inputs
are specific to this experiment. The [driver](../tests/adaptive_ranges.rs)
prints times in microseconds and selection counts.

```sh
cargo +1.100.0 test --release --locked --all-features --test adaptive_ranges -- --ignored --nocapture
```

[AdaptiveRanges.strategies_agree](../lean/DurableSessions.lean) connects
the [dispatcher](../src/durable_bplus_tree/session/capacity/ranges.rs)
to the buffered, borrowed descent and leaf reuse models. For any two
sequences of strategy decisions, completed scans of the same intervals
on the same valid pinned tree return identical ordered lists. The model
assumes the leaf trace resolves to that tree. It does not verify physical
I/O, Rust extraction, timing estimates or optimality.

## Self-calibration

Use the same session and range query as above. Enable feedback once, before
the first query. These are the settings used for the sampled column below.

```rust,ignore
let mut scans = scans
    .with_calibration(std::num::NonZeroU64::new(4).unwrap())
    .with_sample_interval(std::num::NonZeroUsize::new(8).unwrap());
```

By default feedback is off. With calibration alone, every scan is measured.
The interval spaces measurements out while estimated range mass and strategy
stay stable. Changes trigger a new sample. Only successful, nonempty scans
advance the interval and history. Inspect the last sample with
`scans.calibration()`. Changing mass starts a new series.

- Time leaf decoding including validation, excluding file reads and callbacks.
  Estimate cold cost by multiplying observed time per miss by total leaves.
  Keep the prior cold estimate on all hits. Smooth new observations with
  weight 1/divisor. The first observation with misses sets the estimate.
- Discount the predicted savings of the active cache by its smoothed hit
  fraction. Skip compulsory population after a switch. Probe, fill and
  descent costs still come from the caller.
- Measure retained decoded payload with the pool's `Sizing` rules, including
  vector capacities and reported nested allocations. Estimate demand from
  decoded pages even when the cache is disabled or full. Branch hits can
  conservatively count newly retained pages twice. An unknown size gets
  the maximum forecast. Admission always enforces the separate budget.
  These figures exclude allocator overhead, cache tables and scratch buffers.
  They cannot bound process RSS.

Branch probes include the root on a hit, matching `scan_cache_stats`.
The leaf plan borrows resident pages. The [session cost proposal](../tools/bench/cache-cost-model.md)
uses a separate frame memo and forecasts hits from capacity. Here the
controller learns from observed reuse without assuming a replacement order.

Median milliseconds per 48 scans under the preceding conditions, with 14
rotations of seven plans per process and five processes (70 batches per cell).
Informed uses the earlier estimates. Bad seed sets leaf decode time to zero
and full bytes to the largest u64. Both feedback columns start from that
same bad seed. Every scan checks ordered values and count.

| Pattern | Buffered | Branches | Leaves | Informed | Bad seed | Every scan | Sampled |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Disjoint | 6.727 | 6.679 | 7.784 | 6.818 | 6.823 | 7.948 | 6.847 |
| Repeated | 6.574 | 6.414 | 0.961 | 1.393 | 6.518 | 1.494 | 1.425 |
| Half overlap | 6.555 | 6.298 | 1.104 | 1.524 | 6.344 | 1.624 | 1.555 |
| Repeated, 64 KiB | 6.650 | 6.379 | 6.956 | 6.460 | 6.414 | 7.660 | 6.596 |
| Three phases | 6.706 | 6.620 | 3.812 | 4.279 | 6.589 | 4.671 | 4.206 |

On repeated ranges with 512 KiB, the sampled controller chose leaf reuse
for 45 or 46 of 48 queries. A known good fixed leaf plan still wins there.
Sampling reduced measurement overhead on disjoint and budget-limited scans.
Small differences may reflect machine noise. This measures warm reads only.

[AdaptiveRanges.arbitrary_predictions_agree](../lean/DurableSessions.lean)
models [calibration](../src/durable_bplus_tree/session/capacity/calibration.rs)
as arbitrary feedback over completed rows and observations. Even incorrect
predictions and different starting states give the same ordered results
on the same valid pinned tree under the scan assumptions above. This is a
model proof of result independence. Rust instrumentation, memory accounting
accuracy and the quality of the forecasts are outside its scope.

## Branch capacity prior

For short scans, even disjoint keys can share the same descent. Enable
the [FIFO model](../tools/bench/cache-cost-model.md#hit-rate-from-capacity)
on the controller above when the accessed widths and mean branch sizes
are known. These inputs describe the workload and representation, not
properties promised by the collection.

```rust,ignore
use std::num::{NonZeroU32, NonZeroUsize};
let widths = [16, 256].map(|n| NonZeroU32::new(n).unwrap());
let scans = scans.with_branch_prior(
    &widths,
    NonZeroUsize::new(400).unwrap(), // mean resident bytes per branch
    NonZeroUsize::new(128).unwrap(), // mean encoded bytes per branch
);
let forecast = scans.branch_forecast().unwrap();
```

The effective capacity is the smallest of the page cap and the two byte
limits divided by their respective mean page sizes. Reserve one slot for
the root. For the other levels solve the occupancy equation by bisection
once at configuration. An empty width list means only the root is a branch.
The forecast uses uniform independent references within each level.
Skew, sweeps and variable sizes can bias it. Actual admission still uses
measured charges.

- For a cold start, cap the steady probability at level width w by j/w
  after j earlier scans, counting the root as width one. Average across
  levels and the history horizon. This is a warmup heuristic. The first
  physical scan is empty of hits. The controller still requires switch
  confirmation and amortizes branch fill cost over the forecast horizon.
- Once active, initialize from steady state and smooth comparable sampled
  branch hits including the root, even before the pool is full. The first
  fill is excluded. Leaf reuse still depends on logical overlap. No forced
  exploration occurs if a pessimistic model keeps branches inactive.
- Without this option the original overlap-based plan is unchanged.
  With a single lookup, prefer skipping the setup.

[AdaptiveRanges.capacity_predictions_agree](../lean/DurableSessions.lean)
specializes result independence to arbitrary starting rates and a moving
average. The correction stays within bounds for positive divisors and
bounded samples. The [Rust solver](../src/durable_bplus_tree/session/capacity/prior.rs)
is tested against reference points. Its numerical accuracy and the Rust
execution path are outside the Lean proof.

### First horizon measurements

WSL Linux, Rust 1.100.0 release, one pinned CPU, warm OS cache. Each
fresh session scans 64 disjoint ranges of 16 u64 keys on a 65,536-row
Postcard tree with u64 values. Steps are 16 and 1,008 keys respectively.
All modes use 16 KiB of decoded payload budget, divisor four, sampling
interval eight and a 64-query horizon. The prior uses mean sizes of
400 decoded and 128 encoded bytes. Widths are [1, 4] and [16, 256].
The deliberately wrong model uses [1, 1] in both cases.

| Layout | First 64 predicted | Measured from empty | Feedback only | With prior | Wrong prior |
| --- | ---: | ---: | ---: | ---: | ---: |
| Dense | 97.66% | 186/192 (96.88%) | 136.86 µs | 58.63 µs | 58.47 µs |
| Scattered | 55.83% | 110/192 (57.29%) | 134.94 µs | 108.62 µs | 107.11 µs |

The measured fraction comes from a separate branch-only pass over all
64 queries, including root probes. Feedback alone predicts no branch
savings for these disjoint intervals. Both priors selected branches from
query two onward. Even the wrong 98.44% forecast led to the same choice,
so better accuracy did not deliver extra speed over that optimistic guess.

Times are medians of 300 batches per cell (five processes, 60 rotations).
They include configuration, selection and ordered row checks, excluding
opening the session and allocating scratch. The first lookup including
setup rose from 2.69 to 2.86 µs dense and 2.86 to 3.64 µs scattered.
These two synthetic workloads do not establish a general speedup.

```sh
cargo +1.100.0 test --release --locked --all-features --test adaptive_ranges compare_prior -- --ignored --nocapture
```
