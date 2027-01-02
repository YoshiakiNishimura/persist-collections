# A cost model for choosing a session's caches

This is a proposal, written for an optimizer that picks a cache strategy for a
pinned read session. It is not implemented. Its measurements were made with the
library at `fb0b08d`. Each part says whether it rests on a
measurement in this directory, on a formula from the literature, or on an
assumption that has not been tested.

The measurements are those of [Batches of ranges](README.md#batches-of-ranges).
They come from one machine. No number below is meant as a constant: every number
that depends on the machine, the allocator or the store is a parameter, and
[Parameters and where they come from](#parameters-and-where-they-come-from)
names the run that gives it.

## What is chosen

The input is a set of ranges over one pinned generation. Every strategy returns
the same rows in the same order with the same multiplicity, so the choice is one
of representation only. The candidates differ in what the session keeps between
scans:

| Strategy | Kept | Library call |
| --- | --- | --- |
| none | nothing | `try_visit_ranges` |
| branches(C) | up to C decoded branch pages | `try_visit_ranges_cached` in a `Branches` session |
| leaves(B) | decoded leaves up to B encoded bytes | `try_visit_range_memoized` with a `ScanMemo` |

The model predicts, for a candidate, the time of a scan and the heap it takes.
The optimizer takes the fastest candidate whose heap fits the budget, and none
when no candidate is predicted faster.

## Inputs

| Symbol | Meaning | Source |
| --- | --- | --- |
| L | branch levels below the root | the pinned tree |
| n_1 .. n_L | branch pages on each level, from the top | the pinned tree, or rows and fan-out |
| S | scans of a batch: one per range for `Given`, one per run for `Auto` | the schedule |
| w_1 .. w_L | distinct pages of each level that the workload goes through | the workload; see [Access concentration](#access-concentration) |
| ρ | share of leaf visits that find the same bytes again in the memo | the workload |
| M | heap the caches may take | the caller |
| T_0 | time of a scan without a cache, for the workload's range length and value size | measured on the host |
| δ | time a branch hit saves against reading and decoding the page | measured on the host |
| m_b | heap of one held branch page | measured for the key type |

## Time with a branch cache

A descent probes the root and one branch on each level below it, L + 1 probes.
A probe that hits saves δ. With a hit rate h over all probes:

```text
T_branches = T_0 − (L + 1) · h · δ
gain       = (L + 1) · h · δ / T_0
```

What the formula says without any number:

- The saving of a scan does not depend on the range length or the value size.
  The gain as a ratio does, through T_0: long ranges and large values raise T_0
  and shrink the ratio.
- A strategy that makes fewer scans has fewer probes to save on. `Auto` with a
  bridge that joins a batch into one scan leaves the cache little to do.
- h counts the root, which a `Branches` session always holds. A cache of no
  capacity beyond the root still has h = 1 / (L + 1).

**Tested.** In the kept sessions with 8-byte values, warm, with `Given`, the net
time saved per counted hit was 307 to 327 ns for half of the 57 arms (median
321), over both range lengths, both layouts and all five limits. With 1 KiB
values it was 1080 to 1765 ns for ranges of 16 keys. So δ is stable across the
workload on one store and differs between stores: it is a parameter of the host
and the store, not a constant.

**Not tested.** For ranges of 256 keys with 1 KiB values the saving is the
difference of two times that are each a hundred times larger, and the runs do
not resolve it. Cold, the saving per hit spread from negative to 70 µs; the
formula is not validated there.

## Hit rate from capacity

The pool evicts in the order of admission: a hit does not move a page. For such
a cache under independent references, a page referenced with probability p per
probe is held with probability `p·τ / (1 + p·τ)`, where τ solves "the held pages
sum to the capacity". This is the standard characteristic-time approximation for
first-in-first-out caches. Applied to a tree:

```text
held(j)  = τ / (w_j + τ)                    probability that a page of level j is held
C − 1    = Σ_j  w_j · held(j)               solve for τ; the root takes one page
h        = (1 + Σ_j held(j)) / (L + 1)
```

The only inputs are the capacity in pages and the pages per level the workload
goes through. No timing enters.

**Tested** against the counted hit rates of scattered ranges, where w_j = n_j:

| Store | Pages held | Counted | Formula |
| --- | ---: | ---: | ---: |
| 8-byte values, levels 4, 64, 1024, 16384 | 32 | 0.336 | 0.371 |
| | 126 | 0.456 | 0.480 |
| | 503 | 0.576 | 0.598 |
| | 8067 | 0.872 | 0.870 |
| 1 KiB values, levels 4, 64, 1024 | 32 | 0.468 | 0.501 |
| | 128 | 0.626 | 0.659 |
| | 529 | 0.822 | 0.845 |

The formula is above the count by up to 0.035 where the cache is small. The
8-byte counts are converted from runs made before the session counted its
probes; the conversion is exact for the runs that have both.

**Condition.** The formula holds for the eviction order the pool has now. If
the pool came to move a page on a hit, the formula for that order would replace
it. References are assumed independent; a workload that sweeps would hit more.

### Access concentration

Concentration enters as w_j, the distinct pages of a level the workload goes
through, not as a separate factor. Two ways to get it:

- From the ranges: a batch of dense ranges over r rows goes through about
  `r / (rows per leaf · fan-out^(L − j))` pages of level j, at least one.
- From the session: in a session with an ample cache, the counted misses over a
  window are the distinct branch pages the window went through. The probes of
  `scan_cache_stats` give this without a model.

**Tested** only at the two ends: dense ranges, where every limit reached a hit
rate of 0.93 or more without the root, and scattered ranges, in the table
above. Workloads between the two, a hot part and a cold rest, were not run.

## Heap of a branch cache

The limit of a `Branches` policy counts encoded bytes. From `5ffd6a0` a session
can also be given a `MemoryBudget` of decoded bytes, which charges the page and
its links with their keys and leaves out the tables of the cache and the
allocator; the numbers below were measured without it and count all of the
heap. The heap follows the pages and their links:

```text
m_b = c + links · (size of a link + heap of its key)
C   = M / m_b                                 pages the budget holds
bytes to pass as the limit = C · encoded bytes per page
```

**Measured** with `cache_memory` on stores of 2 million rows, with the system
allocator of this machine:

| Key | Encoded per page | Heap per page | Heap / encoded |
| --- | ---: | ---: | ---: |
| `u64` | 122 | 372 | 3.05 |
| text, 16 bytes | 346 | 1012 | 2.92 |
| text, 64 bytes | 1115 | 1779 | 1.60 |
| text, 12 to 75 bytes | 787 | 1444 | 1.84 |

With c = 116 bytes and 16 links a page, the formula gives 372, 1012 and 1780 for
the first three. The value size does not enter: branches hold keys only, and the
heap per page was the same from 8 bytes to 4 KiB. The ratio to the encoded size
is not a constant, so a budget has to be turned into pages through m_b, not
through a ratio. A store of 17 branches took 6 to 7.5 times its encoded size,
because the tables of an almost empty cache are part of the heap.

## Leaf memo

A memo saves the decoding of a leaf, never its read, and only when the bytes
read are the bytes it holds. Its time per scan, against a scan without a cache:

```text
T_leaves = T_read_each + (1 − ρ) · T_decode + ρ · T_compare
```

`T_read_each` is not the read of T_0: the memoized scan reads every leaf by
itself, where the other scans read a window of several leaves at once.

**Measured** with `measure <bytes> memo`, warm:

| Condition | Time against no cache |
| --- | --- |
| values of 1 KiB and 4 KiB, batches that recur, memo holds them | 0.23 to 0.33 |
| values of 256 bytes, batches that recur, memo holds them | 0.42 to 0.49 |
| values of 8 bytes, ranges of 16 keys, batches that recur | 0.88 to 0.95 |
| values of 8 bytes, ranges of 1024 keys | 2.03 to 3.76 |
| memo that reused no leaf, values of 256 bytes and above | 1.02 to 1.44 |

So ρ and the value size decide, and a memo that reuses nothing, because it is
smaller than what recurs or because nothing recurs, costs more than no memo: it
copies and evicts without reusing. The rows with 8-byte
values show `T_read_each`: with small values the read by single leaves costs
more than the decoding it saves.

Its heap is about twice its limit for values of 256 bytes and above (2.01 to
2.25), because a held leaf is kept encoded and decoded. With 8-byte values held
as byte strings it was 3.0 to 6.6 times, by the key.

**Not modelled.** ρ as a function of the memo's limit. The formula of the branch
cache would apply to leaves referenced independently, but the measured cases are
pools of recurring batches, which are not.

## The choice

For each candidate, with the inputs above:

1. Turn the budget into a capacity: pages for branches through m_b, bytes for
   leaves through the measured heap per encoded byte.
2. Predict the hit rate: h from the formula, ρ from what recurs and fits.
3. Predict the time. Keep the candidate when it is below T_0 by more than the
   spread of the measurements that gave δ and T_0.
4. Among the kept candidates, take the fastest. With none kept, use no cache.

While the session runs, the counted hits and misses give h directly. When the
counted rate leaves the predicted one by more than the formula's error in the
table above, the workload is not the assumed one: take w_j from the misses and
choose again.

What the measurements say about the outcome, as observations, not as rules:

- A batch of one scan per range, ranges of 16 keys and 8-byte values gains most;
  it took 0.41 to 0.50 of the time with dense ranges, and 0.75 with scattered
  ranges and every branch held.
- For scattered ranges the capacity has to be near all the branches the workload
  goes through. Half of them left the gain within the spread.
- Branch caches and leaf memos answer different costs. A workload with large
  values that recurs gains from the memo and not from the branches; one with
  small values and new ranges gains from the branches and not from the memo.

## Parameters and where they come from

| Parameter | Run that gives it | Depends on |
| --- | --- | --- |
| T_0 | `multi_range measure <bytes> kept`, the session without a cache | host, store, range length, value size, page-cache state |
| δ | the same run: time saved against the session without a cache, per counted hit | host, store, key type |
| m_b | `cache_memory` | key type, allocator |
| heap per encoded byte of a memo | `cache_memory` | value type and size, allocator |
| error of the hit-rate formula | a `steady` run, counted against predicted | eviction order of the pool |
| spread | two arms that differ in nothing, in any of the runs | host, load |

Numbers in this document that are measurements of one machine, and so are
examples and not defaults: every time and ratio of times, δ, c = 116 bytes, the
heap per page, 0.035 as the error of the formula, and the 0.9 to 1.1 within
which two arms that differ in nothing moved. Numbers that are properties of the
format and carry over: the fan-out of 16, the L + 1 probes of a descent, and
that the root is always held.

## What this does not cover

- A device with a seek time. Every run is on a virtual disk, and the cold runs
  do not validate the time formula.
- Concurrent readers, and sessions that share a cache.
- Writes: a session pins one generation, and a new pin starts with an empty
  cache. The cost of refilling after each publication is not in the model.
- `All` sessions, and point lookups, which have their own counters.
- The cost of a hit itself; see [The copy on a hit](README.md#the-copy-on-a-hit).
  δ was measured at `fb0b08d`; the library has since changed what a hit copies,
  so δ has to be measured again, above all for keys that own heap.
- `try_visit_range_borrowed` and `AdaptiveRanges`, which came after the
  measurements: a session pool that holds leaves, and a controller that
  chooses from observed reuse. Their documentation is in
  [Pinned B+ tree scans](../../docs/pinned-scans.md). From `bdd650b` the
  controller takes the hit rate of [Hit rate from capacity](#hit-rate-from-capacity)
  as a prior for its branch path. What was measured of both is in
  [Leaves in the session's pool](README.md#leaves-in-the-sessions-pool) and
  [Ranges that change on the way](README.md#ranges-that-change-on-the-way):
  among it, that a leaf's saving is counted for the scans of the history
  that overlap the range asked for, and a branch's for every scan, so the
  two paths are not compared on the same footing. `Evaluation::Window` puts
  them on one, and `Retention::Keep` separates discarding from the choice of
  path; both are opt-in and measured in
  [One pool for every path](README.md#one-pool-for-every-path).
