"""Screen paired point-read runs against targets, without predicting SSD latency."""
import argparse
import csv
import math
from collections import defaultdict
from pathlib import Path
from statistics import median

MIB = 1 << 20


def positive(text):
    value = float(text)
    if not math.isfinite(value) or value <= 0:
        raise ValueError("expected a finite positive number")
    return value


def screen(rows, qps, p99_us, phase=2):
    groups = defaultdict(dict)
    traces = {}
    digests = {}
    for r in rows:
        if int(r["pass"]) != phase:
            continue
        trial = int(r["round"])
        name = r["plan"]
        if r.get("layout"):
            name += "/" + r["layout"]
        group = (name, int(r["cap_bytes"]))
        count, elapsed, tail, volume = (int(r[k]) for k in
                                       ("count", "read_ns", "p99_ns", "io_bytes"))
        if (min(count, elapsed, group[1]) <= 0 or min(tail, volume) < 0
                or int(r["oom_kill"]) or int(r["resident_before"]) or r.get("batch_size")):
            raise ValueError("expected successful cold-start unbatched point-read profiles")
        if r.get("layout"):
            digest = r.get("trace_sha256")
            if not digest or digests.setdefault((trial,r["layout"]),digest)!=digest:
                raise ValueError("missing or inconsistent trace digest")
        trace = (count, int(r["second_seed"]))
        if traces.setdefault(trial, trace) != trace or trial in groups[group]:
            raise ValueError("unpaired traces or duplicate trials")
        groups[group][trial] = (count * 1e9 / elapsed, tail / 1000, volume / count, int(r["max_events"]) > 0)
    if not groups or any(set(g) != set(traces) for g in groups.values()):
        raise ValueError("no data or inconsistent trial coverage")
    for (plan, cap), group in sorted(groups.items()):
        rates, tails, volumes, capped = zip(*group.values())
        matches = sum(rate >= qps and tail <= p99_us for rate, tail, _, _ in group.values())
        traffic = [v * qps / MIB for v in volumes]
        yield (plan, cap / MIB, matches, len(group), sum(capped), median(rates),
               min(tails), max(tails), min(traffic), median(traffic), max(traffic))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", type=Path)
    parser.add_argument("--qps", required=True, type=positive)
    parser.add_argument("--p99-us", required=True, type=positive)
    parser.add_argument("--phase", choices=[1, 2], default=2, type=int)
    args = parser.parse_args()
    with args.csv.open() as f:
        result = list(screen(csv.DictReader(f), args.qps, args.p99_us, args.phase))
    print(f"Pass {args.phase} · target {args.qps:g} reads/s and p99 <= {args.p99_us:g} µs")
    print("|Plan|Cap MiB|Runs meeting both|Cap events (runs)|Median reads/s|Observed p99 µs range|"
          "Estimated guest MiB/s at target (median, range)|")
    print("|---|---:|---:|---:|---:|---:|---:|")
    for plan, cap, ok, n, capped, rate, low, high, a, b, c in result:
        print(f"|{plan}|{cap:g}|{ok}/{n}|{capped}/{n}|{rate:,.0f}|{low:.1f}–{high:.1f}|"
              f"{b:.2f} ({a:.2f}–{c:.2f})|")
    print("\nCaps include the process and Linux file cache. Matches count measured runs.")
    print("Traffic assumes unchanged bytes/read. Physical SSD IOPS and future p99 are unknown.")


if __name__ == "__main__":
    main()
