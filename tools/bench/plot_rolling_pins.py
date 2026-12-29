"""Verify per-request counters and plot whole-run cost, latency and retained history."""
import csv
import gzip
from collections import defaultdict
from pathlib import Path
from statistics import median
import sys

path = Path(sys.argv[1])
with path.open() as f:
    rows = list(csv.DictReader(f))
raw = defaultdict(list)
checks = defaultdict(list)
with gzip.open(path.with_suffix(".raw.csv.gz"), "rt") as f:
    for row in csv.DictReader(f):
        key = row["round"], row["mode"]
        if row["kind"] == "validation":
            checks[key].append(int(row["ns"]))
        else:
            assert row["kind"] == "request"
            raw[key].append(tuple(int(row[k]) for k in ("ns", "total_ns", "pending")))

modes = ["eager", "throttle", "worker", "defer"]
if "wake" in {r["mode"] for r in rows}:
    modes = ["throttle","full","gate","wake"]
    assert len({r["reclaimed_bytes"] for r in rows}) == 1
assert len(rows) == len(modes)**2
assert len({(r['cycles'], r['hold'], r['cap']) for r in rows}) == 1
series = {}
for r in rows:
    key = r["round"], r["mode"]
    hold = int(r["hold"])
    cycles = int(r["cycles"])
    steps = hold * cycles
    assert len(raw[key]) == steps and len(checks[key]) == cycles
    for i, (commit, total, pending) in enumerate(raw[key]):
        assert commit <= total and i % hold + 1 <= pending <= i + 1
    assert int(r["peak_pending"]) == max(p for _, _, p in raw[key])
    assert int(r["removed"]) <= steps
    if r["mode"] == "worker":
        assert int(r["calls"]) + int(r["merged"]) == steps
    assert int(r["elapsed_ns"]) >= int(r["joined_ns"]) >= int(r["foreground_ns"])
    series[key] = [steps*1e9/int(r["elapsed_ns"]), int(r["step_p99"])/1e6,
                   int(r["peak_pending"]), (int(r["elapsed_ns"])-int(r["foreground_ns"]))/1e6,
                   int(r["step_p50"])/1e6, int(r["step_max"])/1e6, int(r["calls"])]

svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="920" height="498">',
       '<rect width="100%" height="100%" fill="#f8fafc"/>',
       '<g font-family="sans-serif" font-size="14" fill="#163452">']


def label(x, y, text):
    svg.append(f'<text x="{x}" y="{y}">{text}</text>')


label(20, 26, f"MVCC · {cycles} overlapping readers in succession · {steps:,} updates per trial · median and range")
for col, title in enumerate(["Updates/s including drain", "Step p99 (ms)", "Peak pending deltas", "Join + drain (ms)"]):
    x = 20 + (col % 2) * 454
    y = 63 + (col // 2) * 218
    label(x, y, title)
    scale = 248/max(1, max(v[col] for v in series.values()))
    for mode, color in zip(modes, ['#577695', '#00776b', '#855491', '#ac5533']):
        vals = [series[str(i), mode][col] for i in range(1, len(modes)+1)]
        lo, mid, hi = min(vals), median(vals), max(vals)
        y += 42
        label(x, y, mode)
        svg.append(f'<rect x="{x+78}" y="{y-15}" width="{mid*scale}" height="18" fill="{color}"/>')
        svg.append(f'<path d="M{x+78+lo*scale} {y-6} H{x+78+hi*scale}" stroke="#1d3447"/>')
        label(x+340, y, f"{mid:,.2f}")
label(20, 482, "Pending = published minus reported removals at each step, including protected history.")
path.with_suffix(".svg").write_text("\n".join(svg + ["</g></svg>"]))
for mode in modes:
    vals = [series[str(i), mode] for i in range(1, len(modes)+1)]
    print(mode, *(round(median(v), 2) for v in zip(*vals)))
