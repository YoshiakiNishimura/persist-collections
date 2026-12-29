"""Compare second passes. Dots are medians, whiskers min/max."""
import csv
import math
from pathlib import Path
from statistics import median
import sys

path = Path(sys.argv[1])
with path.open() as f:
    rows = list(csv.DictReader(f))
unit = 1 << 20
caps = sorted({int(r["cap_bytes"]) // unit for r in rows})
assert len(caps) > 1 and len(rows) == 4 * len(caps)**2
assert len({(r["count"], r["db_bytes"]) for r in rows}) == 1
assert all(not int(r["oom_kill"]) and not int(r["resident_before"]) for r in rows)
fresh = any(r.get("second_seed", "17") != "17" for r in rows)
if fresh:
    assert len({r["second_seed"] for r in rows}) == len(caps)
    for trial in range(1, len(caps)+1):
        sample = {(r["second_seed"], r["unique_first"], r["unique_second"], r["shared_keys"])
                  for r in rows if int(r["round"]) == trial}
        assert len(sample) == 1
        seed, first, second, shared = map(int, sample.pop())
        assert seed != 17 and 0 <= shared < min(first, second)
plans = {"pread": "#125891", "mapped": "#b84917"}
stats = {}
for cap in caps:
    for plan in plans:
        for phase in ("1", "2"):
            group = [r for r in rows if int(r["cap_bytes"]) == cap*unit
                     and r["pass"] == phase and r["plan"] == plan]
            assert sorted(int(r["round"]) for r in group) == list(range(1, len(caps)+1))
            rate = [int(r["count"])*1e9/int(r["read_ns"]) for r in group]
            tail = [int(r["p99_ns"])/1000 for r in group]
            volume = [int(r["io_bytes"])/unit for r in group]
            stats[cap, plan, phase] = (rate, tail, volume)
            print(cap, plan, phase, *(round(v, 3) for a in (rate, tail, volume)
                                       for v in (min(a), median(a), max(a))),
                  sum(v == 0 for v in volume))

svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="910" height="705">',
       '<rect width="100%" height="100%" fill="#f9fbfd"/>',
       '<g font-family="sans-serif" font-size="14" fill="#19334c">']


def label(x, y, text, color="#19334c"):
    svg.append(f'<text x="{x}" y="{y}" fill="{color}">{text}</text>')


scenario = "New trace" if fresh else "Same keys"
label(22, 26, f"{scenario}, second pass · median and range · memory cap includes file cache")
label(720, 26, "● pread", plans["pread"])
label(810, 26, "● mmap", plans["mapped"])
for i, title in enumerate(["Lookups / second (log)", "p99 µs (log)", "Linux read volume (MiB)"]):
    top = 75 + i*205
    label(22, top-19, title.removesuffix(" (log)") if fresh else title)
    values = [v for cap in caps for p in plans for v in stats[cap, p, "2"][i]]
    if i < 2 and not fresh:
        ticks = [10**e for e in range(math.floor(math.log10(min(values))),
                                      math.ceil(math.log10(max(values)))+1)]
        transform = math.log10
    else:
        step = max(1, math.ceil(max(values)/4))
        ticks = [step*j for j in range(5)]
        transform = float

    def y(v):
        return top+145*(transform(ticks[-1])-transform(v))/(transform(ticks[-1])-transform(ticks[0]))

    for tick in ticks:
        label(12, y(tick)+5, f"{tick:,}")
        svg.append(f'<path d="M100 {y(tick)} H880" stroke="#dce5ee"/>')
    for cap in caps:
        x = 130 + 710*(cap-caps[0])/(caps[-1]-caps[0])
        if i == 2:
            label(x-10, top+170, cap)
        for offset, (p, color) in zip((-7, 7), plans.items()):
            data = stats[cap, p, "2"][i]
            svg.append(f'<path d="M{x+offset} {y(min(data))} V{y(max(data))}" stroke="{color}" stroke-width="2"/>')
            svg.append(f'<circle cx="{x+offset}" cy="{y(median(data))}" r="5" fill="{color}"/>')
label(375, 690, "Service memory limit (MiB)")
path.with_suffix(".svg").write_text("\n".join(svg + ["</g></svg>"]))
