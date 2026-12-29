"""Paired sync writes. Measure through final GC and compaction separately."""
import csv
from pathlib import Path
from statistics import median
import sys

path = Path(sys.argv[1])
with path.open() as f:
    rows = list(csv.DictReader(f))
limits = sorted({int(r["limit"]) for r in rows})
assert len(limits) == 2 and limits[0] == 0 and len(rows) == 16
assert len({r["count"] for r in rows}) == 1
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="890" height="360">',
       '<rect width="100%" height="100%" fill="#f8fafc"/>',
       '<g font-family="sans-serif" font-size="14" fill="#163452">']


def label(x, y, text):
    svg.append(f'<text x="{x}" y="{y}">{text}</text>')


label(20, 27, f'MVCC · {rows[0]["count"]} synchronous writes per pinned reader · median and range of 8 trials')
series = []
for limit in limits:
    group = [r for r in rows if int(r["limit"]) == limit]
    assert [int(r["round"]) for r in group] == list(range(1, 9))
    assert all(int(r["removed"]) == (0 if limit else int(r["count"])) for r in group)
    metrics = []
    for r in group:
        seconds = sum(int(r[k+"_ns"]) for k in ("write","validate","gc","compact"))/1e9
        metrics.append([int(r["count"])/seconds, int(r["p99_ns"])/1e6,
                        int(r["validate_ns"])/1e6, int(r["gc_ns"])/1e6,
                        int(r["p50_ns"])/1e6, int(r["compact_ns"])/1e6,
                        int(r["count"])*1e9/int(r["write_ns"])])
    series.append(list(zip(*metrics)))
    print(limit, *(round(median(v), 3) for v in series[-1]))
for i, title in enumerate(["Updates/s through compaction", "Commit p99 ms", "Validation ms", "History GC ms"]):
    x = 20 + (i%2)*440
    y = 69 + (i//2)*150
    label(x, y, title)
    scale = 225/max(max(s[i]) for s in series)
    for s, name, color in zip(series, ["Sidecar", "Inline"], ["#537495", "#00776b"]):
        lo, mid, hi = min(s[i]), median(s[i]), max(s[i])
        y += 46
        label(x, y, name)
        svg.append(f'<rect x="{x+72}" y="{y-16}" width="{mid*scale}" height="19" fill="{color}"/>')
        svg.append(f'<path d="M{x+72+lo*scale} {y-6} H{x+72+hi*scale}" stroke="#163452"/>')
        label(x+315, y, f'{mid:.3f}')
    print(title, [(round(min(s[i]), 3),round(max(s[i]), 3)) for s in series])
ratios = [b/a for a,b in zip(series[0][0],series[1][0])]
print("paired",median(ratios),sum(v>1 for v in ratios))
path.with_suffix(".svg").write_text("\n".join(svg + ["</g></svg>"]))
