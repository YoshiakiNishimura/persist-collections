"""Summarize the three history placements from staggered.py --layouts."""
import sys
import csv
from pathlib import Path
from statistics import median

folder = Path(__file__).parent / "measurements"
bounded = sys.argv[1:] == ["--bounded"]
stem = "staggered444" if bounded else "staggered443"
plans = ("sidecar", "bounded" if bounded else "alternate", "inline")
with (folder / f"{stem}.csv").open() as f:
    rows = list(csv.DictReader(f))
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="720" height="190">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="110" y="26">Updates/s including drain</text>',
       '<text x="422" y="26">Arena bytes after drain</text>']
results = []
for plan in plans:
    runs = []
    for trial in range(1, 7):
        group = [r for r in rows if r["plan"] == plan and int(r["round"]) == trial]
        assert len(group) == 256
        end = group[-1]
        steps = sorted(int(r["step_ns"])/1e6 for r in group)
        runs.append([256e9/int(end["run_ns"]), steps[127], steps[253],
                     int(end["drain_ns"])/1e6, int(end["arena_bytes"]),
                     int(end["removed"]), max(int(r["live"]) for r in group)])
    results.append([median(col) for col in zip(*runs)])
    print(plan, [[round(f(col), 3) for f in (min, median, max)] for col in zip(*runs)])
for i, name in enumerate(plans):
    y = 62 + 49*i
    svg.append(f'<text x="14" y="{y}">{name}</text>')
    for j, x, color in [(0, 110, "#086977"), (4, 422, "#994416")]:
        value = results[i][j]
        width = 209*value/max(r[j] for r in results)
        svg.append(f'<rect x="{x}" y="{y-17}" width="{width}" height="22" fill="{color}"/>'
                   f'<text x="{x+width+9}" y="{y}">{value:g}</text>')
(folder / f"{stem}.svg").write_text("\n".join(svg+["</svg>"])+"\n")
