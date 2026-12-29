"""Separate preparation from the first segment change, charging both to throughput."""
import csv
from collections import defaultdict
from pathlib import Path
from statistics import median

path = Path("measurements/pinned358.csv")
groups = defaultdict(list)
for r in csv.DictReader(path.open()):
    groups[int(r["width"]), r["engine"], int(r["round"])].append(r)
assert len(groups) == 144
data = []
for width in (16, 128):
    for size in (32, 64):
        for mode in ("fixed", "warm", "async"):
            engine = mode + str(size)
            stats = []
            for i in range(1, 13):
                rows = groups[width, engine, i]
                assert [int(r["step"]) for r in rows] == list(range(1, 129))
                prep = int(rows[0]["setup_ns"])
                walls = [int(r["wall_ns"]) for r in rows]
                commits = [int(r["commit_ns"])/1e6 for r in rows]
                ordinary = [t for j,t in enumerate(commits) if j%size and j != 127]
                stats.append((128e9/(prep+sum(walls)), prep/1e6, commits[size],
                              median(ordinary), sorted(walls)[126]/1e6, commits[-1]))
            rate, setup, switch, normal, tail, end = map(median, zip(*stats))
            label = f"{width} / {engine}"
            data.append((label,rate,switch,tail))
            print(f"|{label}|{rate:.0f} ({min(stats)[0]:.0f}–{max(stats)[0]:.0f})|"
                  f"{setup:.3f}|{switch:.3f}|{normal:.3f}|{tail:.3f}|{end:.3f}|")
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="964" height="500">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<g font-family="sans-serif" font-size="14" fill="#16344c">',
       '<text x="16" y="25">Rows / engine</text><text x="160" y="25">Cycles/s incl. setup</text>',
       '<text x="425" y="25">First rotation commit (ms)</text><text x="690" y="25">Cycle p99 (ms)</text>']
for i,row in enumerate(data):
    y=45+i*36+(i//3)*6
    svg.append(f'<text x="16" y="{y+15}">{row[0]}</text>')
    for j,x in enumerate((160,425,690),1):
        w=180*row[j]/max(r[j] for r in data)
        color=("#38759c","#ac5022","#13765b")[i%3]
        svg.append(f'<rect x="{x}" y="{y}" width="{w:.1f}" height="20" fill="{color}"/>'
                   f'<text x="{x+w+5:.1f}" y="{y+15}">{row[j]:.2f}</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
