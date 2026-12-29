"""Median per-run timings for pinned mixed workloads."""
import csv
import sys
from pathlib import Path
from statistics import median
from collections import defaultdict

pipeline=sys.argv[1:]==["pipeline"]
redo=pipeline or sys.argv[1:]==["redo"]
path=Path("measurements/pinned350.csv" if pipeline else "measurements/pinned349.csv" if redo else "measurements/pinned348.csv")
shared=sys.argv[1:]==["shared"]
if shared:
    path=Path("measurements/pinned354.csv")
barrier=sys.argv[1:]==["barrier"]
if barrier:
    path=Path("measurements/pinned355.csv")
fixed=sys.argv[1:]==["fixed"]
if fixed:
    path=Path("measurements/pinned357.csv")
groups=defaultdict(list)
for row in csv.DictReader(path.open()):
    groups[int(row["width"]),row["engine"],int(row["round"])].append(row)
assert len(groups)==144
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="975" height="610">',
     '<rect width="100%" height="100%" fill="white"/>',
     '<g font-family="sans-serif" font-size="14" fill="#143553">',
     '<text x="16" y="24">Pinned mixed workload · 128 durable updates/run · 12 runs · medians</text>',
     '<text x="16" y="56">Rows / engine</text><text x="174" y="56">Cycles/s ↑</text>',
     '<text x="436" y="56">Commit µs ↓</text><text x="710" y="56">Both views µs ↓</text>']
data=[]
for width in (16,128):
    plans=("pc","redo32","redo128","replay","lmdb","redb") if redo else ("pc","inline","sqlite","lmdb","redb","rocksdb")
    if pipeline:
        plans=("pc","redo32","pipe32","prepared32","prepared64","redo128")
    if shared:
        plans=("prepared32","shared32","sqlite","lmdb","redb","rocksdb")
    if barrier:
        plans=("prepared32","syncPlain32","shared32","sync32","shared64","sync64")
    if fixed:
        plans=("shared32","fixed32","sqlite","lmdb","redb","rocksdb")
    for engine in plans:
        runs=[groups[width,engine,i] for i in range(1,13)]
        for run in runs:
            assert [int(r["step"]) for r in run]==list(range(1,129))
        rates=[128e9/sum(int(r["wall_ns"]) for r in run) for run in runs]
        pin,commit,read=[median(sum(int(r[k]) for r in run)/128000 for run in runs)
                         for k in ("pin_ns","commit_ns","read_ns")]
        tail=median(sorted(int(r["wall_ns"]) for r in run)[126]/1e6 for run in runs)
        worst=median(max(int(r["wall_ns"]) for r in run) for run in runs)/1e6
        extra=f"{worst:.2f}|" if redo or shared or barrier or fixed else ""
        opened=median(int(run[0]["open_ns"]) for run in runs)/1e6
        label=f"{width} / {engine}"
        data.append((label,median(rates),commit,read))
        print(f"|{label}|{median(rates):.0f} ({min(rates):.0f}–{max(rates):.0f})|"
              f"{tail:.2f}|{extra}{pin:.1f}|{commit:.1f}|{read:.1f}|{opened:.2f}|")
for i,row in enumerate(data):
    y=72+i*42+(i//6)*17
    svg.append(f'<text x="16" y="{y+16}">{row[0]}</text>')
    for j,x in enumerate((174,436,710),1):
        length=183*row[j]/max(r[j] for r in data)
        color=["#087861","#995321","#536981"][j-1]
        svg.append(f'<rect x="{x}" y="{y}" width="{length}" height="22" fill="{color}"/>'
                   f'<text x="{x+length+5}" y="{y+16}">{row[j]:.1f}</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
