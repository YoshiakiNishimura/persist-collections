"""Prediction errors and retrospective decisions, never feed actuals to sampling."""
import csv
from collections import defaultdict
from pathlib import Path
from statistics import median
import sys

groups = defaultdict(list)
with open(sys.argv[1]) as f:
    for r in csv.DictReader(f):
        groups[r["case"],r["method"]].append(r)
assert len(groups)==15
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="860" height="650" font-family="sans-serif" fill="#162f46">',
     '<rect width="100%" height="100%" fill="white"/>',
     '<text x="20" y="32">Boundary layout · signed error (%) · 10th to 90th percentile and median</text>']
print('|分布 / 標本|密配置誤差 %|境界誤差 % 中央 [p10–p90]|過小推定で境界選択 / 過大推定で密配置|推定 µs|')
print('|---|---:|---:|---:|---:|')
y=72
for (case,method),rows in groups.items():
    assert {int(r["round"]) for r in rows}==set(range(24)) and len(rows)==24
    def errors(layout):
        return sorted(100*(int(r[layout+"_est"])/int(r[layout+"_actual"])-1) for r in rows)
    d=median(errors("dense"))
    xs=errors("boundary")
    lo,mid,hi=xs[2],median(xs),xs[21]
    under=sum(x<=-5 for x in xs)
    over=sum(x>5 for x in xs)
    cost=median(int(r["estimate_ns"]) for r in rows)/1000
    print(f'|{case} / {method}|{d:+.1f}|{mid:+.1f} [{lo:+.1f}–{hi:+.1f}]|{under} / {over}|{cost:.0f}|')
    color={"stride":"#b34e25","jitter":"#3173b2","block":"#007963","known":"#3173b2","scan":"#b34e25"}[method]
    svg.append(f'<text x="20" y="{y+5}">{case} / {method}</text><line x1="{455+lo*2.5}" x2="{455+hi*2.5}" y1="{y}" y2="{y}" stroke="{color}" stroke-width="4"/><circle cx="{455+mid*2.5}" cy="{y}" r="6" fill="{color}"/><text x="760" y="{y+5}">{mid:+.1f}%</text>')
    y+=36
for tick in (-100,-50,0,50,100):
    x=455+tick*2.5
    svg.append(f'<path d="M{x} 47 V600" stroke="#153d5d" opacity=".26"/><text x="{x}" y="630" text-anchor="middle">{tick}</text>')
Path(sys.argv[2]).write_text("\n".join(svg+["</svg>\n"]))
