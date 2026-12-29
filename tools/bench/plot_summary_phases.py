"""Report all phases, retaining chronological order and between-run variation."""
import csv
from pathlib import Path
from statistics import median

import sys
path = Path("measurements/phases338.csv" if sys.argv[1:] == ["slide"] else "measurements/phases337.csv")
sweep = sys.argv[1:] == ["overlap"]
if sweep:
    path = Path("measurements/overlap339.csv")
rows = list(csv.DictReader(path.open()))
assert len(rows)==(112 if sweep else 160)
phases = ["small","wide","changing","wide_again","small_again"]
modes = ["scan","delta","auto","stable"]
if sys.argv[-1] == "slide":
    modes = ["delta","stable","slide","stable-slide"]
if sweep:
    phases = ["95","75","60","50","40","25","5"]
    modes = ["delta","slide"]
colors = ["#536981","#8864a4","#ba5525","#087861"]
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="920" height="475">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<g font-family="sans-serif" font-size="15" fill="#162c43">',
       '<text x="20" y="28">Median durable updates/s · four writers · eight rounds</text>']
if sweep:
    svg[-1] = svg[-1].replace("four writers", "two writers")
for j,mode in enumerate(modes):
    svg.append(f'<text x="{385+j*120}" y="28" fill="{colors[j]}">■ {mode}</text>')
values = []
for phase in phases:
    rates = []
    for mode in modes:
        g = [r for r in rows if r["phase"]==phase and r["mode"]==mode]
        assert [int(r["round"]) for r in g]==list(range(1,9))
        rate = [(64e9 if sweep else 128e9)/int(r["wall_ns"]) for r in g]
        rates.append(median(rate))
        tail,scans,inc,switches = [median(int(r[k]) for r in g)
                                  for k in ["p99_ns","scans","incremental","switches"]]
        print(f"|{phase}|{mode}|{median(rate):.0f} ({min(rate):.0f}–{max(rate):.0f})|"
              f"{tail/1e6:.2f}|{scans:g}|{inc:g}|{switches:g}|")
    values.append(rates)
for i,phase in enumerate(phases):
    x=24+i*128 if sweep else 18+i*180
    if sweep:
        phase += "% overlap"
    svg.append(f'<text x="{x+(36 if sweep else 72)}" y="451" text-anchor="middle">{phase}</text>')
    for j,v in enumerate(values[i]):
        h=320*v/max(map(max,values))
        svg.append(f'<rect x="{x+j*38}" y="{420-h}" width="33" height="{h}" fill="{colors[j]}"/>'
                   f'<text x="{x+j*38+16}" y="{413-h}" font-size="12" text-anchor="middle">{v:.0f}</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
