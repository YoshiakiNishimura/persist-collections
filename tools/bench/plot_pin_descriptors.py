"""Show all acquisition samples on a log scale, with no outlier trimming."""
import csv
import math
from pathlib import Path
from statistics import median

import sys
path=Path("measurements/fd353.csv" if sys.argv[1:]==["base"] else "measurements/fd352.csv")
rows=list(csv.DictReader(path.open()))
assert len(rows)==48
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="988" height="436">',
     '<rect width="100%" height="100%" fill="white"/>',
     '<g font-family="sans-serif" font-size="13" fill="#143553">',
     '<text x="16" y="22">Capture latency (µs, log scale) · 8 runs · 32 live views</text>',
     '<text x="656" y="22" fill="#a34a24">● independent descriptors</text>',
     '<text x="845" y="22" fill="#087861">● shared</text>']
for column,extra in enumerate(["0","12","24"]):
    x0=66+column*310
    svg.append(f'<text x="{x0}" y="53">Additional descriptors: {extra}</text>')
    for power in range(-1,6):
        y=326-power*50
        svg.append(f'<path d="M{x0} {y}h270" stroke="#e1e8eb"/>')
        if column==0:
            svg.append(f'<text x="56" y="{y+4}" text-anchor="end">{10**power}</text>')
    for j in [1,8,16,24,32]:
        svg.append(f'<text x="{x0+(j-1)*8.6}" y="397" text-anchor="middle">{j}</text>')
    for mode,color in [("before","#a34a24"),("after","#087861")]:
        group=[r for r in rows if r["extra"]==extra and r["mode"]==mode]
        assert [int(r["round"]) for r in group]==list(range(1,9))
        samples=[[int(ns)/1000 for ns in r["pins_ns"].split()] for r in group]
        peaks=[max(s) for s in samples]
        indices=[s.index(max(s))+1 for s in samples]
        totals=[sum(s) for s in samples]
        print(f"|{extra}|{mode}|{min(indices)}–{max(indices)}|{median(peaks):.2f} ({min(peaks):.2f}–{max(peaks):.2f})|{median(totals):.2f}|")
        for s in samples:
            assert len(s)==32
            for j,v in enumerate(s):
                svg.append(f'<circle cx="{x0+j*8.6:.1f}" cy="{326-50*math.log10(v):.1f}" r="2.2" fill="{color}" opacity=".6"/>')
svg.append('<text x="410" y="424">View number in capture order</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
