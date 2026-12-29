"""Median paired changes. Keep the order of rounds for host drift."""
import csv
import sys
from pathlib import Path
from statistics import median

policies = sys.argv[1:] == ["policies"]
path = Path("measurements/cert327.csv" if policies else "measurements/cert326.csv")
modes = ["fixed","defer","adaptive","both"] if policies else ["direct","0","180"]
clients = ["4","8"] if policies else ["1","4","8"]
ranges = sys.argv[1:] == ["ranges"]
labels = ["split","hot"]
if ranges:
    path = Path("measurements/cert328.csv")
    modes = ["direct","fixed","both"]
    clients = ["4","8"]
    labels = ["partition","shared"]
colors = ["#325999","#118075","#bd642c","#704ca4"]
rows = list(csv.DictReader(path.open()))
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="790" height="558">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<g font-family="sans-serif" font-size="15" fill="#203753">',
       '<text x="20" y="28">Updates/s · six paired rounds · direct (blue), drain (green), wait ≤180 µs (orange)</text>']
if policies:
    svg[-1] = '<text x="20" y="28">Updates/s · fixed (blue), defer (green), adaptive (orange), both (purple)</text>'
if ranges:
    svg[-1] = '<text x="20" y="28">Range updates/s · direct (blue), fixed (green), adaptive + defer (orange)</text>'
for i,(keys,n) in enumerate((k,c) for k in labels for c in clients):
    y = 45+i*(124 if policies or ranges else 85)
    svg.append(f'<text x="5" y="{y+33}">{keys} × {n}</text>')
    for j,(mode,color) in enumerate(zip(modes, colors)):
        g = [r for r in rows if (r["keys"],r["clients"],r["window"]) == (keys,n,mode)]
        assert [int(r["round"]) for r in g] == list(range(1,9 if policies else 7))
        rates = [256e9/int(r["wall_ns"]) for r in g]
        if not j:
            base = rates
        ratios = [b/a for a,b in zip(base,rates)]
        tail = median(int(r["p99_ns"]) for r in g)/1e6
        retries = median(int(r["retries"]) for r in g)
        pubs = median(sum(int(r[f"g{c}"]) for c in range(1,9)) for r in g)
        print(f'|{keys} × {n}|{mode}|{median(rates):.0f} ({min(rates):.0f}–{max(rates):.0f})|'
              f'{median(ratios):.2f}×|{tail:.1f}|{retries:g}|{pubs:g}|')
        width = 555*median(rates)/max(256e9/int(r["wall_ns"]) for r in rows)
        top = y+j*22
        svg.append(f'<rect x="110" y="{top}" width="{width}" height="18" fill="{color}"/>'
                   f'<text x="{118+width}" y="{top+15}">{median(rates):.0f}</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
