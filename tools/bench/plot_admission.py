"""Paired admission experiment, run from tools/bench."""
import csv
from pathlib import Path
from statistics import median

path = Path("measurements/admission343.csv")
rows = list(csv.DictReader(path.open()))
assert len(rows) == 64
data = []
for keys in ["partition", "shared"]:
    for engine in ["history", "grouped"]:
        for suffix in ["", "-gate"]:
            name = engine + suffix
            g = [r for r in rows if r["engine"] == name and r["keys"] == keys]
            assert [int(r["round"]) for r in g] == list(range(1, 9))
            rates = [256e9/int(r["wall_ns"]) for r in g]
            tails = [int(r["p99_ns"])/1e6 for r in g]
            if not suffix:
                baseline, latency = rates, tails
            ratio = median(a/b for a,b in zip(rates, baseline))
            tail_ratio = median(a/b for a,b in zip(tails, latency))
            retries = median(int(r["retries"]) for r in g)
            label = keys + " / " + name
            data.append((label, median(rates), median(tails), retries))
            print(f"|{label}|{median(rates):.0f} ({min(rates):.0f}–{max(rates):.0f})|"
                  f"{ratio:.2f}|{median(tails):.1f}|{tail_ratio:.2f}|{retries:g}|")

svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="985" height="480">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<g font-family="sans-serif" font-size="14" fill="#143553">',
       '<text x="16" y="25">Admission before MVCC snapshot · four writers · eight rounds · medians</text>']
for j,heading in enumerate(["Updates/s ↑","p99 ms ↓","Retries per 256 updates ↓"], 1):
    x = 212 + (j-1)*255
    svg.append(f'<text x="{x}" y="57">{heading}</text>')
    for i,row in enumerate(data):
        y = 74 + 45*i + 9*(i//2)
        color = "#087861" if i%2 else "#536981"
        width = 178*row[j]/max(1,max(r[j] for r in data))
        if j == 1:
            svg.append(f'<text x="16" y="{y+16}">{row[0]}</text>')
        svg.append(f'<rect x="{x}" y="{y}" width="{width}" height="22" fill="{color}"/>'
                   f'<text x="{x+width+5}" y="{y+16}">{row[j]:.1f}</text>')
path.with_suffix(".svg").write_text("\n".join(svg + ["</g></svg>"])+"\n")
