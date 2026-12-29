"""Paired ratios and batch statistics. Lower elapsed time improves throughput."""
import csv
import sys
from itertools import product
from pathlib import Path
from statistics import median

feedback = sys.argv[1:] == ["feedback"]
path = Path("measurements/admission345.csv" if feedback else "measurements/admission344.csv")
rows = list(csv.DictReader(path.open()))
assert len(rows)==96
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="930" height="458">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<g font-family="sans-serif" font-size="14" fill="#143553">',
       '<text x="18" y="25">MVCC admission / baseline · six paired runs · 256 updates each</text>',
       '<text x="18" y="56">Writers / rows / range</text>']
if feedback:
    svg[-2] = svg[-2].replace("MVCC admission / baseline", "Admission feedback / ordinary gathering")
values = []
for n,w,key in product(["4","8"], ["64","1024"], ["partition","shared"]):
    subset = [r for r in rows if (r["clients"],r["width"],r["keys"])==(n,w,key)]
    off,on = [[r for r in subset if r["feedback" if feedback else "gate"]==flag] for flag in "01"]
    for group in (off,on):
        assert [int(r["round"]) for r in group]==list(range(1,7))
    rate = [int(a["wall_ns"])/int(b["wall_ns"]) for a,b in zip(off,on)]
    tail = [int(b["p99_ns"])/int(a["p99_ns"]) for a,b in zip(off,on)]
    def field(rs,k):
        return median(int(r[k]) for r in rs)
    def groups(rs):
        return median(sum(int(r[f"b{i}"]) for i in range(1,9)) for r in rs)
    label = f"{n} / {w} / {key}"
    values.append((label,median(rate),median(tail)))
    if feedback:
        print(f"|{label}|{median(rate):.2f} ({min(rate):.2f}–{max(rate):.2f})|"
              f"{median(tail):.2f} ({min(tail):.2f}–{max(tail):.2f})|"
              f"{field(off,'gather_ns')/1e6:.2f}→{field(on,'gather_ns')/1e6:.2f}|"
              f"{groups(off):g}→{groups(on):g}|")
        continue
    print(f"|{label}|{median(rate):.2f} ({min(rate):.2f}–{max(rate):.2f})|"
          f"{median(tail):.2f} ({min(tail):.2f}–{max(tail):.2f})|"
          f"{field(off,'retries'):g}→{field(on,'retries'):g}|{groups(off):g}→{groups(on):g}|"
          f"{field(on,'blocked'):g}|{field(on,'peak'):g}|{field(on,'probes'):g}|")
for i,row in enumerate(values):
    y = 74 + i*44
    svg.append(f'<text x="18" y="{y+16}">{row[0]}</text>')
for j,heading in enumerate(["Throughput ratio ↑","p99 latency ratio ↓"],1):
    x = 212 + (j-1)*355
    scale = 270/max(1,max(row[j] for row in values))
    svg.append(f'<text x="{x}" y="56">{heading}</text>')
    for i,row in enumerate(values):
        y = 74 + i*44
        color = "#087861" if (row[j]>1)==(j==1) else "#995321"
        width = scale*row[j]
        svg.append(f'<rect x="{x}" y="{y}" width="{width}" height="22" fill="{color}"/>'
                   f'<text x="{x+width+5}" y="{y+16}">{row[j]:.2f}</text>')
    svg.append(f'<path d="M{x+scale} 64v352" stroke="#143553" stroke-dasharray="4 3"/>')
svg.append('<text x="18" y="440">Dashed line = baseline (1.00). Green = favorable median.</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
