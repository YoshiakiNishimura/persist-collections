from collections import defaultdict
import csv
from pathlib import Path
from statistics import median

path=Path("measurements/prime381.csv")
runs=defaultdict(list)
with path.open() as stream:
    for row in csv.DictReader(stream):
        r={k:int(v) for k,v in row.items()}
        runs[r["width"],r["prime"],r["round"]].append(r)
assert len(runs)==72
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="930" height="360">',
     '<rect width="100%" height="100%" fill="#f7fafc"/>',
     '<g font-family="sans-serif" font-size="14" fill="#16344c">',
     '<text x="20" y="32">Reads / policy</text><text x="185" y="32">Rotating write µs</text><text x="435" y="32">Write p99 µs</text><text x="690" y="32">Operations/s</text>']
data=[]
for w in (1,19,99):
    for prime in (0,1):
        results=[]
        for i in range(1,13):
            group=runs[w,prime,i]
            assert [r["step"] for r in group]==list(range(1,129))
            rotating=[r["write_ns"] for r in group if r["rotation"]]
            assert len(rotating)==3
            total=group[0]["setup_ns"]+group[0]["drain_ns"]+sum(r["batch_ns"]+r["write_ns"] for r in group)
            results.append((128*(1+w)*1e9/total,median(rotating)/1000,
                sorted(r["write_ns"] for r in group)[126]/1000,group[0]["setup_ns"]/1000,group[0]["drain_ns"]/1000))
        name=f"{w} / "+("prime" if prime else "sparse")
        rate,rot,p99,setup,drain=map(median,zip(*results))
        data.append((name,rot,p99,rate))
        print(f"|{name}|{rate:,.0f} ({min(results)[0]:,.0f}–{max(results)[0]:,.0f})|{rot:.1f}|{p99:.1f}|{setup:.1f}|{drain:.1f}|")
for i,row in enumerate(data):
    y=52+i*49
    svg.append(f'<text x="20" y="{y+19}">{row[0]}</text>')
    color="#087768" if i%2 else "#ac5022"
    for j,x in enumerate((185,435,690),1):
        width=160*row[j]/max(r[j] for r in data)
        svg.append(f'<rect x="{x}" y="{y}" width="{width}" height="24" fill="{color}"/><text x="{x+width+6}" y="{y+18}">{row[j]:,.0f}</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
