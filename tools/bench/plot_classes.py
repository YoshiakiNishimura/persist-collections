import csv
from collections import defaultdict
from pathlib import Path

def key(r):
    return tuple(r[k] for k in ("plan","round","width","epoch","age"))

path=Path("measurements/classes385.csv")
with path.open() as f:
    labels={key(r):r["classes"] for r in csv.DictReader(f)}
groups=defaultdict(list)
with Path("measurements/cache384.csv").open() as f:
    for r in csv.DictReader(f):
        if r["plan"]=="inherit":
            continue
        tag=labels.pop(key(r))
        times=list(map(int,r["points_ns"].split()))
        assert len(tag)==len(times)==int(r["width"])-1
        groups[int(r["width"]),int(r["age"])<=4,r["plan"]].extend(zip(times,tag))
assert not labels and len(groups)==8
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="934" height="444">',
     '<rect width="100%" height="100%" fill="#f7fafc"/>',
     '<g font-family="sans-serif" font-size="14" fill="#16344c">',
     '<text x="18" y="28">Reads / age / policy</text><text x="225" y="28">Miss share · all points</text><text x="570" y="28">Miss share · slowest 1% (ties included)</text>']
for i,((w,early,p),items) in enumerate(sorted(groups.items(),key=lambda t:(t[0][0],not t[0][1],t[0][2]))):
    items.sort()
    cutoff=items[(99*len(items)-1)//100][0]
    slow=[r for r in items if r[0]>=cutoff]
    name=f"{w} / {'first4' if early else 'later'} / {p}"
    y=51+47*i
    svg.append(f'<text x="18" y="{y+16}">{name}</text>')
    for x,group in [(225,items),(570,slow)]:
        pct=100*sum(c=="M" for _,c in group)/len(group)
        svg.append(f'<rect x="{x}" y="{y}" width="{2.7*pct}" height="20" fill="#087768"/><text x="{x+2.7*pct+6}" y="{y+16}">{pct:.1f}%</text>')
    cells=[]
    for c in "OHM":
        ts=[t for t,k in items if k==c]
        cells.append(f"{len(ts):,} / {ts[(99*len(ts)-1)//100]/1000:.2f}" if ts else "0 / —")
    tails="/".join(str(sum(k==c for _,k in slow)) for c in "OHM")
    print(f"|{name}|{'|'.join(cells)}|{cutoff/1000:.2f}|{tails}|")
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
