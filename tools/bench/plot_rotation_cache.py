import csv
from pathlib import Path
from statistics import median

path=Path("measurements/cache384.csv")
with path.open() as f:
    rows=list(csv.DictReader(f))
def stats(run):
    ts=sorted(int(t) for r in run for t in r["points_ns"].split())
    def avg(k):
        return sum(int(r[k]) for r in run)/len(run)
    return (avg("misses"),avg("pages"),avg("evictions"),avg("batch_ns")/1000,
            ts[(99*len(ts)-1)//100]/1000,ts[(999*len(ts)-1)//1000]/1000)
data=[]
for width in ("19","99"):
    for early in (True,False):
        for name in ("fresh","inherit","retag"):
            group=[r for r in rows if r["plan"]==name and r["width"]==width and (int(r["age"])<=4)==early]
            runs=[[r for r in group if int(r["round"])==i] for i in range(1,13)]
            assert all(len(run)==8 if early else len(run)>0 for run in runs)
            values=list(map(median,zip(*(stats(run) for run in runs))))
            label=f"{width} / {'first4' if early else 'later'} / {name}"
            data.append((label,*values))
            print(f"|{label}|"+'|'.join(f"{v:.2f}" for v in values)+"|")
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="982" height="534">',
     '<rect width="100%" height="100%" fill="#f7fafc"/>',
     '<g font-family="sans-serif" font-size="14" fill="#16344c">',
     '<text x="20" y="32">Reads / age / policy</text><text x="210" y="32">Misses / batch</text><text x="465" y="32">Batch µs</text><text x="720" y="32">Point p99 µs</text>']
for i,row in enumerate(data):
    y=48+i*38+(i//3)*8
    svg.append(f'<text x="20" y="{y+17}">{row[0]}</text>')
    color=["#a54521","#3c6891","#087768"][i%3]
    for j,x in [(1,210),(4,465),(5,720)]:
        width=177*row[j]/max(r[j] for r in data)
        svg.append(f'<rect x="{x}" y="{y}" width="{width}" height="21" fill="{color}"/><text x="{x+width+6}" y="{y+17}">{row[j]:.2f}</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
