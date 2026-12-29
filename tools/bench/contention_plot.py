"""Plot median transaction rate and print the matching table in CSV order."""
import csv
from pathlib import Path
from statistics import median
import sys

path = Path(sys.argv[1])
with path.open() as f:
    rows = list(csv.DictReader(f))
labels = {"pc": "COW KeyRange", "history": "COW VersionHistory", "redb": "redb",
          "sqlite": "SQLite", "lmdb": "LMDB", "rocksdb": "RocksDB optimistic",
          "mutex": "RocksDB + mutex"}
if "cow_commits" in rows[0]:
    labels = {"pc": "COW latest", "group": "COW grouped", "rocksdb": "RocksDB optimistic"}
data = {}
for mode in ["split", "hot"]:
    for engine in labels:
        samples = [r for r in rows if r["engine"] == engine and r["keys"] == mode]
        assert sorted(int(r["run"]) for r in samples) == list(range(1, 8))
        rates = [256e9 / int(r["wall_ns"]) for r in samples]
        data[engine, mode] = min(rates), median(rates), max(rates)
        print(engine, mode, *[round(x) for x in data[engine, mode]],
              median(int(r["retries"]) for r in samples),
              *[round(median(int(r[k]) for r in samples)/1e6, 2) for k in ["p50_ns","p99_ns"]])

svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1040" height="HEIGHT">',
       '<rect width="100%" height="100%" fill="#f5f8fc"/>',
       '<g font-family="sans-serif" fill="#16314b">']
def label(x,y,value,size=15):
    svg.append(f'<text x="{x}" y="{y}" font-size="{size}">{value}</text>')
label(24,40,"Durable counter increments   /   4 clients × 64 commits",24)
label(24,70,"Committed transactions per second   •   median of 7 runs   •   line = min to max   •   higher is better")
scale = 320/max(v[2] for v in data.values())
for j, mode in enumerate(["split","hot"]):
    x = 200 + j*420
    label(x,115,["One key per client","One shared key"][j],18)
    for i,k in enumerate(sorted(labels,key=lambda e:-data[e,"split"][1])):
        y = 158+i*64
        if j==0:
            label(24,y+5,labels[k])
        lo,m,hi=data[k,mode]
        color="#008b78" if k in ("pc","history") else "#79a6d2"
        svg.append(f'<rect x="{x}" y="{y-13}" width="{scale*m}" height="26" fill="{color}"/>')
        svg.append(f'<path d="M{x+lo*scale} {y} H{x+hi*scale}" stroke="#14304d" stroke-width="2"/>')
        label(x+336,y+5,f"{m:,.0f}")
svg[0] = svg[0].replace("HEIGHT", str(140 + 64*len(labels)))
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
