"""Plot median throughput and central half of each configuration's trials."""
import csv
import sys
from pathlib import Path
from statistics import median, quantiles

source = Path(sys.argv[1])
with source.open() as f:
    rows = list(csv.DictReader(f))
with source.with_suffix(".puts.csv").open() as f:
    puts = list(csv.DictReader(f))
labels = {"pc":"COW", "redo":"RedoTree", "redb":"redb", "lmdb":"LMDB",
          "rocksdb":"RocksDB", "sqlite":"SQLite"}
count = int(rows[0]["keys"])
n = len(rows)//len(labels)
assert len(puts) == len(rows)*count and n % len(labels) == 0
assert all(int(r["keys"]) == count for r in rows)
assert len({(r["engine"],r["run"],r["index"]) for r in puts}) == len(puts)
data = {}
for e in labels:
    group = [r for r in rows if r["engine"] == e]
    assert [int(r["run"]) for r in group] == list(range(1,n+1))
    assert all(sum(int(r["position"]) == i for r in group) == n//len(labels)
               for i in range(1,len(labels)+1))
    data[e] = [count*1e9/int(r["elapsed_ns"]) for r in group]
svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 940 496">',
       '<rect width="940" height="496" rx="12" fill="#f3f7fa"/>',
       '<g font-family="sans-serif" font-size="16" fill="#132e41">']
def label(x,y,value,size=16):
    svg.append(f'<text x="{x}" y="{y}" font-size="{size}">{value}</text>')

label(30,42,"Durable new keys per second",26)
label(30,73,f"{n} runs per configuration · {count} individual commits · bar = median · line = middle 50%")
label(730,108,"puts/s")
label(825,108,"p99 ms")
scale = 530/max(quantiles(v,n=4,method="inclusive")[2] for v in data.values())
for i,e in enumerate(sorted(labels,key=lambda k: median(data[k]),reverse=True)):
    y = 139+i*52
    m = median(data[e])
    lo,_,hi = quantiles(data[e],n=4,method="inclusive")
    times = sorted(int(r["ns"]) for r in puts if r["engine"] == e)
    assert len(times) == n*count
    tail = times[(99*len(times)-1)//100]/1e6
    ratios = [r/t for r,t in zip(data["redo"],data[e],strict=True)]
    print(e, *(round(x,3) for x in [min(data[e]),lo,m,hi,max(data[e]),tail,median(ratios)]),
          sum(x>1 for x in ratios))
    label(30,y+5,labels[e])
    color = "#108272" if e in ("pc","redo") else "#6596cc"
    svg.append(f'<rect x="150" y="{y-13}" width="{m*scale}" height="26" rx="4" fill="{color}"/>')
    svg.append(f'<path d="M{150+lo*scale} {y}H{150+hi*scale}" stroke="#142d41" stroke-width="3"/>')
    label(730,y+5,f"{m:.0f}")
    label(825,y+5,f"{tail:.2f}")
label(30,455,"RedoTree final checkpoint included in throughput. p99 pools individual responses only.",15)
label(30,478,"WSL2 · ext4 · one client · 100,000 existing keys · warm-up reads before writes",15)
source.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
