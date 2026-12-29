"""Summarize complete forward/reverse blocks produced by cold.py --compare-layouts."""
import csv
from collections import Counter
from pathlib import Path
from statistics import median, quantiles
import sys

src = Path(sys.argv[1])
names = {"pc":"COW count", "packed":"COW packed", "aligned":"COW aligned",
         "both":"COW predicted + aligned", "sqlite":"SQLite", "redb":"redb",
         "rocksdb":"RocksDB", "lmdb":"LMDB", "lmdb-random":"LMDB no readahead"}
with src.open() as f:
    rows = list(csv.DictReader(f))
n = len(names)
assert len(rows) == 2*n*n*2
for e in names:
    positions = Counter(i % n for i,r in enumerate(rows[::2]) if r["engine"] == e)
    assert positions == Counter({i:2 for i in range(n)})
for i,(a,b) in enumerate(zip(rows[::2],rows[1::2],strict=True)):
    assert a["pass"]=="cold" and b["pass"]=="repeat"
    for k in ("engine","run","open_ns","open_bytes","bytes","after"):
        assert a[k] == b[k]
    assert int(a["run"]) == i//n + 1 and int(a["after"]) == 0
for run in range(2*n):
    assert {r["engine"] for r in rows[2*n*run:2*n*(run+1)]} == set(names)

def sample(engine,field,scale=1,phase="cold"):
    return [int(r[field])/scale for r in rows if r["engine"]==engine and r["pass"]==phase]

svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1140 670">',
       '<rect width="1140" height="670" rx="14" fill="#f5f8fb"/>',
       '<g font-family="sans-serif" font-size="15" fill="#142d41">']
def text(x,y,s,size=15):
    svg.append(f'<text x="{x}" y="{y}" font-size="{size}">{s}</text>')

text(30,41,"Random lookups · 262,144 keys × 1 KiB",26)
text(30,72,"18 runs per configuration · 2,048 verified lookups per pass · median and middle 50% · Linux file cache evicted")
for x,s in [(30,"Configuration"),(250,"First pass (lookups/s)"),(740,"Open ms"),(840,"Read MiB"),(950,"p99 µs"),(1040,"Repeat ms")]:
    text(x,115,s)
speeds = {e:[2048e9/t for t in sample(e,"total_ns")] for e in names}
scale = 365/max(quantiles(v,n=4,method="inclusive")[2] for v in speeds.values())
for i,e in enumerate(sorted(names,key=lambda k:median(speeds[k]),reverse=True)):
    y=155+51*i
    lo,m,hi=quantiles(speeds[e],n=4,method="inclusive")
    values=[median(sample(e,"open_ns",1e6)),median(sample(e,"read_bytes",2**20)),
            median(sample(e,"p99_ns",1e3)),median(sample(e,"total_ns",1e6,"repeat"))]
    text(30,y+5,names[e])
    color = "#108272" if e in ("pc","packed","aligned","both") else "#6596cc"
    svg.append(f'<rect x="250" y="{y-12}" width="{scale*m}" height="24" rx="3" fill="{color}"/>')
    svg.append(f'<path d="M{250+lo*scale} {y}H{250+hi*scale}" stroke="#142d41" stroke-width="3"/>')
    text(640,y+5,f"{m:,.0f}")
    for x,v in zip([740,840,950,1040],values,strict=True):
        text(x,y+5,f"{v:.2f}")
    print(e, *[round(v,2) for v in (lo,m,hi,*values,median(sample(e,"open_bytes",2**20)),median(sample(e,"bytes",2**20)))])
text(30,615,"Open includes reader setup and is excluded from first pass. Read MiB is process I/O during first pass only.")
text(30,644,"COW count uses normal advice. Other COW variants use random advice. Host caches are not controlled.")
src.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
