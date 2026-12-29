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
binary = any(r["engine"]=="binary" for r in rows)
if binary:
    del names["packed"], names["aligned"]
    names.update(vec="COW page Vec",binary="COW page binary")
mapped = any(r["engine"]=="normal-map" for r in rows)
if mapped:
    del names["pc"], names["vec"], names["both"]
    names.update({"binary":"COW pread owned","pread":"COW pread borrowed",
                  "normal-map":"COW mmap normal","random-map":"COW mmap random"})
ref = "random-map" if mapped else "binary"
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
    color = "#108272" if e in ("pc","packed","aligned","both","vec","binary","normal-map","random-map","pread") else "#6596cc"
    svg.append(f'<rect x="250" y="{y-12}" width="{scale*m}" height="24" rx="3" fill="{color}"/>')
    svg.append(f'<path d="M{250+lo*scale} {y}H{250+hi*scale}" stroke="#142d41" stroke-width="3"/>')
    text(640,y+5,f"{m:,.0f}")
    for x,v in zip([740,840,950,1040],values,strict=True):
        text(x,y+5,f"{v:.2f}")
    print(e, *[round(v,2) for v in (lo,m,hi,*values,median(sample(e,"open_bytes",2**20)),median(sample(e,"bytes",2**20)))])
text(30,615,"Open includes reader setup and is excluded from first pass. Read MiB is process I/O during first pass only.")
text(30,644,"COW pread uses random advice. Host caches are not controlled." if mapped else "COW count uses normal advice. Other COW variants use random advice. Host caches are not controlled.")
src.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")

if binary:
    from math import comb
    # Central order-statistic interval for a median, assuming independent
    # rounds with a common continuous distribution. No host drift correction.
    runs = 2*n
    def coverage(k):
        return 1 - 2 * sum(comb(runs,i) for i in range(k)) / 2**runs
    rank = max(k for k in range(1,n+1) if coverage(k) >= .95)
    print("median interval", rank, runs+1-rank, coverage(rank))
    with src.with_suffix(".ratios.csv").open("w") as f:
        w = csv.writer(f,lineterminator="\n")
        w.writerow(["pass","engine","median_ops_s","median_p99_us",ref+"_wins",ref+"_ratio","lo","hi"])
        for phase in ["cold","repeat"]:
            reference = sample(ref,"total_ns",phase=phase)
            for e in names:
                times = sample(e,"total_ns",phase=phase)
                ratios = sorted(t/b for t,b in zip(times,reference,strict=True))
                w.writerow([phase,e,round(median(2048e9/t for t in times)),
                            round(median(sample(e,"p99_ns",1e3,phase)),3),
                            sum(r>1 for r in ratios),round(median(ratios),3),
                            round(ratios[rank-1],3),round(ratios[-rank],3)])
    # Reuse the same axes and legend, replacing all first-pass observations.
    svg = svg[:3]
    text(30,41,"Repeat lookups · 262,144 keys × 1 KiB",26)
    text(30,72,"Same 2,048 keys, same process · 18 runs · bars show medians · lines show middle 50%")
    for x,s in [(30,"Configuration"),(250,"Repeat (lookups/s)"),(720,"p50 µs"),(820,"p99 µs"),(925,"Total ms"),(1030,"File MiB")]:
        text(x,115,s)
    warm = {e:[2048e9/t for t in sample(e,"total_ns",phase="repeat")] for e in names}
    scale = 335/max(quantiles(v,n=4,method="inclusive")[2] for v in warm.values())
    for i,e in enumerate(sorted(names,key=lambda k:median(warm[k]),reverse=True)):
        y=155+51*i
        lo,m,hi=quantiles(warm[e],n=4,method="inclusive")
        text(30,y+5,names[e])
        color = "#108272" if e in ("pc","both","vec","binary","normal-map","random-map","pread") else "#6596cc"
        svg.append(f'<rect x="250" y="{y-12}" width="{scale*m}" height="24" rx="3" fill="{color}"/>')
        svg.append(f'<path d="M{250+lo*scale} {y}H{250+hi*scale}" stroke="#142d41" stroke-width="3"/>')
        text(600,y+5,f"{m:,.0f}")
        for x,field,d in [(720,"p50_ns",1e3),(820,"p99_ns",1e3),(925,"total_ns",1e6),(1030,"bytes",2**20)]:
            value = median(sample(e,field,d,"repeat"))
            text(x,y+5,f"{value:.2f}")
    text(30,615,"COW variants share the aligned layout. Mapped reads use the same borrowed decoder as pread borrowed." if mapped else "COW page variants share the same aligned layout, page-limited reads and Linux random advice.")
    text(30,644,"File MiB measures logical file lengths. All lookups return owned values checked outside the timed region.")
    src.with_suffix(".repeat.svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
