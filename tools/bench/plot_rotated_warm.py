"""One observation per process. Pair total times by trace and seed."""
import csv
import random
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median

rows=defaultdict(list)
with open(sys.argv[1]) as f:
    for r in csv.DictReader(f):
        rows[r["hot"],r["plan"],int(r["round"])].append(r)
assert len(rows)==48
rng=random.Random(399)
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="820" height="290" font-family="sans-serif" fill="#17344b">',
     '<rect width="100%" height="100%" fill="white"/>',
     '<text x="15" y="32">Median process time including warmup, residency probe and verification (ms)</text>']
scale=480/max(int(pair[0]["total_ns"])/1e6 for pair in rows.values())
y=83
notes=[]
print("|人気 / 順序|総時間 ms [最小–最大]|準備 ms|検索/s|p99 µs|検索KiB/件|不在ページ 全 / 先頭 / 末尾|")
print("|---|---:|---:|---:|---:|---:|---:|")
for side in ("low","high"):
    for plan,color in (("forward","#57789a"),("rotate","#007e70")):
        trials=[rows[side,plan,i] for i in range(12)]
        def mid(field):
            return median(int(a[field]) for a,b in trials)
        totals=[int(a["total_ns"])/1e6 for a,b in trials]
        rates=[2*int(a["count"])*1e9/(int(a["read_ns"])+int(b["read_ns"])) for a,b in trials]
        io=[(int(a["io_bytes"])+int(b["io_bytes"]))/2048/int(a["count"]) for a,b in trials]
        tail=median(int(r["p99_ns"]) for t in trials for r in t)/1000
        t=median(totals)
        print(f'|{side} / {plan}|{t:.1f} [{min(totals):.1f}–{max(totals):.1f}]|{mid("warm_ns")/1e6:.1f}|{median(rates):,.0f}|{tail:.1f}|{median(io):.3f}|{mid("missing"):g} / {mid("low_missing"):g} / {mid("high_missing"):g}|')
        svg.append(f'<text x="15" y="{y}">{side} / {plan}</text><rect x="175" y="{y-20}" width="{scale*t}" height="25" fill="{color}"/><text x="{185+scale*t}" y="{y}">{t:.1f}</text>')
        y+=54
        if plan=="forward":
            base=totals
        else:
            for i,(a,b) in enumerate(trials):
                assert a["sha256"]==rows[side,"forward",i][0]["sha256"]
            delta=[a-b for a,b in zip(base,totals)]
            boot=sorted(median(rng.choices(delta,k=12)) for _ in range(10000))
            notes.append(f'{side} は {sum(d>0 for d in delta)}/12 組で短縮。短縮時間の中央値 {median(delta):+.1f} ms（95%区間 {boot[249]:+.1f}〜{boot[9749]:+.1f}）。')
print("\n"+" ".join(notes))
Path(sys.argv[2]).write_text("\n".join(svg+["</svg>\n"]))
