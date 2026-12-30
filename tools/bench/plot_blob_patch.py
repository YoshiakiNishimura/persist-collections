import csv
from collections import defaultdict
from statistics import median
from pathlib import Path
import sys

runs=defaultdict(list)
traces={}
with open(sys.argv[1]) as f:
    for r in csv.DictReader(f):
        seed=int(r["round"])
        assert traces.setdefault(seed,r["sha256"])==r["sha256"]
        runs[r["engine"],int(r["chunk"]),seed].append(r)
assert len(runs)==100 and all(len(t)==24 for t in runs.values())
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="850" height="535" font-family="sans-serif" fill="#18344a">',
     '<rect width="100%" height="100%" fill="white"/>',
     '<text x="16" y="32">Synchronous aligned patches/s · 1 MiB object · median of ten trials</text>']
scale=500/max(24e9/sum(int(r["ns"]) for r in t) for t in runs.values())
print("|方式 / 単位|更新/s 中央 [最小–最大]|p50 / 最大 µs|終了後 MiB|出力ブロック数|対全体 倍率 / 勝数|")
print("|---|---:|---:|---:|---:|---:|")
y=77
for engine in ("pc","sqlite","redb","rocksdb","lmdb"):
    for size,name,color in ((1<<20,"1 MiB","#64788b"),(4096,"4 KiB","#007769")):
        trials=[runs[engine,size,i] for i in range(10)]
        lat=[[int(r["ns"])/1000 for r in t] for t in trials]
        rates=[len(t)*1e6/sum(t) for t in lat]
        p50=median(map(median,lat))
        worst=median(map(max,lat))
        length=median(int(t[0]["final_bytes"]) for t in trials)/2**20
        blocks=median(int(t[0]["output_blocks"]) for t in trials)
        ratio="—"
        if size>4096:
            base=rates
        else:
            factors=[a/b for a,b in zip(rates,base)]
            ratio=f"{median(factors):.2f} / {sum(x>1 for x in factors)}/10"
        rate=median(rates)
        label=f"{engine} / {name}"
        print(f"|{label}|{rate:,.0f} [{min(rates):,.0f}–{max(rates):,.0f}]|{p50:,.0f} / {worst:,.0f}|{length:.2f}|{blocks:g}|{ratio}|")
        svg.append(f'<text x="16" y="{y}">{label}</text><rect x="192" y="{y-18}" width="{rate*scale}" height="22" fill="{color}"/><text x="{201+rate*scale}" y="{y}">{rate:,.0f}</text>')
        y+=40
    y+=12
Path(sys.argv[2]).write_text("\n".join(svg+["</svg>\n"]))
