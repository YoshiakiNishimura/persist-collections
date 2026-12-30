"""Aggregate complete matched processes. Training always precedes the test trace."""
import csv
from collections import defaultdict
from pathlib import Path
from statistics import median
import sys

runs=defaultdict(list)
inputs={}
with open(sys.argv[1]) as f:
    for r in csv.DictReader(f):
        case=r["hot"],int(r["round"])
        pair=r["prior_hash"],r["sha256"]
        assert inputs.setdefault(case,pair)==pair and int(r["training"])==128
        runs[*case,r["plan"]].append(r)
assert len(runs)==144
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="830" height="570" font-family="sans-serif" fill="#18344a">',
     '<rect width="100%" height="100%" fill="white"/>',
     '<text x="15" y="30">Median end-to-end ms · prior to current hot region · lower is better</text>']
scale=465/max(int(a["total_ns"])/1e6 for a,b in runs.values())
online = sys.argv[3:]==["--online"]
baseline,variant = ("auto","online") if online else ("forward","auto")
if online:
    print("|履歴→本番 / 方式|補正回数|補正 ms|総時間 ms [最小–最大]|検索/s|p99 µs|検索KiB/件|履歴のみより短縮|最大遅延 ms|")
    print("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
else:
    print("|履歴→本番 / 方式|回転数|観測 ms|総時間 ms [最小–最大]|検索/s|p99 µs|検索KiB/件|通常順より短縮|")
    print("|---|---:|---:|---:|---:|---:|---:|---:|")
y=69
for case in ("low","high","low-high","high-low"):
    for plan,color in ((baseline,"#65788a"),("rotate","#3465b3"),(variant,"#007660")):
        pairs=[runs[case,i,plan] for i in range(12)]
        elapsed=[int(a["total_ns"])/1e6 for a,b in pairs]
        prior=median(int(a["sample_ns"]) for a,b in pairs)/1e6
        rates=[2*int(a["count"])*1e9/(int(a["read_ns"])+int(b["read_ns"])) for a,b in pairs]
        p99=median(int(r["p99_ns"]) for pair in pairs for r in pair)/1000
        io=median((int(a["io_bytes"])+int(b["io_bytes"]))/2048/int(a["count"]) for a,b in pairs)
        if plan==baseline:
            base=elapsed
        wins=sum(t<u for t,u in zip(elapsed,base)) if plan!=baseline else "—"
        turns=sum(int(a["predicted"])!=0 for a,b in pairs) if plan=="auto" else 12*int(plan=="rotate")
        suffix=""
        if online:
            turns=sum(int(a["extra_bytes"])>0 for a,b in pairs)
            prior=median(int(a["extra_ns"]) for a,b in pairs)/1e6
            worst=median(int(a["max_ns"]) for a,b in pairs)/1e6
            suffix=f"{worst:.2f}|"
        ms=median(elapsed)
        label=case.replace("-"," → ")+" / "+plan
        cost=f"{prior:.2f}" if online else f"{prior:.1f}"
        print(f"|{label}|{turns}|{cost}|{ms:.1f} [{min(elapsed):.1f}–{max(elapsed):.1f}]|{median(rates):,.0f}|{p99:.1f}|{io:.3f}|{wins}|{suffix}")
        svg.append(f'<text x="15" y="{y}">{label}</text><rect x="245" y="{y-17}" width="{scale*ms}" height="21" fill="{color}"/><text x="{255+scale*ms}" y="{y}">{ms:.1f}</text>')
        y+=38
    y+=11
Path(sys.argv[2]).write_text("\n".join(svg+["</svg>\n"]))
