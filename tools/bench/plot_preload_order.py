"""Matched cold-start costs, grouped by engine and physical warming order."""
import csv
from collections import defaultdict
from pathlib import Path
from statistics import median
import sys
import random

trials = defaultdict(dict)
traces = {}
plans = ("dense","lmdb-random","redb","sqlite","rocksdb")
with open(sys.argv[1]) as stream:
    for r in csv.DictReader(stream):
        trace = (int(r["round"]), r["layout"])
        assert traces.setdefault(trace,r["trace_sha256"]) == r["trace_sha256"]
        assert r["resident_before"] == r["oom_kill"] == "0"
        assert r["db_bytes"] == r["preloaded_bytes"]
        assert (int(r["pivot"])>0) == (r["order"]=="rotate")
        pair = trials[r["plan"],r["order"],trace]
        assert r["pass"] not in pair
        pair[r["pass"]] = r
assert len(traces)==12 and len(trials)==120
rng=random.Random(400)
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="880" height="590" font-family="sans-serif" fill="#193449">',
     '<rect width="100%" height="100%" fill="white"/>',
     '<text x="18" y="35">Preload + residency check + process through verification and exit · median ms</text>']
y=83
scale=515/max(int(pair["1"]["wall_ns"])/1e6 for pair in trials.values())
print("|方式 / 順序|DB MiB|総時間 ms [最小–最大]|準備 ms|検索/s|p99 µs|検索KiB/件|不在ページ 全 / 先頭|")
print("|---|---:|---:|---:|---:|---:|---:|---:|")
phases=[]
deltas=[]
for engine in plans:
    for order,color in (("forward","#617692"),("rotate","#00796d")):
        subset=[trials[engine,order,t] for t in traces]
        def mid(field):
            return median(int(p["1"][field]) for p in subset)
        times=[int(p["1"]["wall_ns"])/1e6 for p in subset]
        rates=[]
        io=[]
        tails=[]
        for pair in subset:
            n=sum(int(r["count"]) for r in pair.values())
            rates.append(n*1e9/sum(int(r["read_ns"]) for r in pair.values()))
            io.append(sum(int(r["io_bytes"]) for r in pair.values())/1024/n)
            tails.extend(int(r["p99_ns"])/1000 for r in pair.values())
        label=f"{engine} / {order}"
        ms=median(times)
        print(f'|{label}|{mid("db_bytes")/2**20:.1f}|{ms:.1f} [{min(times):.1f}–{max(times):.1f}]|{mid("prepare_ns")/1e6:.1f}|{median(rates):,.0f}|{median(tails):.1f}|{median(io):.3f}|{mid("missing"):g} / {mid("low_missing"):g}|')
        svg.append(f'<text x="15" y="{y}">{label}</text><rect x="227" y="{y-20}" width="{scale*ms}" height="25" fill="{color}"/><text x="{239+scale*ms}" y="{y}">{ms:.1f}</text>')
        y+=46
        if order=="forward":
            base=times
        else:
            diff=[a-b for a,b in zip(base,times)]
            boot=sorted(median(rng.choices(diff,k=12)) for _ in range(10000))
            deltas.append(f'|{engine}|{sum(d>0 for d in diff)}/12|{median(diff):+.1f} [{boot[249]:+.1f}, {boot[9749]:+.1f}]|')
        cells=[]
        for side in ("clustered","scattered"):
            for phase in ("1","2"):
                rs=[p[phase] for p in subset if p[phase]["layout"]==side]
                cells.append(f'{median(int(r["read_ns"])/int(r["count"])/1000 for r in rs):.1f}')
        phases.append("|"+label+"|"+"|".join(cells)+"|")
    y+=10
print("\n|方式|回転で短縮|短縮 ms 中央 [95%区間]|\n|---|---:|---:|")
print("\n".join(deltas))
print("\n|平均 µs/件|連続開始1周目|同2周目|分散開始1周目|同2周目|\n|---|---:|---:|---:|---:|")
print("\n".join(phases))
Path(sys.argv[2]).write_text("\n".join(svg+["</svg>\n"]))
