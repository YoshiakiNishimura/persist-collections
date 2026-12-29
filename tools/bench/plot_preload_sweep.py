"""Compare process-level read pressure after identical full-file preload attempts."""
import csv
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median

plans = ["pread", "mapped", "lmdb-random", "redb", "sqlite", "rocksdb"]
if sys.argv[3:] == ["--packing"]:
    plans = ["mapped", "dense"]
if sys.argv[3:] == ["--placement"]:
    plans = ["mapped", "dense", "auto-placement"]
crossed = sys.argv[3:] == ["--crossed"]
advice = crossed or sys.argv[3:] == ["--advice"]
if advice:
    plans = ["dense","normal","positioned","no-branch","lmdb-random","redb","sqlite","rocksdb"]
if crossed:
    plans = ["dense","file-normal","map-normal","normal"]
trials = defaultdict(dict)
traces = {}
caps = set()
with open(sys.argv[1]) as stream:
    for r in csv.DictReader(stream):
        assert r["resident_before"] == r["oom_kill"] == "0"
        assert r["db_bytes"] == r["preloaded_bytes"]
        cap = int(r["cap_bytes"]) >> 20
        caps.add(cap)
        key = (r["round"], r["layout"])
        assert traces.setdefault(key, r["trace_sha256"]) == r["trace_sha256"]
        pair = trials[r["plan"], cap, key]
        assert r["pass"] not in pair
        pair[r["pass"]] = r
pairs = 24 if crossed else 16 if advice else 12
assert len(traces) == pairs and len(trials) == len(plans)*len(caps)*pairs
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="850" height="430" font-family="sans-serif" fill="#17384c">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="18" y="30">Median lookups/s after preload · cgroup limit (MiB)</text>']
extra = "匿名MiB|" if advice else ""
print("|方式|DB MiB|上限 MiB|検索/s 中央 [最小–最大]|p99 µs|KiB/検索|上限到達試行|"+extra)
print("|---|---:|---:|---:|---:|---:|---:|" + ("---:|" if advice else ""))
for i, plan in enumerate(plans):
    y = 100+i*54
    svg.append(f'<text x="15" y="{y}">{plan}</text>')
    for j, cap in enumerate(sorted(caps)):
        rates, tails, io, pressure, sizes = [], [], [], [], []
        anon = []
        for trace in traces:
            a, b = (trials[plan, cap, trace][k] for k in ("1","2"))
            if advice: anon.append(int(a["anon_kib"])/1024)
            n = int(a["count"])+int(b["count"])
            rates.append(n*1e9/(int(a["read_ns"])+int(b["read_ns"])))
            io.append((int(a["io_bytes"])+int(b["io_bytes"]))/1024/n)
            pressure.append(int(a["max_events"])>0)
            sizes.append(int(a["db_bytes"])/2**20)
            tails.extend(int(r["p99_ns"])/1000 for r in (a,b))
        rate = median(rates)
        suffix = f"{median(anon):.2f}|" if advice else ""
        print(f'|{plan}|{median(sizes):.1f}|{cap}|{rate:,.0f} [{min(rates):,.0f}–{max(rates):,.0f}]|{median(tails):.1f}|{median(io):.3f}|{sum(pressure)}/{pairs}|{suffix}')
        x = 148+j*690/len(caps)
        if not i:
            svg.append(f'<text x="{x+12}" y="62">{cap} MiB</text>')
        color = "#c85626" if median(io)>0 else "#007467"
        svg.append(f'<rect x="{x}" y="{y-22}" width="{670/len(caps)}" height="34" fill="{color}"/><text x="{x+12}" y="{y}" fill="white">{rate:,.0f}</text>')
svg.append('<text x="15" y="407">Median guest read bytes per lookup: orange &gt; 0, green = 0</text></svg>')
if advice:
    svg[0] = svg[0].replace('height="430"', 'height="540"')
    svg[-1] = svg[-1].replace('y="407"', 'y="515"')
Path(sys.argv[2]).write_text("\n".join(svg)+"\n")
if advice and 256 in caps:
    print("\n|256 MiB / 方式|連続開始1周目|同2周目|分散開始1周目|同2周目|")
    print("|---|---:|---:|---:|---:|")
    for plan in plans:
        cells=[]
        for layout in ("clustered","scattered"):
            for phase in ("1","2"):
                subset = [trials[plan,256,key][phase] for key in traces if key[1]==layout]
                us = median(int(row["read_ns"])/int(row["count"])/1000 for row in subset)
                kib = median(int(row["io_bytes"])/int(row["count"])/1024 for row in subset)
                cells.append(f"{us:.1f} / {kib:.2f}")
        print("|"+plan+"|"+"|".join(cells)+"|")
