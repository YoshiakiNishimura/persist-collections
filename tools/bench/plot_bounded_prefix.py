"""Paired total time including launch, prefix warming and verification."""
from collections import defaultdict
import csv
from pathlib import Path
from statistics import median
import sys

reverse = sys.argv[3:] == ["--reverse-range"]
rows = defaultdict(dict)
traces = {}
with open(sys.argv[1]) as stream:
    for r in csv.DictReader(stream):
        key = r["layout"], r["round"]
        assert traces.setdefault(key, r["trace_sha256"]) == r["trace_sha256"]
        mode = int(r["warmed"])
        size = int(r["prefix_bytes"])
        if reverse:
            assert size == (int(r["cap_bytes"])//4 if mode else 0)
        else:
            assert [size == 0, size > int(r["cap_bytes"]), size == int(r["cap_bytes"])//4][mode]
        assert r["oom_kill"] == r["resident_before"] == "0"
        pair = rows[r["plan"], key, mode]
        assert r["pass"] not in pair
        pair[r["pass"]] = r
assert len(rows) == 72 and len(traces) == 12
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="800" height="550" font-family="sans-serif" fill="#12364b">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="16" y="28">Launch through verification and exit (ms) · median of six · lower is better</text>']
scale = 430/max(int(pair["1"]["total_ns"])/1e6 for pair in rows.values())
y = 66
print('|方式 / 最初の配置 / 準備|総時間 ms [最小–最大]|件/s|準備 ms|検索p99 µs|検索KiB/件|需要時より短縮|')
print('|---|---:|---:|---:|---:|---:|---:|')
for plan in ("pread","mapped"):
    for layout in ("clustered","scattered"):
        for mode, name, color in [(0,"lazy","#647585"),(1,"full","#b44f20"),(2,"bounded","#00746c")]:
            if reverse:
                name = ("lazy", "tail", "prefix")[mode]
            elapsed, prep, tails, io, rates = [], [], [], [], []
            for i in range(1,7):
                pair = rows[plan,(layout,str(i)),mode]
                a,b = pair["1"],pair["2"]
                assert a["total_ns"] == b["total_ns"]
                n = int(a["count"])+int(b["count"])
                elapsed.append(int(a["total_ns"])/1e6)
                rates.append(n*1000/elapsed[-1])
                prep.append(int(a["prefix_ns"])/1e6)
                tails.extend(int(r["p99_ns"])/1000 for r in (a,b))
                io.append((int(a["io_bytes"])+int(b["io_bytes"]))/1024/n)
            if not mode:
                base = elapsed
            wins = sum(t<u for t,u in zip(elapsed,base)) if mode else "—"
            label = f"{plan} / {layout} / {name}"
            t = median(elapsed)
            print(f'|{label}|{t:.1f} [{min(elapsed):.1f}–{max(elapsed):.1f}]|{median(rates):,.0f}|{median(prep):.1f}|{median(tails):.1f}|{median(io):.2f}|{wins}|')
            svg.append(f'<text x="15" y="{y}">{label}</text><rect x="265" y="{y-16}" width="{scale*t}" height="20" fill="{color}"/><text x="{275+scale*t}" y="{y}">{t:.1f}</text>')
            y+=38
        y+=10
Path(sys.argv[2]).write_text("\n".join(svg+["</svg>\n"]))
