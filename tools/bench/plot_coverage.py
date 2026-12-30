"""Summarize matched cold, prefix and full preparation traces."""
import csv
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median

source = Path(sys.argv[1])
pairs = defaultdict(list)
inputs = defaultdict(set)
with source.open() as f:
    for r in csv.DictReader(f):
        key = r["round"], r["layout"]
        inputs[key].add(r["trace_sha256"])
        pairs[r["plan"], r["order"], key].append(r)
assert len(inputs) == 12 and all(len(v) == 1 for v in inputs.values())
assert len(pairs) == 180
summary = {}
for (plan, mode, key), rows in pairs.items():
    assert [r["pass"] for r in rows] == ["1","2"]
    a, b = rows
    assert all(int(r["resident_before"]) == int(r["oom_kill"]) == 0 for r in rows)
    assert a["wall_ns"] == b["wall_ns"]
    size = int(a["db_bytes"])
    expected = {"cold":0, "prefix":int(a["pivot"]), "forward":size}[mode]
    assert int(a["preloaded_bytes"]) == expected
    count = sum(int(r["count"]) for r in rows)
    assert count == 8192
    summary[plan,mode,key] = (
        int(a["wall_ns"])/1e6, int(a["prepare_ns"])/1e6,
        count*1e9/sum(int(r["read_ns"]) for r in rows),
        int(a["p99_ns"])/1e3, int(b["p99_ns"])/1e3,
        sum(int(r["io_bytes"]) for r in rows)/count/1024,
        expected/2**20)
plans = ["dense","lmdb-random","redb","sqlite","rocksdb"]
modes = ["cold","prefix","forward"]
stats = {}
for plan in plans:
    for mode in modes:
        values = [summary[plan,mode,k] for k in inputs]
        mid = [median(col) for col in zip(*values)]
        times = [v[0] for v in values]
        stats[plan,mode] = min(times),mid[0],max(times)
        wins = sum(summary[plan,mode,k][0] < summary[plan,"cold",k][0] for k in inputs)
        print(plan,mode,*(round(v,2) for v in (*stats[plan,mode],*mid[1:])),wins)
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="850" height="555">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="14" y="24">Preparation + reopen + 8,192 verified point reads + exit (median ms, 12 trials)</text>']
scale = 575/max(t[1] for t in stats.values())
for j,mode in enumerate(modes):
    color = ["#53657e","#ae5814","#027467"][j]
    x = 160+200*j
    svg.append(f'<rect x="{x}" y="40" width="14" height="14" fill="{color}"/>'
               f'<text x="{x+20}" y="53">{mode}</text>')
    for i,plan in enumerate(plans):
        y = 85+i*96+j*26
        mid = stats[plan,mode][1]
        if not j:
            svg.append(f'<text x="12" y="{y+29}">{plan}</text>')
        w = mid*scale
        svg.append(f'<rect x="150" y="{y-13}" width="{w}" height="17" fill="{color}"/>'
                   f'<text x="{158+w}" y="{y}">{mid:.1f}</text>')
source.with_suffix(".svg").write_text("\n".join(svg+["</svg>"])+"\n")
