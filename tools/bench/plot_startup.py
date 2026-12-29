"""Paired launch-to-exit time, including optional preload and verification."""
import csv
from itertools import product
from pathlib import Path
from statistics import median
import sys

path = Path(sys.argv[1])
with path.open() as f:
    rows = list(csv.DictReader(f))
plans = ["pread", "mapped", "lmdb-random", "redb", "sqlite", "rocksdb"]
prefix = "prefix_ns" in rows[0]
if prefix:
    plans = ["pread", "mapped"]
    sizes = {int(r["prefix_bytes"]) for r in rows if r["warmed"]=="1"}
    if "calibration" in rows[0]:
        for r in rows:
            budget, touches, cold, hot, setup = map(int,r["calibration"].split(","))
            assert budget >= int(r["db_bytes"])
            assert bool(int(r["prefix_bytes"])) == (r["warmed"]=="1" and touches*(cold-hot)>setup)
    else:
        assert len(sizes)==1 and min(sizes)>0
    assert all(int(r["prefix_ns"]) <= int(r["open_ns"]) and
               ("calibration" in r or (int(r["prefix_bytes"])>0)==bool(int(r["warmed"]))) for r in rows)
layouts = ["clustered", "scattered"]
cases = list(product(plans, range(1, 7), layouts, range(2)))
runs = {(r["plan"], int(r["round"]), r["layout"], int(r["warmed"]), int(r["pass"])): r
        for r in rows}
assert len(runs) == len(rows) == 2*len(cases)
assert len({(r["count"],r["cap_bytes"]) for r in rows}) == 1
assert len({r["trace_sha256"] for r in rows}) == 12
for k in cases:
    a,b = [runs[*k,i] for i in (1,2)]
    assert all(a[t] == b[t] for t in ("trace_sha256","total_ns","warmup_ns","process_ns"))
    assert a["trace_sha256"] == runs["pread",k[1],k[2],0,1]["trace_sha256"]
    assert int(a["total_ns"]) == int(a["warmup_ns"])+int(a["process_ns"])
    assert int(a["process_ns"]) >= int(a["open_ns"])+int(a["read_ns"])+int(b["read_ns"])
    assert all(r[t]=="0" for r in (a,b) for t in ("max_events","oom_kill","resident_before"))

count = 2*int(rows[0]["count"])
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="960" height="492">',
       '<rect width="100%" height="100%" fill="#f7fafc"/>',
       '<g font-family="sans-serif" fill="#183348" font-size="14">',
       f'<text x="24" y="32" font-size="20">Total time · {count:,} verified point reads · median of 12 runs</text>',
       '<text x="24" y="60" fill="#aa481e">On demand</text>',
       '<text x="164" y="60" fill="#007462">Preload + process</text>']
scale = 620/max(int(r["total_ns"]) for r in rows)
for i,plan in enumerate(plans):
    y = 83+60*i
    svg.append(f'<text x="24" y="{y+25}">{plan}</text>')
    totals = []
    cells = []
    for w,color in enumerate(("#aa481e","#007462")):
        group = [runs[plan,j,l,w,1] for j,l in product(range(1,7),layouts)]
        times = [int(r["total_ns"]) for r in group]
        totals.append(times)
        t = median(times)
        duration = f"{t/1e6:,.0f} ({min(times)/1e6:,.0f}–{max(times)/1e6:,.0f})"
        cells.append(f"{duration}|{median(count*1e9/x for x in times):,.0f}")
        if w:
            cells.append(f'{median(int(r["prefix_ns" if prefix else "warmup_ns"]) for r in group)/1e6:.0f}')
        width = t*scale
        top = y+22*w
        svg.extend([f'<rect x="160" y="{top}" width="{width:.2f}" height="18" fill="{color}"/>',
                    f'<text x="{170+width:.1f}" y="{top+14}">{t/1e6:,.0f} ms</text>'])
    ratios = [a/b for a,b in zip(*totals)]
    print(f"|{plan}|{'|'.join(cells)}|{median(ratios):.2f}×|{sum(x>1 for x in ratios)}/12|")
svg.append('<text x="24" y="467">Both phase directions pooled. Includes launch, open, trace parsing, verification and exit. Excludes cgroup setup.</text></g></svg>')
if prefix:
    svg = [line.replace('height="492"', 'height="252"').replace('y="467"', 'y="227"').replace('Preload + process', 'Process including prefix read') for line in svg]
if "calibration" in rows[0]:
    svg = [line.replace("Process including prefix read","Calibrated policy") for line in svg]
path.with_suffix(".svg").write_text("\n".join(svg)+"\n")
