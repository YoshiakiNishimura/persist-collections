"""Median costs and ratios for paired group preparation runs."""
import csv
from statistics import median

with open("measurements/encode418.csv") as f:
    rows = list(csv.DictReader(f))
with open("measurements/encode418.svg","w") as f:
    print('<svg xmlns="http://www.w3.org/2000/svg" width="740" height="340" font-family="sans-serif"><rect width="100%" height="100%" fill="white"/><text x="12" y="26">Redo group preparation · paired speedup over separate buffers</text>',file=f)
    for i,(size,count) in enumerate((s,n) for s in (16,4096) for n in (4,8,64)):
        values = []
        for ref in ("true","false"):
            run = [r for r in rows if int(r["size"])==size and int(r["count"])==count and r["reference"]==ref]
            assert [int(r["round"]) for r in run] == list(range(1,13))
            values.append([int(r["ns"])/int(r["reps"]) for r in run])
        ratios = [x/y for x,y in zip(*values)]
        ratio = median(ratios)
        print(size,count,*(round(median(v)) for v in values),round(ratio,3),sum(x>1 for x in ratios),
              round(min(values[1])),round(max(values[1])))
        y = 48+47*i
        print(f'<text x="12" y="{y+18}">{size} B × {count}</text><rect x="152" y="{y}" height="23" width="{ratio*220}" fill="#116857"/><text x="622" y="{y+18}">{ratio:.2f}×</text>',file=f)
    print('<path d="M372 42v272" stroke="#d89200" stroke-width="2"/></svg>',file=f)
