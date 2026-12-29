"""Equal weight per run. Nearest-rank quantiles of write and point times."""
import csv
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median

reuse = sys.argv[1:]==["reuse"]
cache = sys.argv[1:]==["cache"]
path = Path("measurements/points361.csv" if cache else "measurements/points360.csv")
if reuse:
    path = Path("measurements/points362.csv")
mapping = sys.argv[1:]==["mapping"]
inherit = mapping or sys.argv[1:]==["inherit"]
prime = inherit or sys.argv[1:]==["prime"]
skew = prime or sys.argv[1:]==["skew"]
if skew:
    path = Path("measurements/points382.csv" if prime else "measurements/points378.csv")
if inherit:
    path = Path("measurements/points383.csv")
if mapping:
    path = Path("measurements/points387.csv")
groups = defaultdict(list)
for r in csv.DictReader(path.open()):
    groups[int(r["width"]),r["engine"],int(r["round"])].append(r)
assert len(groups)==(216 if skew else 144)

def q(xs, mil):
    return sorted(xs)[(len(xs)*mil-1)//1000]/1000

data = []
for width in ((1,19,99) if skew else (19,99)):
    plans = ("plain","branch","frozen","hot","lmdb","redb") if cache else ("plain","branch","sqlite","lmdb","redb","rocksdb")
    if reuse:
        plans=("frozen","reuse","carry","hot","keep","move")
    if skew:
        plans=("prime" if prime else "plain","inherit" if inherit else "move","sqlite","lmdb","redb","rocksdb")
    if mapping:
        plans=("mapping",*plans[1:])
    for engine in plans:
        stats = []
        phases = []
        for i in range(1,13):
            rows = groups[width,engine,i]
            assert [int(r["step"]) for r in rows]==list(range(1,129))
            w = [int(r["write_ns"]) for r in rows]
            b = [int(r["batch_ns"]) for r in rows]
            p = [int(t) for r in rows for t in r["points_ns"].split()]
            assert len(p)==width*128
            if reuse:
                phases.append((sum(b[:32])/32000,sum(b[32:64])/32000,sum(b[64:])/64000))
            if cache:
                post = [int(t) for r in rows[32:] for t in r["points_ns"].split()]
                last = rows[63::32]
                hits,misses = [sum(int(r[field] or 0) for r in last) for field in ("hits","misses")]
                phases.append((q(post,500),hits,misses,max(int(r["bytes"] or 0) for r in rows)))
            duration = sum(w)+sum(b)+int(rows[0]["setup_ns"])+int(rows[0]["drain_ns"])
            stats.append((128*(width+1)*1e9/duration,q(w,500),q(w,990),q(p,500),
                          q(p,990),q(p,999),sum(b)/128000,100*sum(b)/duration))
        rate,wm,wt,pm,pt,px,batch,share = map(median,zip(*stats))
        label = f"{width} / {engine}"
        data.append((label,rate,wm,batch))
        if reuse:
            first,second,later = map(median,zip(*phases))
            print(f"|{label}|{rate:,.0f} ({min(stats)[0]:,.0f}–{max(stats)[0]:,.0f})|"
                  f"{pm:.2f}/{pt:.2f}|{first:.1f}|{second:.1f}|{later:.1f}|{batch:.1f}|")
            continue
        if cache:
            after,hits,misses,used = map(median, zip(*phases))
            counters = f"{hits:.0f}/{misses:.0f}|{used:.0f}" if engine not in ("redb","lmdb") else "—|—"
            print(f"|{label}|{rate:,.0f} ({min(stats)[0]:,.0f}–{max(stats)[0]:,.0f})|"
                  f"{pm:.2f}/{pt:.2f}|{after:.2f}|{batch:.1f}|{counters}|")
            continue
        print(f"|{label}|{rate:,.0f} ({min(stats)[0]:,.0f}–{max(stats)[0]:,.0f})|"
              f"{wm:.1f}/{wt:.1f}|{pm:.2f}/{pt:.2f}/{px:.2f}|{batch:.1f}|{share:.1f}%|")
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="964" height="500">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<g font-family="sans-serif" font-size="14" fill="#16344c">',
       '<text x="16" y="25">Reads / engine</text><text x="160" y="25">Operations/s</text>',
       '<text x="425" y="25">Write median (µs)</text><text x="690" y="25">Read batch mean (µs)</text>']
if skew:
    svg[0]=svg[0].replace('height="500"', 'height="730"')
for i,row in enumerate(data):
    y=45+i*36+(i//6)*12
    svg.append(f'<text x="16" y="{y+15}">{row[0]}</text>')
    for j,x in enumerate((160,425,690),1):
        w=180*row[j]/max(r[j] for r in data)
        color=("#38759c","#ac5022","#13765b")[min(i%6,2)]
        svg.append(f'<rect x="{x}" y="{y}" width="{w:.1f}" height="20" fill="{color}"/>'
                   f'<text x="{x+w+5:.1f}" y="{y+15}">{row[j]:.0f}</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
