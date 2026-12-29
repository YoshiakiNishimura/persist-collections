import csv
from pathlib import Path
from statistics import mean
path=Path("measurements/misses386.csv")
with path.open() as f:
    rows=list(csv.DictReader(f))
with Path("measurements/classes385.csv").open() as f:
    expected={(r["round"],r["width"],r["plan"],r["epoch"],r["age"],str(i))
              for r in csv.DictReader(f) for i,c in enumerate(r["classes"],1) if c=="M"}
assert len(expected)==len(rows)
for r in rows:
    expected.remove(tuple(r[k] for k in ("round","width","plan","epoch","age","point")))
assert not expected
data=[]
for w in ("19","99"):
    for early in (True,False):
        for plan in ("fresh","retag"):
            group=sorted([r for r in rows if r["plan"]==plan and r["width"]==w
                          and (int(r["age"])<=4)==early],key=lambda r:int(r["total_ns"]))
            tail=group[len(group)*9//10:]
            load,route,admit,total=[mean(int(r[k+"_ns"]) for r in tail)/1000
                                    for k in ("load","route","admit","total")]
            name=f"{w} / {'first4' if early else 'later'} / {plan}"
            data.append((name,load,route,admit,total-load-route-admit))
            print(f"|{name}|{len(tail)}/{len(group)}|{load:.2f}|{route:.2f}|{admit:.2f}|{total:.2f}|")
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="910" height="450">',
     '<rect width="100%" height="100%" fill="#f7fafc"/>',
     '<g font-family="sans-serif" font-size="14" fill="#16344c">',
     '<text x="16" y="26">Slowest decile of misses · mean time per lookup (µs)</text>']
colors=["#27628a","#b95724","#077768","#99a1ac"]
for j,label in enumerate(("Read","Decode + route","Admission","Other")):
    svg.append(f'<text x="{210+j*155}" y="54" fill="{colors[j]}">{label}</text>')
scale=580/max(sum(r[1:]) for r in data)
for i,row in enumerate(data):
    y=72+i*46
    svg.append(f'<text x="16" y="{y+17}">{row[0]}</text>')
    x=210
    for v,c in zip(row[1:],colors):
        svg.append(f'<rect x="{x}" y="{y}" width="{v*scale}" height="23" fill="{c}"/>')
        x+=v*scale
    svg.append(f'<text x="{x+7}" y="{y+17}">{sum(row[1:]):.2f}</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
