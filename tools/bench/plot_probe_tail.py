"""Plot pooled point-read p99 and classify probes from independent diagnostic runs."""
import csv
import sys

stem,detail=sys.argv[1:]
with open(stem+".csv") as f:
    rows=list(csv.DictReader(f))
series=[]
for plan in dict.fromkeys(r["plan"] for r in rows):
    trials=[]
    pooled=[]
    for seed in range(12):
        v=sorted(int(r[f"read{i}_ns"]) for r in rows if r["plan"]==plan and int(r["seed"])==seed for i in range(72))
        assert len(v)==2448
        trials.append(v[len(v)*99//100])
        pooled.extend(v)
    if not series:
        base=trials
    print(plan,min(trials),max(trials),sum(a<b for a,b in zip(trials,base)))
    series.append((plan,sorted(pooled)[len(pooled)*99//100]/1000))
with open(stem+"-tail.svg","w") as f:
    print('<svg xmlns="http://www.w3.org/2000/svg" width="620" height="310"><rect width="100%" height="100%" fill="white"/><text x="12" y="25">Point read p99 · µs · 29,376 reads per plan · lower is better</text>',file=f)
    for i,(plan,p99) in enumerate(series):
        y=45+40*i
        color="#137970" if plan in ("warm","fit") else "#4b5e7a"
        print(f'<text x="12" y="{y+17}">{plan}</text><rect x="100" y="{y}" width="{p99*420/max(x[1] for x in series)}" height="23" fill="{color}"/><text x="535" y="{y+17}">{p99:.2f}</text>',file=f)
    print('</svg>',file=f)
with open(detail) as f:
    data=list(csv.DictReader(f))
for plan in dict.fromkeys(r["plan"] for r in data):
    group=[r for r in data if r["plan"]==plan]
    assert len(group)==29376
    misses=[r for r in group if int(r["misses"])]
    print(plan,len(misses),sum(int(r["evictions"]) for r in group),max(int(r["bytes"]) for r in group))
