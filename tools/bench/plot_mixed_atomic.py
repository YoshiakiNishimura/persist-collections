import csv
import sys
from statistics import median as med

stem=sys.argv[1]
with open(stem+".csv") as f:
    rows=list(csv.DictReader(f))
series=[]
for plan in dict.fromkeys(r["plan"] for r in rows):
    rates,rs,ws,rtime=[],[],[],[]
    for seed in range(12):
        sample=[r for r in rows if r["plan"]==plan and int(r["seed"])==seed]
        assert len(sample) in (34,136)
        reads=[int(r[f"read{i}_ns"]) for r in sample for i in range(72)]
        elapsed=sum(reads)+sum(int(r[k]) for r in sample for k in ("write_ns","prime_ns","close_ns"))
        rates.append(len(sample)*80e9/elapsed)
        rtime.append(sum(reads)/1e6)
        rs.extend(reads)
        ws.extend(int(r["write_ns"]) for r in sample)
    if not series:
        base=rates
    print(plan,*(round(fn(rates)) for fn in (min,med,max)),
          *(round(x/1000,3) for v in [rs,ws] for x in [med(v),sorted(v)[len(v)*99//100]]),
          round(med(rtime),3),sum(a>b for a,b in zip(rates,base)))
    series.append((plan,med(rates)))
with open(stem+".svg","w") as f:
    print(f'<svg xmlns="http://www.w3.org/2000/svg" width="620" height="{60+40*len(series)}"><rect width="100%" height="100%" fill="white"/><text x="12" y="25">Median values/s · 8 atomic writes then 72 independent reads</text>',file=f)
    for i,(plan,rate) in enumerate(series):
        y=45+40*i
        color="#137970" if plan in ("repeat","prepared","inherit","reuse","cached","warm","fit","cached_full","live") else "#4b5e7a"
        print(f'<text x="12" y="{y+17}">{plan}</text><rect x="100" y="{y}" width="{rate*420/max(x[1] for x in series)}" height="23" fill="{color}"/><text x="535" y="{y+17}">{rate:.0f}</text>',file=f)
    print('</svg>',file=f)
