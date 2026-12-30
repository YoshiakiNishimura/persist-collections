"""Paired cold point comparisons after selective eviction."""
from collections import defaultdict
import csv
from pathlib import Path
from statistics import median

base=Path('measurements/register527')
runs=defaultdict(dict)
calls=defaultdict(list)
with base.with_suffix('.csv').open() as f:
    for row in csv.DictReader(f):
        key=int(row['drop']),row['plan']
        if int(row['audit']):
            calls[key].append(int(row['calls']))
            continue
        ns=list(map(int,row['ns'].split()))
        assert len(ns)==301
        seed=int(row['seed'])
        assert seed not in runs[key]
        runs[key][seed]=(300e9/sum(ns[1:]),sorted(ns[1:])[296]/1e3,
                         (int(row['setup_ns'])+sum(ns))/1e6,int(row['blocks'])/2048,
                         int(row['before_pages']),int(row['ready_pages']))
assert len(runs)==6 and all(len(v)==24 for v in runs.values())
assert len(calls)==6 and all(len(v)==6 for v in calls.values())
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="860" height="400" font-family="sans-serif" fill="#173753"><rect width="100%" height="100%" fill="white"/>',
     '<text x="24" y="34" font-size="20">Cold point p99 (µs) · lower is better · median of 24 runs</text>']
scale=462/max(median(x[1] for x in r.values()) for r in runs.values())
for drop in [0,1]:
    for j,plan in enumerate(['plain','warm','retain']):
        r=runs[drop,plan]
        rate,p99,total,mb,before,ready=map(median,zip(*r.values()))
        rates=[x[0] for x in r.values()]
        print(f'|{drop}|{plan}|{before:g} → {ready:g}|{rate:,.0f} ({min(rates):,.0f}–{max(rates):,.0f})|{p99:.0f}|{total:.2f}|{mb:.2f}|{median(calls[drop,plan]):g}|')
        y=85+drop*162+j*45
        w=scale*p99
        label='Evict' if drop else 'Keep'
        color=['#7790a1','#3970ac','#00846b'][j]
        svg.append(f'<text x="22" y="{y}">{label} / {plan}</text><rect x="190" y="{y-17}" width="{w}" height="21" fill="{color}"/><text x="{203+w}" y="{y}">{p99:.0f}</text>')
    a,b=runs[drop,'retain'],runs[drop,'warm']
    for col in [0,1,2]:
        ratios=[a[k][col]/b[k][col] for k in a]
        print(drop,col,round(median(ratios),3),sum(x<1 for x in ratios))
svg.append('</svg>')
base.with_suffix('.svg').write_text('\n'.join(svg)+'\n')
