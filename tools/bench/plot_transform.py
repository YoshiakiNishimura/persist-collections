"""Paired throughput for independent transactions and owner-executed increments."""
import csv
from pathlib import Path
from statistics import median
from collections import defaultdict

base = Path('measurements/register516')
runs = defaultdict(dict)
with base.with_suffix('.csv').open() as src:
    for row in csv.DictReader(src):
        key = row['clients'], row['keys'], row['plan']
        t = int(row['run'])
        assert t not in runs[key]
        runs[key][t] = (256e9/int(row['wall_ns']),int(row['retries']),
                        int(row['p50_ns'])/1e6,int(row['p99_ns'])/1e6,
                        256/int(row['groups']))
assert len(runs)==8 and all(set(v)==set(range(8)) for v in runs.values())
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="880" height="355" font-family="sans-serif" fill="#173753"><rect width="100%" height="100%" fill="white"/>',
       '<text x="20" y="32" font-size="20">Durable increments/s · pinned reader · median of 8 runs</text>']
scale = 470/max(median(x[0] for x in v.values()) for v in runs.values())
for i, (n,mode) in enumerate(sorted({k[:2] for k in runs})):
    mv,tx = (runs[n,mode,p] for p in ['history','pinned-group'])
    ratio = median(tx[t][0]/mv[t][0] for t in mv)
    y = 70+i*73
    svg.append(f'<text x="18" y="{y+12}">{n} / {mode}</text>')
    for name,v,color in [('MVCC',mv,'#3970ac'),('Transform',tx,'#00846b')]:
        rate,retry,p50,p99,width=map(median,zip(*v.values()))
        rates=[a[0] for a in v.values()]
        print(f'|{n}|{mode}|{name}|{rate:,.0f} ({min(rates):,.0f}–{max(rates):,.0f})|{retry:g}|{p50:.2f}|{p99:.2f}|{width:.2f}|')
        w=rate*scale
        svg.append(f'<text x="128" y="{y}">{name}</text><rect x="237" y="{y-15}" width="{w}" height="18" fill="{color}"/><text x="{251+w}" y="{y}">{rate:,.0f}</text>')
        y+=26
    print(n,mode,ratio)
svg.append('</svg>')
base.with_suffix('.svg').write_text('\n'.join(svg)+'\n')
