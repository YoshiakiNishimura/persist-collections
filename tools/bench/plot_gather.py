"""Compare before/during paired ratios without pooling CPU placements."""
import csv
from pathlib import Path
from statistics import median
from collections import defaultdict

base = Path('measurements/register518')
runs = defaultdict(dict)
with base.with_suffix('.csv').open() as src:
    for row in csv.DictReader(src):
        key = row['cpus'],row['clients'],row['keys'],row['plan']
        t = int(row['run'])
        assert t not in runs[key] and int(row['retries'])==0
        runs[key][t] = (256e9/int(row['wall_ns']),int(row['p50_ns'])/1e6,
                        int(row['p99_ns'])/1e6,256/int(row['groups']),
                        int(row['voluntary'])+int(row['involuntary']))
assert len(runs)==16 and all(set(v)==set(range(10)) for v in runs.values())
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="880" height="650" font-family="sans-serif" fill="#173753"><rect width="100%" height="100%" fill="white"/>',
       '<text x="20" y="32" font-size="20">Durable increments/s · CPUs / writers / keys · median of 10 runs</text>']
scale = 470/max(median(x[0] for x in v.values()) for v in runs.values())
for i, (cpus,n,mode) in enumerate(sorted({k[:3] for k in runs})):
    a,b = (runs[cpus,n,mode,p] for p in ['during','before'])
    ratios = [b[t][0]/a[t][0] for t in a]
    y = 70+i*73
    svg.append(f'<text x="18" y="{y+12}">{cpus} / {n} / {mode}</text>')
    for name,v,color in [('During',a,'#3970ac'),('Before',b,'#00846b')]:
        rate,p50,p99,width,cs=map(median,zip(*v.values()))
        rates=[x[0] for x in v.values()]
        print(f'|{cpus}|{n}|{mode}|{name}|{rate:,.0f} ({min(rates):,.0f}–{max(rates):,.0f})|{p50:.2f}|{p99:.2f}|{width:.2f}|{cs:g}|')
        w=rate*scale
        svg.append(f'<text x="160" y="{y}">{name}</text><rect x="237" y="{y-15}" width="{w}" height="18" fill="{color}"/><text x="{251+w}" y="{y}">{rate:,.0f}</text>')
        y+=26
    print(cpus,n,mode,round(median(ratios),3),sum(x>1 for x in ratios))
svg.append('</svg>')
base.with_suffix('.svg').write_text('\n'.join(svg)+'\n')
