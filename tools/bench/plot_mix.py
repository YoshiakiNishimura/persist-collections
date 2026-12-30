"""Compute per-trial throughputs and per-type latency without the first point."""
from collections import defaultdict
import csv
from pathlib import Path
from statistics import median
from math import ceil

base=Path('measurements/register523')
runs=defaultdict(dict)
keys={}
with base.with_suffix('.csv').open() as f:
    for row in csv.DictReader(f):
        step,t=int(row['step']),int(row['trial'])
        assert keys.setdefault(t,row['keys_sha256'])==row['keys_sha256']
        ns=list(map(int,row['latencies_ns'].split()))[1:]
        assert len(ns)==300 and min(ns)>0
        sample=[300e9/sum(ns),int(row['blocks'])/2048]
        for is_range in [False,True]:
            data=sorted(v/1000 for j,v in enumerate(ns,1) if bool(step and j%step==0)==is_range)
            sample.extend((median(data),data[ceil(len(data)*.99)-1]) if data else (0,0))
        sample.append(100*sum(v for j,v in enumerate(ns,1) if step and j%step==0)/sum(ns))
        r=runs[step,row['plan']]
        assert t not in r
        r[t]=sample
assert len(runs)==21 and all(set(v)==set(range(14)) for v in runs.values())
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="970" height="455" font-family="sans-serif" fill="#173753"><rect width="100%" height="100%" fill="white"/>',
     '<text x="24" y="35" font-size="20">Queries/s · 256 MiB payload · median of 14 runs</text>']
for i,(step,title) in enumerate([(0,'Point'),(10,'90% point + 10% range'),(1,'Range')]):
    x=167+i*265
    svg.append(f'<text x="{x}" y="80">{title}</text>')
    for j,(plan,label) in enumerate([('regional','PC learned'),('buffer','PC aligned'),('mapped','PC mmap'),
                                      ('sqlite','SQLite'),('redb','redb'),('lmdb','LMDB'),('rocksdb','RocksDB')]):
        r=runs[step,plan]
        rate,mb,p50,p99,r50,r99,share=map(median,zip(*r.values()))
        rates=[v[0] for v in r.values()]
        print(step,label,round(rate),round(min(rates)),round(max(rates)),round(mb,1),*[round(m) for m in (p50,p99,r50,r99,share)])
        y=127+j*47
        if not i:
            svg.append(f'<text x="18" y="{y}">{label}</text>')
        color='#00846b' if j<3 else '#3970ac'
        peak=max(median(v[0] for v in s.values()) for s in runs.values())
        w=180*rate/peak
        svg.append(f'<rect x="{x}" y="{y-15}" width="{w}" height="18" fill="{color}"/><text x="{x+w+6}" y="{y}">{rate:,.0f}</text>')
svg.append('</svg>')
base.with_suffix('.svg').write_text('\n'.join(svg)+'\n')
