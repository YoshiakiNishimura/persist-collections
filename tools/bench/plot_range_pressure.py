"""Aggregate timed calls only, stratifying cache probes by operation."""
from collections import defaultdict
import csv,gzip,sys
from math import ceil
from pathlib import Path
from statistics import median
base=Path(__file__).parent/'measurements'
run=sys.argv[1]
trials=10 if run=="484" else 6
data=defaultdict(list)
with gzip.open(base/f'register{run}.csv.gz','rt') as f:
    for r in csv.DictReader(f):
        data[int(r['rows']),r['hot'],int(r['point_pct']),r['policy']].append(r)
stats={}
for key,rs in data.items():
    assert len(rs)==1000*trials
    ref=data[key[:3]+('bypass',)]
    assert all((a['op'],a['key'],a['trial'])==(b['op'],b['key'],b['trial']) for a,b in zip(rs,ref))
    rates=[1e12/sum(int(r['ns']) for r in rs if int(r['trial'])==i) for i in range(trials)]
    vals=[round(trials*1e12/sum(int(r['ns']) for r in rs)),round(min(rates)),round(max(rates))]
    for op in ['point','range']:
        sample=[r for r in rs if r['op']==op]
        times=sorted(int(r['ns']) for r in sample)
        hits=sum(int(r['hits']) for r in sample)
        probes=hits+sum(int(r['misses']) for r in sample)
        vals.extend([round(median(times)/1000,3) if times else '-',round(times[ceil(.99*len(times))-1]/1000,3) if times else '-',round(100*hits/probes,1) if probes else '-'])
    vals.append(sum(int(r['evictions']) for r in rs))
    stats[key]=vals
    print(*key,*vals)
policies=list(dict.fromkeys(k[3] for k in stats))
colors={'bypass':'#637997','shared':'#028674','second':'#c86121','priority':'#6554bf','combined':'#a12b63'}
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="960" height="690" viewBox="0 0 960 690">',
     '<rect width="100%" height="100%" fill="#f7fafc"/>',
     '<g font-family="sans-serif" fill="#172e42"><text x="24" y="34" font-size="20">Mixed reads · thousands of calls/s · 1 MiB decoded page budget</text>']
for i,p in enumerate(policies):
    svg.append(f'<text x="{24+i*180}" y="66" fill="{colors[p]}">{p}</text>')
for col,hot in enumerate(['false','true']):
    x=24+465*col
    title=['Uniform ranges','90% of ranges in first 256 KiB'][col]
    svg.append(f'<text x="{x}" y="108">{title} · 32 MiB data</text>')
    for j,pct in enumerate([0,50,90]):
        y=146+j*180
        svg.append(f'<text x="{x}" y="{y}">{pct}% point reads</text>')
        for i,p in enumerate(policies):
            rate=stats[32768,hot,pct,p][0]/1000
            w=rate*340/max(stats[32768,hh,q,pp][0]/1000 for hh in ('true','false') for q in (0,50,90) for pp in policies)
            top=y+9+28*i
            svg.extend([f'<rect x="{x}" y="{top}" width="{w}" height="22" fill="{colors[p]}"/>',
                        f'<text x="{x+w+8}" y="{top+16}">{rate:.1f}</text>'])
(base/f'register{run}.svg').write_text('\n'.join(svg+['</g></svg>']))
