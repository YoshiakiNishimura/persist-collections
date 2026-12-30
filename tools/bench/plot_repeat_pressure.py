"""Separate passes and per-process input. Count repeated keys as requests."""
from collections import defaultdict
import csv
from pathlib import Path
from statistics import median

import sys
independent=sys.argv[1:]==['530']
layout=independent or sys.argv[1:]==['529']
base=Path('measurements/register530' if independent else 'measurements/register529' if layout else 'measurements/register528')
runs=defaultdict(dict)
keys={}
with base.with_suffix('.csv').open() as f:
    for r in csv.DictReader(f):
        seed=int(r['seed'])
        assert keys.setdefault(seed,r['digest'])==r['digest']
        k=(r['plan'],int(r['pass']))
        assert seed not in runs[k] and int(r['oom_kill'])==0
        runs[k][seed]=(12288e9/int(r['total_ns']),int(r['p50_ns'])/1000,
                      int(r['p99_ns'])/1000,int(r['io_bytes'])/2**20,
                      int(r['peak'])/2**20,int(r['max_events']))
assert len(runs)==21 and all(len(v)==7 for v in runs.values())
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="970" height="475" font-family="sans-serif" fill="#173753"><rect width="100%" height="100%" fill="white"/>',
     '<text x="24" y="35" font-size="20">Point lookups/s · 64 MiB cgroup · 256 MiB payload · median of 7 runs</text>']
scale=172/max(median(r[0] for r in v.values()) for v in runs.values())
plans=[('plain','PC 8K'),('small','PC 4K'),('fifo','8K FIFO'),('smallfifo','4K FIFO'),
       ('sqlite','SQLite'),('rocksdb','RocksDB'),('lmdb_random','LMDB NR')] if layout else [('plain','PC plain'),('warm','PC warm'),('retain','PC retain'),
        ('sqlite','SQLite'),('redb','redb'),('rocksdb','RocksDB'),('lmdb','LMDB')]
for i,(plan,label) in enumerate(plans):
    y=122+i*49
    svg.append(f'<text x="22" y="{y}">{label}</text>')
    rates=[]
    for p in range(1,4):
        v=runs[plan,p]
        rate,p50,p99,mb,peak,events=map(median,zip(*v.values()))
        rates.append(rate)
        x=139+(p-1)*275
        if not i:
            suffix=' (own scale)' if layout else ''
            svg.append(f'<text x="{x}" y="80">Pass {p}{suffix}</text>')
        color='#00846b' if i<(4 if layout else 3) else '#3970ac'
        if layout:
            scale=172/max(median(r[0] for r in rows.values()) for (_,j),rows in runs.items() if j==p)
        w=rate*scale
        svg.append(f'<rect x="{x}" y="{y-16}" width="{w}" height="20" fill="{color}"/><text x="{x+w+6}" y="{y}">{rate:,.0f}</text>')
    low,high=min(a[0] for a in v.values()),max(a[0] for a in v.values())
    latency=f'{p99:.2f}' if layout else f'{p99:.0f}'
    print(f'|{label}|{rates[0]:,.0f}|{rates[1]:,.0f}|{rate:,.0f} ({low:,.0f}–{high:,.0f})|{p50:.1f}|{latency}|{mb:.1f}|{events}|')
svg.append('</svg>')
base.with_suffix('.svg').write_text('\n'.join(svg)+'\n')

if independent:
    from collections import OrderedDict
    import hashlib
    import random
    # Trace replay model only. Verify the exact measured key sequences.
    weights=[(i+1)**(-0.7) for i in range(262144)]
    counts=[[],[],[]]
    for seed,digest in keys.items():
        ids=random.Random(seed).choices(range(len(weights)),weights,k=3*12288)
        assert hashlib.sha256(''.join(f'{v}\n' for v in ids).encode()).hexdigest()==digest
        cache=OrderedDict()
        for p in range(3):
            hits=0
            for k in ids[p*12288:(p+1)*12288]:
                if k in cache:
                    hits+=1
                else:
                    if len(cache)==12288:
                        cache.popitem(last=False)
                    cache[k]=None
            counts[p].append(hits/12288)
    print('modeled FIFO hits',list(map(median,counts)))
