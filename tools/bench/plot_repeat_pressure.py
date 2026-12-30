"""Separate passes and per-process input. Count repeated keys as requests."""
from collections import defaultdict
import csv
from pathlib import Path
from statistics import median

base=Path('measurements/register528')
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
for i,(plan,label) in enumerate([('plain','PC plain'),('warm','PC warm'),('retain','PC retain'),
        ('sqlite','SQLite'),('redb','redb'),('rocksdb','RocksDB'),('lmdb','LMDB')]):
    y=122+i*49
    svg.append(f'<text x="22" y="{y}">{label}</text>')
    rates=[]
    for p in range(1,4):
        v=runs[plan,p]
        rate,p50,p99,mb,peak,events=map(median,zip(*v.values()))
        rates.append(rate)
        x=139+(p-1)*275
        if not i:
            svg.append(f'<text x="{x}" y="80">Pass {p}</text>')
        color='#00846b' if i<3 else '#3970ac'
        w=rate*scale
        svg.append(f'<rect x="{x}" y="{y-16}" width="{w}" height="20" fill="{color}"/><text x="{x+w+6}" y="{y}">{rate:,.0f}</text>')
    low,high=min(a[0] for a in v.values()),max(a[0] for a in v.values())
    print(f'|{label}|{rates[0]:,.0f}|{rates[1]:,.0f}|{rate:,.0f} ({low:,.0f}–{high:,.0f})|{p50:.1f}|{p99:.0f}|{mb:.1f}|{events}|')
svg.append('</svg>')
base.with_suffix('.svg').write_text('\n'.join(svg)+'\n')
