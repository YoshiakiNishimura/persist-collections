"""Separate cold setup, point queries and independent syscall runs."""
import csv
from collections import defaultdict
from statistics import median
from pathlib import Path

import sys
tail=sys.argv[1:]==['525']
base=Path('measurements/register525' if tail else 'measurements/register524')
retain=sys.argv[1:]==['526']
if retain:
    base=Path('measurements/register526')
runs=defaultdict(list)
calls=defaultdict(list)
with base.with_suffix('.csv').open() as f:
    for row in csv.DictReader(f):
        name=row['plan']
        if int(row['audit']):
            calls[name].append([int(row[k]) for k in ['reads','requested','aligned','io_ns']])
            continue
        times=list(map(int,row['latencies_ns'].split()))
        assert len(times)==301
        setup=int(row['open_ns'])
        runs[name].append([300e9/sum(times[1:]),sorted(times[1:])[296]/1e3,
                           setup/1e6,(setup+sum(times))/1e6,int(row['blocks'])/2048,
                           int(row['bytes'])/2**20])
assert len(runs)==len(calls)==5
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="880" height="410" font-family="sans-serif" fill="#173753"><rect width="100%" height="100%" fill="white"/>',
     '<text x="24" y="36" font-size="20">301 cold-start lookups · median elapsed ms and pread64 calls</text>',
     '<text x="164" y="80">Open + queries (ms)</text><text x="545" y="80">Calls during queries</text>']
plans=[('pc2','Random'),('pc2tail','Random + tail'),('pc2normal','Normal'),
       ('pc2tailnormal','Normal + tail'),('rocksdb','RocksDB')] if tail else [('pc1','PC 4 KiB'),('pc2','PC 8 KiB'),('pc4','PC 16 KiB'),
                                ('pc2normal','PC 8 KiB normal'),('rocksdb','RocksDB')]
if retain:
    plans=[('pc2normal','Normal'),('pc2tailnormal','Normal + warm'),
           ('pc2keepnormal','Normal + retain'),('pc2keep','Random + retain'),('rocksdb','RocksDB')]
for i,(name,label) in enumerate(plans):
    assert len(runs[name])==20 and len(calls[name])==5
    rate,p99,setup,total,blocks,size=map(median,zip(*runs[name]))
    reads,requested,aligned,io=map(median,zip(*calls[name]))
    rates=[r[0] for r in runs[name]]
    print(f'|{label}|{rate:,.0f} ({min(rates):,.0f}–{max(rates):,.0f})|{p99:.0f}|{setup:.2f}|{total:.2f}|{blocks:.2f}|{size:.1f}|{reads}|{requested/2**20:.2f}|')
    y=128+i*58
    svg.append(f'<text x="15" y="{y}">{label}</text>')
    for x,value,col,data,color in [(164,total,3,runs,'#00846b'),(545,reads,0,calls,'#3970ac')]:
        w=235*value/max(median(v[col] for v in vs) for vs in data.values())
        svg.append(f'<rect x="{x}" y="{y-16}" width="{w}" height="19" fill="{color}"/><text x="{x+w+6}" y="{y}">{value:.1f}</text>')
svg.append('</svg>')
base.with_suffix('.svg').write_text('\n'.join(svg)+'\n')
