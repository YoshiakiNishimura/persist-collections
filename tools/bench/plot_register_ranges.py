"""Throughput and latency per materialized inclusive range."""
import csv
import gzip
import sys
from math import ceil
from pathlib import Path
from statistics import median

base=Path(__file__).parent/'measurements'
assert sys.argv[1:] in ([],['--drain'],['--cache'])
trials=30 if sys.argv[1:] else 10
cache=sys.argv[1:]==['--cache']
run='register481' if cache else 'register480' if sys.argv[1:] else 'register479'
with gzip.open(base/f'{run}.csv.gz','rt') as f:
    rows=list(csv.DictReader(f))
assert len(rows)==(6144 if cache else 5120)*trials
engines=dict(pc='persist-collections',sqlite='SQLite',rocksdb='RocksDB',lmdb='LMDB',redb='redb')
if cache:
    engines.update(pc='PC bypass',cached='PC decoded')
    for trial in range(trials):
        trace=lambda e:[(r['sha256'],r['width'],r['start']) for r in rows if int(r['trial'])==trial and r['engine']==e]
        assert trace('pc')==trace('cached')
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="940" height="570" viewBox="0 0 940 570">',
     '<rect width="100%" height="100%" fill="#f7fafc"/>',
     '<g font-family="sans-serif" fill="#172e42"><text x="24" y="34" font-size="20">Warm range scans · median microseconds per query</text>',
     f'<text x="24" y="60" font-size="14">{256*trials:,} queries per bar · 1 KiB values · independent scales per panel</text>']
for j,width in enumerate([1,8,32,256]):
    stats=[]
    for e,name in engines.items():
        sample=[r for r in rows if int(r['width'])==width and r['engine']==e]
        times=sorted(int(r['ns']) for r in sample)
        assert len(times)==256*trials
        rates=[256e9/sum(int(r['ns']) for r in sample if int(r['trial'])==t) for t in range(trials)]
        stats.append((median(times)/1000,name))
        print(width,e,round(median(times)/1000,3),round(times[ceil(.99*len(times))-1]/1000,3),
              round(256e9*trials/sum(times)),round(min(rates)),round(max(rates)))
    x,y=24+460*(j%2),102+240*(j//2)
    scale=190/max(stats)[0]
    svg.append(f'<text x="{x}" y="{y}" font-weight="bold">{width} rows</text>')
    for i,(ms,name) in enumerate(sorted(stats)):
        top=y+16+i*(32 if cache else 36)
        color='#00ae98' if name==engines['cached' if cache else 'pc'] else '#88afd1'
        svg.extend([f'<text x="{x}" y="{top+16}">{name}</text>',
                    f'<rect x="{x+154}" y="{top}" width="{ms*scale}" height="21" fill="{color}"/>',
                    f'<text x="{x+162+ms*scale}" y="{top+16}">{ms:.3f}</text>'])
(base/f'{run}.svg').write_text('\n'.join(svg+['</g></svg>']))

if trials==30:
    for e in ('pc','sqlite','rocksdb'):
        costs=[]
        for t in range(trials):
            (ns,)={int(r['drain_ns']) for r in rows if r['engine']==e and int(r['trial'])==t}
            costs.append(ns/1e6)
        print(e,median(costs),sorted(costs)[28])
