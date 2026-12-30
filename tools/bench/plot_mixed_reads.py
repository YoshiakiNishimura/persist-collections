"""Summarize point and range latency and combined operations per second."""
import csv
import gzip
from collections import defaultdict
from math import ceil
from pathlib import Path
from statistics import median
import sys

base=Path(__file__).parent/'measurements'
run=sys.argv[1]
groups=defaultdict(list)
totals=defaultdict(int)
builds={}
with gzip.open(base/f'register{run}.csv.gz','rt') as f:
    for t,j,e,b,n,k,ns,*extra in csv.reader(f):
        if t=='trial':
            continue
        if extra and extra[0]:
            build,size=map(int,extra)
            assert builds.setdefault((int(b),int(t)),(build,size))==(build,size)
        groups[e,int(b),int(n)].append(int(ns))
        totals[e,int(b),int(t)]+=int(ns)
names=dict(pc='PC branch priority',fifo='PC FIFO',sqlite='SQLite',redb='redb',lmdb='LMDB',rocksdb='RocksDB')
if run=='486':
    del names['fifo']
    names.update(mapped='PC mmap',branch='PC branches',mapped_branch='PC mmap branch')
if run=='487':
    del names['fifo'],names['pc']
    names.update(mapped_branch='Map owned',mapped_point_branch='Map borrow get',
                 mapped_borrow_branch='Map borrow both',branch='Read owned',borrow_branch='Read borrow both')
if run in ('488','489'):
    del names['fifo'],names['pc']
    variant='mapped_leaf' if run=='489' else 'mapped_index'
    names.update({variant:'Leaf directory' if run=='489' else 'Mapped index','mapped_borrow_branch':'Borrow per read'})
    for b in (1,32):
        costs=[builds[b,t][0] for t in range(10)]
        indexed=sum(totals[variant,b,t] for t in range(10))
        borrowed=sum(totals['mapped_borrow_branch',b,t] for t in range(10))
        print('build',b,median(costs)/1e6,min(costs)/1e6,max(costs)/1e6,
              {builds[b,t][1] for t in range(10)},round(81920e9/(indexed+sum(costs))),
              ceil(8192*sum(costs)/(borrowed-indexed)) if borrowed>indexed else None)
def stats(e,b):
    times=[totals[e,b,t] for t in range(10)]
    rates=[8192e9/t for t in times]
    vals=[round(81920e9/sum(times)),round(min(rates)),round(max(rates))]
    for n in (1,32):
        series=sorted(groups[e,b,n])
        assert len(series)==40960
        vals.extend([round(median(series)/1000,3),round(series[ceil(.99*len(series))-1]/1000,3)])
    return vals

results={b:sorted([(stats(e,b),e) for e in names],reverse=True) for b in (1,32)}
scale=295/max(v[0] for rows in results.values() for v,e in rows)
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="1160" height="520" viewBox="0 0 1160 520">',
     '<rect width="100%" height="100%" fill="#f7fafc"/>',
     f'<g font-family="sans-serif" fill="#172e42"><text x="24" y="34" font-size="20">Mixed reads / second · {256 if run=="489" else 32} MiB of values · 1 lookup + 1 ordered scan of 32 rows</text>',
     '<text x="24" y="63" font-size="14">10 warm trials · requested engine budgets exclude OS cache · LMDB uses OS cache in both panels</text>']
for j,(budget,rows) in enumerate(results.items()):
    x=24+570*j
    svg.append(f'<text x="{x}" y="105" font-weight="bold">{budget} MiB requested</text>')
    for i,(v,e) in enumerate(rows):
        print(budget,e,*v)
        top=126+44*i
        color='#00ae98' if e in ('pc',variant if run in ('488','489') else 'mapped_borrow_branch') else '#8fb5d9'
        w=v[0]*scale
        svg.extend([f'<text x="{x}" y="{top+17}">{names[e]}</text>',
                    f'<rect x="{x+155}" y="{top}" width="{w}" height="24" fill="{color}"/>',
                    f'<text x="{x+163+w}" y="{top+17}">{v[0]:,}</text>'])
(base/f'register{run}.svg').write_text('\n'.join(svg+['</g></svg>']))
