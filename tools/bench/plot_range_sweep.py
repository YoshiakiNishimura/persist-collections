"""Median per-request latency across trial means; each trial has 512 starts."""
from pathlib import Path
import csv
from statistics import quantiles,median

base=Path(__file__).parent/'measurements'
with (base/'register503.csv').open() as f:
    rows=list(csv.DictReader(f))
assert len(rows)==490
for trial in range(14):
    group=[r for r in rows if int(r['trial'])==trial]
    assert len(group)==35 and len({r['trace'] for r in group})==1
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="1110" height="508">',
     '<rect width="100%" height="100%" fill="#f7fafc"/><g font-family="sans-serif" fill="#162f45">',
     '<text x="24" y="36" font-size="23">Mixed point and range reads · 256 MiB payload</text>',
     '<text x="24" y="66">Median of 14 trial means in µs · each column scaled independently · shorter is faster</text>']
plans=['prefix','buffer','mapped','sqlite','redb','rocksdb','lmdb']
values=[]
for i,label in enumerate(['PC · prefix','PC · buffer','PC · mmap','SQLite','redb','RocksDB','LMDB']):
    svg.append(f'<text x="24" y="{151+i*53}">{label}</text>')
    result=[]
    for code in [1,8,32,128,0]:
        sample=[r for r in rows if int(r['code'])==code and r['plan']==plans[i]]
        assert sorted(int(r['position']) for r in sample)==sorted(list(range(7))*2)
        times=[int(r['total_ns'])/512000 for r in sample]
        result.append(median(times))
        if code==32:
            stats=([round(x,2) for x in quantiles(times,method='inclusive')],
                   round(14*1e6/sum(times)),round(median(int(r['p99_ns']) for r in sample)/1e3,2))
    print(label,[round(v,2) for v in result],stats)
    values.append(result)
for j,label in enumerate(['1 key','8 rows','32 rows','128 rows','32 point gets']):
    x=155+189*j
    svg.append(f'<text x="{x}" y="108" font-weight="bold">{label}</text>')
    scale=115/max(r[j] for r in values)
    for i,row in enumerate(values):
        w=scale*row[j]
        y=133+i*53
        color=['#526880','#007d73','#7441a6'][i] if i<3 else '#527ba0'
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="23" fill="{color}"/>')
        svg.append(f'<text x="{x+w+5}" y="{y+18}">{row[j]:.2f}</text>')
(base/'register503.svg').write_text('\n'.join(svg+['</g></svg>']))
