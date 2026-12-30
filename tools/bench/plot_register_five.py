"""Regenerate the single-registration throughput chart from raw samples."""
import csv
import gzip
from collections import Counter
from pathlib import Path
from math import ceil

base = Path(__file__).parent / 'measurements'
with gzip.open(base/'register473.csv.gz', 'rt') as f:
    rows = list(csv.DictReader(f))
assert len(rows) == 25600
for t in range(10):
    assert len({r['sha256'] for r in rows if int(r['trial']) == t}) == 1

def quantile(rs, key, q):
    return sorted(int(r[key]) for r in rs)[ceil(len(rs)*q)-1]/1000

def stats(engine):
    rs = [r for r in rows if r['engine'] == engine]
    rates, positions, total = [], [], 0
    for t in range(10):
        trial = [r for r in rs if int(r['trial']) == t]
        assert [int(r['id']) for r in trial] == list(range(512))
        (elapsed,) = {int(r['process_ns']) for r in trial}
        (position,) = {int(r['position']) for r in trial}
        total += elapsed
        positions.append(position)
        rates.append(512e9/sum(int(r['commit_ns']) for r in trial))
    assert Counter(positions) == Counter(list(range(5))*2)
    return (5120e9/sum(int(r['commit_ns']) for r in rs), engine,
            min(rates), max(rates), 5120e9/total,
            *(quantile(rs,k,q) for k in ('commit_ns','point_ns') for q in (.5,.99)))

svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="820" height="345" viewBox="0 0 820 345">',
       '<rect width="100%" height="100%" fill="#f7fafc"/>',
       '<g font-family="sans-serif" fill="#172e42"><text x="24" y="34" font-size="20">Durable registrations / second · one writer</text>',
       '<text x="24" y="60" font-size="14">10 × 512 transactions per engine · bars = pooled rate · whiskers = trial min–max</text>']
results = sorted(map(stats, ('pc','sqlite','rocksdb','lmdb','redb')),reverse=True)
scale = 490/max(r[3] for r in results)
for i, (rate, label, lo, hi, *rest) in enumerate(results):
    print(label, *(round(x,3) for x in [rate, lo, hi, *rest]))
    y = 100+50*i
    color = '#00ae98' if label == 'pc' else '#94bce0'
    name = dict(pc='persist-collections',sqlite='SQLite',rocksdb='RocksDB',lmdb='LMDB').get(label,label)
    svg.extend([f'<text x="24" y="{y+5}">{name}</text>',
                f'<rect x="190" y="{y-13}" width="{rate*scale}" height="26" fill="{color}"/>',
                f'<path stroke="#172e42" d="M{190+lo*scale} {y-6}v12m0 -6h{(hi-lo)*scale}m0 -6v12"/>',
                f'<text x="710" y="{y+5}">{rate:,.0f}</text>'])
(base/'register473.svg').write_text('\n'.join(svg+['</g></svg>']))
