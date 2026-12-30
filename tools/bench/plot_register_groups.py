"""Generate the paired registration chart and group latency table."""
import csv
import gzip
from math import ceil
from pathlib import Path

base = Path(__file__).parent / 'measurements'
with gzip.open(base/'register474.csv.gz', 'rt') as f:
    rows = list(csv.DictReader(f))
assert len(rows) == 28800
for t in range(10):
    assert len({r['sha256'] for r in rows if int(r['trial']) == t}) == 1

def stats(engine, width):
    rs = [r for r in rows if r['engine'] == engine and int(r['width']) == width]
    rates, total = [], 0
    for t in range(10):
        trial = [r for r in rs if int(r['trial']) == t]
        assert [int(r['id']) for r in trial] == list(range(512//width))
        (elapsed,) = {int(r['process_ns']) for r in trial}
        total += elapsed
        rates.append(512e9/sum(int(r['commit_ns']) for r in trial))
    times = sorted(int(r['commit_ns']) for r in rs)
    return (5120e9/sum(times),min(rates),max(rates),5120e9/total,
            *(times[ceil(len(times)*q)-1]/1000 for q in (.5,.99)))

svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="850" height="400" viewBox="0 0 850 400">',
       '<rect width="100%" height="100%" fill="#f7fafc"/>',
       '<g font-family="sans-serif" fill="#172e42"><text x="24" y="34" font-size="20">Registrations / second · 1 vs 8 per durable transaction</text>',
       '<text x="24" y="60" font-size="14">10 × 512 records per arm · blue = individual · green = atomic groups of eight</text>']
engines = dict(pc='persist-collections',sqlite='SQLite',rocksdb='RocksDB',lmdb='LMDB',redb='redb')
results = [(stats(e,8),stats(e,1),name) for e,name in engines.items()]
scale = 510/max(b[0] for b,a,n in results)
for i,(batch,single,name) in enumerate(sorted(results,reverse=True)):
    y = 100+62*i
    print(name,round(batch[0]/single[0],2),*(round(x) for x in single+batch))
    svg.append(f'<text x="24" y="{y+8}">{name}</text>')
    for j,(rate,*_) in enumerate((single,batch)):
        color = ['#94bce0','#00ae98'][j]
        top = y-17+j*22
        w = rate*scale
        svg.extend([f'<rect x="190" y="{top}" width="{w}" height="19" fill="{color}"/>',
                    f'<text x="{200+w}" y="{top+15}">{rate:,.0f}</text>'])
(base/'register474.svg').write_text('\n'.join(svg+['</g></svg>']))
