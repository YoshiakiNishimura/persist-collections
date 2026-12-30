"""Plot warm reopen latency through the first 34 body lookups."""
from pathlib import Path
import csv
import sys
from statistics import median

base = Path(__file__).parent/'measurements'
assert sys.argv[1:] in ([], ['--overlap'])
run = 'register478' if sys.argv[1:] else 'register475'
with (base/f'{run}.csv').open() as f:
    rows=list(csv.DictReader(f))
assert len(rows)==300
for t in range(30):
    assert len({r['sha256'] for r in rows if int(r['trial'])==t})==1

def stats(engine,mode):
    rs=[r for r in rows if r['engine']==engine and r['mode']==mode]
    assert sorted(int(r['trial']) for r in rs)==list(range(30))
    times=sorted(int(r['open34_ns'])/1e6 for r in rs)
    total=[int(r['load_ns'])+int(r['open34_ns']) for r in rs]
    return median(times), times[28], 30*512e9/sum(total), median(total)/1e6

engines=dict(pc='persist-collections',sqlite='SQLite',rocksdb='RocksDB',lmdb='LMDB',redb='redb')
results=sorted((stats(e,'kill'),stats(e,'close'),n) for e,n in engines.items())
scale=490/max(max(a[1],b[1]) for a,b,n in results)
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="850" height="410" viewBox="0 0 850 410">',
     '<rect width="100%" height="100%" fill="#f7fafc"/>',
     '<g font-family="sans-serif" fill="#172e42"><text x="24" y="34" font-size="20">Reopen + 34 reads (ms) · 30 trials per arm</text>',
     '<text x="24" y="60" font-size="14">Bars = median · dots = p95 · blue = clean close · orange = SIGKILL after last batch</text>']
for i,(kill,close,name) in enumerate(results):
    y=100+62*i
    print(name,*(round(x,3) for x in close+kill))
    svg.append(f'<text x="24" y="{y+8}">{name}</text>')
    for j,(p50,p95,*_) in enumerate((close,kill)):
        color=['#5389b7','#d66b34'][j]
        top=y-17+j*23
        svg.extend([f'<rect x="190" y="{top}" width="{p50*scale}" height="18" fill="{color}"/>',
                    f'<circle cx="{190+p95*scale}" cy="{top+9}" r="3" fill="#172e42"/>',
                    f'<text x="{204+p95*scale}" y="{top+14}">{p50:.3f} / {p95:.3f}</text>'])
(base/f'{run}.svg').write_text('\n'.join(svg+['</g></svg>']))
