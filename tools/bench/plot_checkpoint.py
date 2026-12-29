"""Validate balanced trials and graph write rate and separate restart timings."""
import csv
from pathlib import Path
from statistics import median, quantiles
import sys

src, replay=map(Path,sys.argv[1:])
def load(path):
    with path.open() as f:
        return list(csv.DictReader(f))
rows=load(src)
acks=load(src.with_suffix('.puts.csv'))
reopens=load(replay)
labels={'pc':'COW','rocksdb':'RocksDB','lmdb':'LMDB','sqlite':'SQLite','redb':'redb'}
labels.update({f'redo{n}':f'Redo / {n}' for n in (128,256,512,1024)})
assert len(rows)==162 and len(acks)==1296 and len(reopens)==64
assert all(int(r['keys'])==1024 and int(r['width'])==128 for r in rows)
assert len({(r['run'],r['engine'],r['index']) for r in acks})==len(acks)
def balanced(group,plans,blocks):
    assert sorted(int(r['run']) for r in group)==list(range(1,plans*blocks+1))
    assert sorted(int(r['position']) for r in group)==sorted(list(range(1,plans+1))*blocks)
rates={}
for e in labels:
    g=[r for r in rows if r['engine']==e]
    balanced(g,9,2)
    assert all(int(r['redo_keys'])==(int(e[4:]) if e.startswith('redo') else 0) for r in g)
    rates[e]=[1024e9/int(r['elapsed_ns']) for r in g]
out=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1024 655">',
     '<rect width="1024" height="655" fill="#f7f9fc"/>',
     '<g font-family="sans-serif" font-size="16" fill="#19344a">']
def text(x,y,value):
    out.append(f'<text x="{x}" y="{y}">{value}</text>')
text(25,38,'Durable grouped inserts • 8 × 128 keys • 18 trials • bars show median, lines show middle 50%')
for x,l in [(25,'Engine / limit'),(200,'keys/s'),(630,'group p99 ms'),(790,'drain ms'),(898,'reopen ms')]:
    text(x,85,l)
scale=320/max(quantiles(v,n=4,method='inclusive')[2] for v in rates.values())
for i,e in enumerate(sorted(labels,key=lambda e:median(rates[e]),reverse=True)):
    y=130+48*i
    v=rates[e]
    lo,m,hi=quantiles(v,n=4,method='inclusive')
    z=sorted(int(r['ns']) for r in acks if r['engine']==e)
    assert len(z)==144
    tail=z[(99*len(z)-1)//100]/1e6
    text(25,y,labels[e])
    color='#047466' if e.startswith('redo') else '#507fb2'
    out.append(f'<rect x="200" y="{y-18}" width="{m*scale}" height="23" fill="{color}"/>')
    out.append(f'<path d="M{200+lo*scale} {y-6}H{200+hi*scale}" stroke="#172d43" stroke-width="3"/>')
    text(540,y,f'{m:,.0f}')
    text(630,y,f'{tail:.2f}')
    print(e,round(min(v)),round(m),round(max(v)),round(tail,2))
    if e.startswith('redo'):
        g=[r for r in reopens if r['capacity']==e[4:]]
        balanced(g,4,4)
        assert all(r['capacity']==r['pending_keys'] for r in g)
        drain=median(int(r['drain_ns']) for r in rows if r['engine']==e)/1e6
        metrics=[median(int(r[k]) for r in g) for k in ('open_ns','pending_bytes','p50_ns','p99_ns')]
        text(790,y,f'{drain:.2f}')
        text(898,y,f'{metrics[0]/1e6:.3f}')
        print('drain ms / open ns / bytes / p50 ns / p99 ns',round(drain,2),*metrics)
text(25,590,'Redo throughput includes final checkpoint. Reopen is measured separately after process exit before drain.')
text(25,620,'16 restart trials per limit • OS caches retained • independent puts, no group atomicity for Redo')
src.with_suffix('.svg').write_text('\n'.join(out+['</g></svg>'])+'\n')
