"""Median stage durations (not additive medians) and wall throughput."""
import csv
from pathlib import Path
from statistics import median,quantiles
import sys

p=Path(sys.argv[1])
with p.open() as f:
    runs=list(csv.DictReader(f))
names={'pc':'COW','redo':'Redo direct','buffered':'Redo buffered','lmdb':'LMDB',
       'sqlite':'SQLite','rocksdb':'RocksDB','redb':'redb'}
retain=any(r['engine']=='retained' for r in runs)
if retain: names['retained']='Redo retained'
mapped=any(r['engine']=='mapped' for r in runs)
if mapped: names['mapped']='Redo mmap'
n=len(names)
assert len(runs)==4*n*n
out=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1130 1042">',
     '<rect width="1130" height="1042" fill="#f5f8fc"/>',
     '<g font-family="sans-serif" font-size="16" fill="#122e44">']
def text(x,y,s):
    out.append(f'<text x="{x}" y="{y}">{s}</text>')
text(24,36,f'Read after durable group • 8 × 128 inserts • {2*n} runs • median and middle 50%')
for offset,ratio in [(0,1),(468,9)]:
    groups={e:[r for r in runs if r['engine']==e and int(r['ratio'])==ratio] for e in names}
    rates={}
    for e,rows in groups.items():
        assert [int(r['run']) for r in rows]==list(range(1,2*n+1))
        assert sorted(int(r['position']) for r in rows)==sorted(list(range(1,n+1))*2)
        rates[e]=[1024e9/int(r['elapsed_ns']) for r in rows]
    scale=262/max(quantiles(v,n=4,method='inclusive')[2] for v in rates.values())
    for x,h in [(24,f'{ratio} read / put'),(200,'inserts/s'),(585,'puts ms'),(716,'reads ms'),(840,'drain ms'),(950,'read p99 ms')]:
        text(x,offset+82,h)
    for i,e in enumerate(sorted(names,key=lambda e:median(rates[e]),reverse=True)):
        rows=groups[e]
        lo,rate,hi=quantiles(rates[e],n=4,method='inclusive')
        def stage(k):
            return [sum(int(r[f'{k}{j}_ns']) for j in range(8))/1e6 for r in rows]
        reads=sorted(int(r[f'lookup{j}_ns'])/1e6 for r in rows for j in range(8))
        values=[median(stage('put')),median(stage('lookup')),median(int(r['drain_ns']) for r in rows)/1e6,
                reads[(len(reads)*99-1)//100]]
        print(ratio,e,round(min(rates[e])),round(rate),round(max(rates[e])),*[round(v,3) for v in values])
        y=offset+124+42*i
        text(24,y,names[e])
        color='#0b7465' if e in ('pc','redo','buffered','retained','mapped') else '#517db0'
        out.append(f'<rect x="200" y="{y-17}" width="{rate*scale}" height="22" fill="{color}"/>')
        out.append(f'<path d="M{200+lo*scale} {y-6}H{200+hi*scale}" stroke="#122e44" stroke-width="3"/>')
        text(490,y,f'{rate:,.0f}')
        for x,v in zip([585,716,840,950],values):
            text(x,y,f'{v:.3f}')
    a,b=(rates['retained'],rates['buffered']) if retain else (rates['buffered'],rates['redo'])
    if mapped: a,b=rates['mapped'],rates['retained']
    print('paired',sum(x>y for x,y in zip(a,b)),median(x/y for x,y in zip(a,b)))
text(24,1004,'Separate scales. Read p99 is per group including snapshot setup. Redo drain included in rate. No redo group atomicity.')
p.with_suffix('.svg').write_text('\n'.join(out+['</g></svg>'])+'\n')
