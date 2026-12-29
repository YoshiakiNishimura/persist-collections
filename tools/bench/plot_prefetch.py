"""Render bounded point hints. Latency is per batch, throughput per key."""
import csv
from pathlib import Path
from statistics import median
import sys
p=Path(sys.argv[1])
with p.open() as f:
    rows=list(csv.DictReader(f))
adaptive = 'hint_batches' in rows[0]
plans = ['never','always','paired4','paired8','phase'] if adaptive else ['normal-map','random-map','hint4','hint16','hint64']
runs = 20 if adaptive else 10
assert len(rows)==2*runs*len(plans) and all(r['after']=='0' for r in rows)
out=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 940 610">',
     '<rect width="940" height="610" fill="#f6f8fc"/><g font-family="sans-serif" font-size="16" fill="#162e44">']
def text(x,y,s):
    out.append(f'<text x="{x}" y="{y}">{s}</text>')
for offset,phase in [(0,'cold'),(295,'repeat')]:
    data=[]
    for plan in plans:
        group=[r for r in rows if r['pass']==phase and r['engine']==plan]
        assert sorted(int(r['run']) for r in group)==list(range(1,runs+1))
        rates=[2048e9/int(r['total_ns']) for r in group]
        def mid(k):
            return median(int(r[k]) for r in group)
        data.append((plan,median(rates),mid('batch_p50_ns')/1e6,mid('batch_p99_ns')/1e6,mid('read_bytes')/2**20))
        if adaptive:
            expected = dict(never=0,always=32,phase=32 if phase=='cold' else 0)
            if plan in expected:
                assert all(int(r['hint_batches'])==expected[plan] for r in group)
            else:
                probes = 32//int(plan[-1])
                assert all(probes<=int(r['hint_batches'])<=32-probes for r in group)
            print('hints minor major:', *[mid(k) for k in ('hint_batches','minor_faults','major_faults')])
        print(phase,plan,round(min(rates)),round(max(rates)),*[round(x,3) for x in data[-1][1:]])
    for x,label in [(26,phase),(190,f'keys/s ({runs} runs, median)'),(570,'p50 ms'),(680,'max ms'),(795,'read MiB')]:
        text(x,42+offset,label)
    for i,(name,rate,mid_ms,max_ms,mib) in enumerate(data):
        y=85+43*i+offset
        text(26,y,name)
        width=245*rate/max(d[1] for d in data)
        out.append(f'<rect x="190" y="{y-17}" width="{width}" height="21" fill="#148172"/>')
        text(450,y,f'{rate:,.0f}')
        for x,v in zip([570,680,795],[mid_ms,max_ms,mib]):
            text(x,y,f'{v:.3f}')
text(26,585,'Scales differ by phase. Latency is per batch of 64 keys. Read MiB covers all 32 batches.')
p.with_suffix('.svg').write_text('\n'.join(out+['</g></svg>'])+'\n')
