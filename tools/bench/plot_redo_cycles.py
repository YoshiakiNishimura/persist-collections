"""Plot 64 successive group responses from the checkpoint capacity sweep."""
import csv
from pathlib import Path
from statistics import median
import sys

src=Path(sys.argv[1])
with src.open() as f:
    rows=list(csv.DictReader(f))
assert len(rows)==4096
out=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1000 660">',
     '<rect width="1000" height="660" fill="#f6f8fc"/>',
     '<g font-family="sans-serif" font-size="16" fill="#19344a">']
def text(x,y,label):
    out.append(f'<text x="{x}" y="{y}">{label}</text>')
text(24,34,'8,192 durable inserts • median response time per 128-key group • 16 runs')
data=[]
for limit in (128,256,512,1024):
    group=[r for r in rows if int(r['capacity'])==limit]
    rates=[]
    points=[]
    for trial in range(1,17):
        run=[r for r in group if int(r['run'])==trial]
        assert [int(r['index']) for r in run]==list(range(64))
        rates.append(8192e9/int(run[0]['elapsed_ns']))
    for i in range(64):
        points.append(median(int(r['group_ns']) for r in group if int(r['index'])==i)/1e6)
    latencies=sorted(int(r['group_ns']) for r in group)
    tail=latencies[(99*len(latencies)-1)//100]/1e6
    print(limit,round(min(rates)),round(median(rates)),round(max(rates)),round(tail,2))
    data.append((limit,points,median(rates),tail))
scale=max(max(points) for _,points,_,_ in data)
for j,(limit,points,rate,tail) in enumerate(data):
    y=174+135*j
    text(24,y-91,f'Limit {limit} keys     {rate:,.0f} keys/s incl. drain     pooled group p99 {tail:.2f} ms')
    for i,v in enumerate(points):
        h=v*76/scale
        color='#b75030' if i and i*128%limit==0 else '#0f7967'
        out.append(f'<rect x="{24+i*15}" y="{y-h:.2f}" width="12" height="{h:.2f}" fill="{color}"/>')
text(24,625,f'Common scale: 0 to {scale:.2f} ms • orange marks rotations • final drain excluded from bars')
src.with_suffix('.svg').write_text('\n'.join(out+['</g></svg>'])+'\n')
