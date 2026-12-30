"""Per-trial warm point throughput, inclusive quartiles."""
import csv
from pathlib import Path
from statistics import median,quantiles

base=Path(__file__).parent/'measurements'
with (base/'register500.csv').open() as f:
    rows=list(csv.DictReader(f))
assert len(rows)==200
plans=['original','positioned','buffer','mapped','sqlite']
labels=['PC · original','PC · positioned','PC · buffer','PC · mmap','SQLite · rowid']
colors=['#586983','#527ba0','#008576','#7441a6','#b75b39']
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="970" height="515">',
     '<rect width="100%" height="100%" fill="#f7fafc"/><g font-family="sans-serif" fill="#162f45">',
     '<text x="24" y="36" font-size="23">Warm point reads · 32 MiB working set</text>',
     '<text x="24" y="65">Median million lookups/s · 10 processes per cell · higher is faster</text>']
print('read bytes, major',sum(int(r['read_bytes']) for r in rows),sum(int(r['major']) for r in rows))
values=[]
for shuffle in (0,50,90,100):
    group=[r for r in rows if int(r['shuffle'])==shuffle]
    for t in range(10):
        sample=[r for r in group if int(r['trial'])==t]
        assert sorted(r['plan'] for r in sample)==sorted(plans) and len({r['trace'] for r in sample})==1
    result=[]
    for plan in plans:
        sample=[r for r in group if r['plan']==plan]
        assert sorted(int(r['position']) for r in sample)==sorted(list(range(5))*2)
        rates=[32768e3/int(r['ns']) for r in sample]
        q=quantiles(rates,method='inclusive')
        result.append(q[1])
        print(shuffle,plan,*[round(x,3) for x in q],median(int(r['p99_ns']) for r in sample))
    values.append(result)
scale=128/max(map(max,values))
for i,label in enumerate(labels):
    svg.append(f'<text x="24" y="{154+i*76}">{label}</text>')
for j,group in enumerate(values):
    x=175+196*j
    svg.append(f'<text x="{x}" y="107" font-weight="bold">{[0,50,90,100][j]}% shuffled</text>')
    for i,value in enumerate(group):
        y=134+i*76
        w=scale*value
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="27" fill="{colors[i]}"/>')
        svg.append(f'<text x="{x+w+6}" y="{y+20}">{value:.2f}</text>')
(base/'register500.svg').write_text('\n'.join(svg+['</g></svg>']))
