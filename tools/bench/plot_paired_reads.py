"""Cold-to-warm paired controller comparison."""
import csv
from pathlib import Path
from statistics import median,quantiles

base=Path(__file__).parent/'measurements'
with (base/'register501.csv').open() as f:
    rows=list(csv.DictReader(f))
assert len(rows)==108
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="940" height="390">',
     '<rect width="100%" height="100%" fill="#f7fafc"/><g font-family="sans-serif" fill="#162f45">',
     '<text x="24" y="36" font-size="23">Pinned access · repeated shuffled point lookups</text>',
     '<text x="24" y="66">Median ms for 32,768 keys · 12 trials · independent scales · shorter is faster</text>']
plans=['positioned','mapped','auto']
for i,plan in enumerate(plans):
    svg.append(f'<text x="24" y="{163+i*89}">{plan}</text>')
for phase,label in enumerate(['Cold','Warm 1','Warm 2']):
    x=150+260*phase
    svg.append(f'<text x="{x}" y="109" font-weight="bold">{label}</text>')
    values=[]
    for plan in plans:
        sample=[r for r in rows if int(r['phase'])==phase and r['plan']==plan]
        assert sorted(int(r['position']) for r in sample)==sorted(list(range(3))*4)
        ns=[int(r['ns']) for r in sample]
        values.append(median(ns)/1e6)
        print(phase,plan,[round(t/1e6,2) for t in quantiles(ns,method='inclusive')],
              round(12*32768e9/sum(ns)),*[median(int(r[k]) for r in sample)
              for k in ['mapped_batches','read_bytes','major']])
    for i,v in enumerate(values):
        w=165*v/max(values)
        y=143+i*89
        color=['#527ba0','#7441a6','#007d73'][i]
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="26" fill="{color}"/>')
        svg.append(f'<text x="{x+w+6}" y="{y+20}">{v:.2f}</text>')
(base/'register501.svg').write_text('\n'.join(svg+['</g></svg>']))
