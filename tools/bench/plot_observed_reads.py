"""Compare observed and caller-gated access across an unannounced shift."""
import csv
from pathlib import Path
from statistics import median,quantiles

base=Path(__file__).parent/'measurements'
with (base/'register502.csv').open() as f:
    rows=list(csv.DictReader(f))
assert len(rows)==160
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="1060" height="436">',
     '<rect width="100%" height="100%" fill="#f7fafc"/><g font-family="sans-serif" fill="#162f45">',
     '<text x="24" y="36" font-size="23">Switching to an unseen key window</text>',
     '<text x="24" y="66">Median ms per 32,768 lookups · 8 trials · independent scales · shorter is faster</text>']
plans=['positioned','mapped','auto','observed']
for i,plan in enumerate(['Positioned','Mapped','Caller hint','Observed']):
    svg.append(f'<text x="24" y="{163+i*76}">{plan}</text>')
for phase,label in enumerate(['A · first','A · repeat','A · repeat','B · first','B · repeat']):
    x=150+181*phase
    svg.append(f'<text x="{x}" y="109" font-weight="bold">{label}</text>')
    values=[]
    for plan in plans:
        sample=[r for r in rows if int(r['phase'])==phase and r['plan']==plan]
        assert sorted(int(r['position']) for r in sample)==sorted(list(range(4))*2)
        ns=[int(r['ns']) for r in sample]
        values.append(median(ns)/1e6)
        print(phase,plan,[round(t/1e6,2) for t in quantiles(ns,method='inclusive')],
              round(8*32768e9/sum(ns)),*[median(int(r[k]) for r in sample)
              for k in ['mapped_batches','warm_predictions','read_bytes','major']])
    for i,v in enumerate(values):
        w=100*v/max(values)
        y=143+i*76
        color=['#527ba0','#7441a6','#ac5932','#007d73'][i]
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="26" fill="{color}"/>')
        svg.append(f'<text x="{x+w+5}" y="{y+20}">{v:.2f}</text>')
(base/'register502.svg').write_text('\n'.join(svg+['</g></svg>']))
