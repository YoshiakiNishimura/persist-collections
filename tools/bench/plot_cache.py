"""Plot median throughput and check the paired two-reader benchmark."""
import csv
import sys
from pathlib import Path
from statistics import median

path = Path(sys.argv[1])
with path.open() as f:
    rows = list(csv.DictReader(f))
plans = ['serial','direct','bypass','local_fifo','local','fifo','shared','auto']
assert len(rows) == 3*32*len(plans)
svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1010 1000">',
       '<rect width="1010" height="1000" fill="#f6f8fc"/>',
       '<g font-family="sans-serif" font-size="15" fill="#162e44">',
       '<text x="28" y="32" font-size="20">Two readers • median M lookups/s • 32 runs • common scale</text>']
values = []
for workload in ['hot','wide','independent']:
    for plan in plans:
        group = [r for r in rows if r['workload']==workload and r['plan']==plan]
        assert sorted(int(r['run']) for r in group)==list(range(32))
        assert all(int(r['ops'])==16384 for r in group)
        rates = [int(r['ops'])*1000/int(r['ns']) for r in group]
        p99 = median(int(r['p99_ns']) for r in group)/1000
        hits = median(int(r['hits']) for r in group)
        print(f'|{workload}|{plan}|{median(rates):.2f} ({min(rates):.2f}–{max(rates):.2f})|{p99:.2f}|{hits:g}|')
        values.append((workload,plan,median(rates)))
peak = max(v for _,_,v in values)
for i,(w,p,v) in enumerate(values):
    y = 70+i*36+(i//8)*22
    width = 600*v/peak
    color = '#097965' if w=='hot' else '#3868a6'
    svg.append(f'<text x="28" y="{y}">{w} / {p}</text><rect x="260" y="{y-17}" width="{width:.1f}" height="22" fill="{color}"/><text x="{270+width:.1f}" y="{y}">{v:.2f}</text>')
path.with_suffix('.svg').write_text('\n'.join(svg+['</g></svg>'])+'\n')
