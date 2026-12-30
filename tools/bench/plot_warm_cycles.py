"""Include the cost of replaying prior reads after each checkpoint."""
import sys
import csv
import gzip
from collections import defaultdict
from pathlib import Path
from statistics import median

clock = '--clock' in sys.argv
retained = clock or '--retained' in sys.argv
sparse = '--sparse' in sys.argv
run = 466 if clock else 465 if retained else 464 if sparse else 463
third = 'clock' if clock else 'retained' if retained else 'warm'
base = Path(__file__).parent / 'measurements'
groups = defaultdict(list)
with gzip.open(base/f'cycles{run}.csv.gz','rt') as f:
    for r in csv.DictReader(f):
        t, c = int(r['trial']), int(r['cycle'])
        a = groups[r['engine'], t, c, r['operation']]
        assert int(r['index']) == ((32 if sparse else (288 if c else 0)) if r['operation']=='warm' else len(a))
        a.append(int(r['ns']))
assert len(groups)==36*(15 if retained else 16)
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="840" height="374" font-family="sans-serif" fill="#133952">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="20" y="33" font-size="20">Lookup p99 (µs) · all six cycles including the first checkpoint</text>']
measures = []
for j, engine in enumerate(['sqlite','fifo' if clock else 'cached',third]):
    by_op = defaultdict(list)
    per_trial = []
    for t in range(6):
        total=0
        for c in range(6):
            ops = ['commit','checkpoint','old','recent','missing']
            if engine == 'warm':
                ops.append('warm')
            for op in ops:
                a = groups[engine,t,c,op]
                assert len(a)==(1 if op in ['checkpoint','warm'] else 144)
                by_op[op].extend(a)
                if op not in ['commit','checkpoint']:
                    total+=sum(a)
        per_trial.append(total/6e6)
    cost = sum(per_trial)/6
    print(engine, 'read ms/cycle incl warm', round(cost,3),round(min(per_trial),3),round(max(per_trial),3),
          'warm ms',round(sum(by_op['warm'])/36e6,3))
    for i,op in enumerate(['old','recent','missing']):
        a=sorted(by_op[op])
        p99=a[(99*len(a)-1)//100]/1000
        print(op, round(median(a)/1000,3), p99)
        measures.append((i,j,p99))
    print('commits/s including checkpoint and warm',round(5184e9/sum(sum(by_op[k]) for k in ['commit','checkpoint','warm'])))
peak=max(x[2] for x in measures)
for i,j,v in measures:
    color=['#536578','#276c9f','#007567'][j]
    if not i:
        label=['SQLite','PC FIFO' if clock else 'PC cached','PC second chance' if clock else 'PC FIFO bodies' if retained else 'PC sampled keys' if sparse else 'PC prior-key warmup'][j]
        svg.append(f'<text x="{20+j*210}" y="71" fill="{color}">{label}</text>')
    y=110+92*i+23*j
    if not j:
        label=['Old','Recent','Absent'][i]
        svg.append(f'<text x="20" y="{y+21}">{label}</text>')
    w=v*610/peak
    svg.append(f'<rect x="116" y="{y-14}" width="{w}" height="17" fill="{color}"/><text x="{125+w}" y="{y}">{v:.2f}</text>')
(base/f'cycles{run}.svg').write_text('\n'.join(svg+['</svg>\n']))
