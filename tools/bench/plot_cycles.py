"""Paired repeated registration / checkpoint / base read experiments."""
from collections import defaultdict
import csv
import gzip
from pathlib import Path
from statistics import median

base = Path(__file__).parent / 'measurements'
for run, trials, engines in [(461,4,['sqlite','redo']), (462,6,['sqlite','redo','cached'])]:
    data = defaultdict(list)
    with gzip.open(base/f'cycles{run}.csv.gz', 'rt') as f:
        for r in csv.DictReader(f):
            group = data[r['engine'],int(r['trial']),int(r['cycle']),r['operation']]
            assert int(r['index']) == len(group)
            group.append(int(r['ns']))
    assert len(data) == len(engines)*trials*6*5
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="860" height="328" font-family="sans-serif" fill="#19334b">',
           '<rect width="100%" height="100%" fill="white"/>',
           '<text x="20" y="35" font-size="20">After checkpoint · median lookup time (µs) · lower is better</text>']
    for j,e in enumerate(engines):
        ops = ['commit','checkpoint','old','recent','missing']
        samples = {op: [] for op in ops}
        times = []
        for t in range(trials):
            elapsed = 0
            for c in range(6):
                for op in ops:
                    a = data[e,t,c,op]
                    assert len(a) == (1 if op=='checkpoint' else 144)
                    samples[op].extend(a)
                    if op in ops[:2]:
                        elapsed += sum(a)
            times.append(elapsed)
        rates = [864e9/x for x in times]
        print(run,e,round(trials*864e9/sum(times)),round(min(rates)),round(max(rates)))
        label = ['SQLite','PC disabled','PC cached'][j]
        color = ['#536578','#b3612e','#007567'][j]
        svg.append(f'<text x="{20+180*j}" y="72" fill="{color}">{label}</text>')
        for i,op in enumerate(ops):
            a = sorted(samples[op])
            m = median(a)/1000
            print(op, round(m,2),round(a[(99*len(a)-1)//100]/1000,2))
            if i<2:
                continue
            y = 110 + (i-2)*76+j*21
            if not j:
                svg.append(f'<text x="20" y="{y+15}">{op}</text>')
            svg.append(f'<rect x="108" y="{y-14}" width="{m*40}" height="16" fill="{color}"/><text x="{116+m*40}" y="{y}">{m:.2f}</text>')
    (base/f'cycles{run}.svg').write_text('\n'.join(svg+['</svg>\n']))
