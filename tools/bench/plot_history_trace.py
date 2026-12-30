"""Compare checkpoint cycles after historical keys exceed the FIFO budget."""
import csv
import sys
import gzip
from collections import defaultdict
from pathlib import Path
from statistics import median

base = Path(__file__).parent / 'measurements'
branch = '--branch' in sys.argv
bounded = '--bound' in sys.argv
decode = '--decode' in sys.argv
eager = '--eager' in sys.argv
mapped = eager or '--mapped' in sys.argv
run = 472 if eager else 471 if mapped else 470 if decode else 469 if bounded else 468 if branch else 467
data = defaultdict(list)
with gzip.open(base/f'cycles{run}.csv.gz', 'rt') as src:
    for r in csv.DictReader(src):
        a = data[int(r['trial']), int(r['cycle']), r['engine'], r['operation']]
        assert int(r['index']) == len(a)
        a.append(int(r['ns']))
assert len(data) == 12*6*3*5 + (288 if eager else 84 if mapped else 0)
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="830" height="365" font-family="sans-serif" fill="#18364b">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="20" y="34" font-size="20">Historical lookup p99 (µs) · last two cycles · 1728 reads per bar</text>']
bars = []
for mode, name in enumerate(['Shifting window', 'Uniform history']):
    runs = [r for r in range(12) if (r+r//2)%2 == mode]
    for i, engine in enumerate(['sqlite','positioned','mapped'] if mapped else ['sqlite','owned','borrow'] if decode else ['sqlite', 'branch', 'bounded'] if bounded else ['sqlite', 'fifo', 'branch' if branch else 'clock']):
        rates, reads, old = [], [], []
        breakdown = defaultdict(int)
        for r in runs:
            write = query = 0
            for c in range(6):
                for op in ['old', 'recent', 'missing', 'checkpoint', 'commit']:
                    times = data[r,c,engine,op]
                    assert len(times) == (1 if op == 'checkpoint' else 144)
                    if c < 4:
                        continue
                    if op == ('missing' if bounded else 'old'):
                        old.extend(times)
                    if op in ('checkpoint','commit'):
                        write += sum(times)
                    else:
                        query += sum(times)
                        breakdown[op] += sum(times)
                if eager and engine != 'sqlite':
                    costs = ['map' if engine == 'mapped' else 'open', 'release']
                elif engine == 'mapped':
                    costs = ['map','release'] if c == 5 else ['map']
                else:
                    costs = []
                if c >= 4:
                    for op in costs:
                        cost, = data[r,c,engine,op]
                        query += cost
                        breakdown[op] += cost
            # Independently sum the measured cycles, including every auxiliary
            # cost exactly once. Never charge setup from the warmup cycles.
            expected = sum(sum(v) for (trial,cycle,arm,op), v in data.items()
                           if trial == r and cycle in (4,5) and arm == engine
                           and op not in ('commit','checkpoint'))
            assert query == expected
            rates.append(288e9/write)
            reads.append(query/2e6)
        old.sort()
        p99 = old[(99*len(old)-1)//100]/1000
        print(name, engine, round(median(rates)), round(median(old)/1000,3), p99,
              *(round(v,3) for v in (min(reads),median(reads),max(reads))))
        print("mean ms per cycle", {op:round(n/12e6,3) for op,n in breakdown.items()})
        bars.append((mode,name,i,p99))
peak = max(b[-1] for b in bars)
for mode,name,i,p99 in bars:
    y = 100 + 149*mode + 32*i
    if not i:
        svg.append(f'<text x="20" y="{y-30}" font-weight="bold">{name}</text>')
    color = ['#536578','#a85b28','#007567'][i]
    label = ['SQLite','PC FIFO','PC branch only' if branch else 'PC second chance'][i]
    if bounded:
        label = ['SQLite','PC branch only','PC + upper bound'][i]
    if decode:
        label = ['SQLite','PC owned','PC borrowed'][i]
    if mapped:
        label = ['SQLite','PC positioned','PC mapped'][i]
    w = p99*535/peak
    svg.append(f'<text x="20" y="{y}">{label}</text><rect x="182" y="{y-16}" width="{w}" height="20" fill="{color}"/><text x="{192+w}" y="{y}">{p99:.2f}</text>')
if bounded:
    svg[2] = svg[2].replace('Historical','Absent')
(base/f'cycles{run}.svg').write_text('\n'.join(svg+['</svg>\n']))
