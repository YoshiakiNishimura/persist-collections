import csv
import sys
from collections import defaultdict
from statistics import median
from pathlib import Path

five = sys.argv[1:] == ['513']
base = Path('measurements/register513' if five else 'measurements/register512')
runs = defaultdict(list)
with base.with_suffix('.csv').open() as f:
    for row in csv.DictReader(f):
        times = list(map(int,row['client_times_ns'].split()))
        start, end = times[::2], times[1::2]
        delay = sorted((z-a)/1000 for a,z in zip(start,end))
        assert len(delay)==512
        runs[int(row['clients']),int(row['limit']),row['engine']].append(
            (512e9/(max(end)-min(start)),median(delay),delay[506],512/len(row['groups'])))
reps = 10 if five else 6
assert len(runs)==(25 if five else 15) and all(len(v)==reps for v in runs.values())
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="830" height="550" font-family="sans-serif" fill="#173753"><rect width="100%" height="100%" fill="white"/>',
       '<text x="20" y="32" font-size="20">Registrations/s · clients / maximum group · 6 runs</text>']
if five:
    svg[0] = svg[0].replace('550','860')
    svg[1] = svg[1].replace('6 runs','10 runs')
scale = 460/max(median(a[0] for a in v) for v in runs.values())
for i,(key,v) in enumerate(sorted(runs.items())):
    rate = [a[0] for a in v]
    print(*key,round(min(rate)),round(max(rate)),*[round(median(a),2) for a in zip(*v)])
    c,b,e = key
    color = dict(append='#8493aa',primed='#00846b',sqlite='#3970ac',redb='#ad5e26',lmdb='#736c9b',rocksdb='#587282')[e]
    y = 67+i*31
    w = median(rate)*scale
    svg.append(f'<text x="20" y="{y}">{c} / {b}   {e}</text><rect x="180" y="{y-15}" width="{w}" height="18" fill="{color}"/><text x="{195+w}" y="{y}">{median(rate):,.0f}</text>')
svg.append('</svg>')
base.with_suffix('.svg').write_text('\n'.join(svg)+'\n')
