"""Single registrations, excluding first 32 for steady-state metrics."""
import csv
from pathlib import Path
from statistics import median
from collections import defaultdict

base = Path('measurements/register511')
runs = defaultdict(list)
with base.with_suffix('.csv').open() as f:
    for row in csv.DictReader(f):
        ends = list(map(int, row['commit_ends_ns'].split()))
        setup = int(row['open_ns'])
        assert len(ends) == 544
        delays = sorted((b-a)/1000 for a,b in zip(ends[31:], ends[32:]))
        runs[row['engine']].append((512e9/(ends[-1]-ends[31]), median(delays),
                                    delays[506], setup/1e6, 544e9/(ends[-1]+setup)))
assert len(runs)==5 and all(len(v)==10 for v in runs.values())
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="850" height="330" font-family="sans-serif" fill="#173753"><rect width="100%" height="100%" fill="white"/>',
       '<text x="24" y="35" font-size="20">Single durable registrations/s · median and range of 10 runs</text>']
scale = 530/max(x[0] for vs in runs.values() for x in vs)
for i,(name,vs) in enumerate(runs.items()):
    rate = [v[0] for v in vs]
    m = median(rate)
    print(name,round(min(rate)),round(max(rate)),[round(median(a),1) for a in zip(*vs)])
    y = 83+i*53
    color = '#3575a1' if name!='sqlite' else '#00846b'
    svg.append(f'<text x="20" y="{y}">{name}</text><rect x="154" y="{y-18}" width="{scale*m}" height="24" fill="{color}"/><path d="M{154+scale*min(rate)} {y-6} H{154+scale*max(rate)}" stroke="#112738" stroke-width="2"/><text x="710" y="{y}">{m:,.0f}</text>')
svg.append('</svg>')
base.with_suffix('.svg').write_text('\n'.join(svg)+'\n')
