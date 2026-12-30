"""Reconstruct a saturated writer with C FIFO slots, C divisible by group width."""
import csv
import statistics as st
from collections import defaultdict
from pathlib import Path

base = Path('measurements/register510')
runs = defaultdict(list)
with base.with_suffix('.csv').open() as f:
    for row in csv.DictReader(f):
        b = int(row['width'])
        end = [0] + list(map(int, row['commit_ends_ns'].split()))
        assert len(end) == 544//b+1
        for c in [1,4,8]:
            if c < b:
                continue
            # Each slot is resubmitted immediately when its previous group returns.
            times = sorted((end[g]-end[g-c//b])/1000 for g in range(32//b+1,len(end)) for _ in range(b))
            assert len(times) == 512
            runs[row['engine'], b, c].append((512e9/(end[-1]-end[32//b]), st.median(times),times[506]))
assert len(runs)==30 and all(len(v)==10 for v in runs.values())
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="850" height="520" font-family="sans-serif" fill="#173753"><rect width="100%" height="100%" fill="white"/>',
       '<text x="25" y="33" font-size="20">Durable registrations/s · median of 10 runs</text>']
peak = max(st.median(v[0] for v in vs) for vs in runs.values())
for i,e in enumerate(['pc','sqlite','lmdb','redb','rocksdb']):
    y = 70+i*90
    svg.append(f'<text x="24" y="{y+24}">{e}</text>')
    for j,b in enumerate([1,4,8]):
        rate = [v[0] for v in runs[e,b,b]]
        m = round(st.median(rate))
        print(e,b,round(min(rate)),m,round(max(rate)),[(c,*map(lambda a:round(st.median(a)),list(zip(*runs[e,b,c]))[1:])) for c in [1,4,8] if c>=b])
        w = round(m*535/peak)
        color = ['#7493ab','#3970ac','#00846b'][j]
        h = y+j*24
        svg.append(f'<text x="115" y="{h}">×{b}</text><rect x="155" y="{h-15}" width="{w}" height="18" fill="{color}"/><text x="{165+w}" y="{h}">{m:,}</text>')
svg.append('<text x="24" y="507">× = registrations per synchronous transaction · one writer · unique keys</text></svg>')
base.with_suffix('.svg').write_text('\n'.join(svg)+'\n')
