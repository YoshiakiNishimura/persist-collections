"""Validate paired batch traces and plot end-to-end medians."""
import csv
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median

pipeline = '--pipeline' in sys.argv
plans = ['merged', 'planned', 'pipeline'] if pipeline else ['direct', 'ahead', 'merged', 'adaptive', 'planned']
path = Path(__file__).parent / ('measurements/ram455.csv' if pipeline else 'measurements/ram454.csv')
groups = defaultdict(list)
hashes = defaultdict(set)
with path.open() as src:
    for r in csv.DictReader(src):
        key = r['round'], r['layout']
        hashes[key].add(r['trace_sha256'])
        assert r['resident_before'] == r['oom_kill'] == '0'
        assert r['count'] == '4096' and r['batch_size'] == '32'
        groups[r['order'], r['plan'], key].append(r)
assert len(groups) == 24 * len(plans) and len(hashes) == 12
assert all(len(h) == 1 for h in hashes.values())
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="820" height="315" font-family="sans-serif" fill="#16324c">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="20" y="28" font-size="19">8192 lookups · median elapsed ms including preparation · 12 trials per bar</text>']
for j, order in enumerate(['cold', 'forward']):
    x = 20 + j * 400
    svg.append(f'<text x="{x}" y="65">{order}</text>')
    for i, plan in enumerate(plans):
        data = []
        for k in sorted(hashes):
            a, b = groups[order, plan, k]
            assert (a['pass'], b['pass']) == ('1', '2')
            assert a['wall_ns'] == b['wall_ns']
            assert a['issued'] == a['accepted']
            data.append([int(a['wall_ns']) / 1e6,
                         8192e9 / (int(a['read_ns']) + int(b['read_ns'])),
                         int(a['p99_ns']) / 1e6, int(b['p99_ns']) / 1e6,
                         int(a['advised_batches']), int(a['planned_pages']), int(a['issued']),
                         int(a['wall_ns']) < int(groups[order, 'merged', k][0]['wall_ns'])])
        wall = [r[0] for r in data]
        print(order, plan, *(round(median(c), 2) for c in list(zip(*data))[:-1]),
              round(min(wall)), round(max(wall)), sum(r[-1] for r in data))
        y = 95 + 43 * i
        w = median(wall) / 15
        color = '#037b72' if plan == plans[-1] else '#50769b'
        svg.append(f'<text x="{x}" y="{y}">{plan}</text><rect x="{x+80}" y="{y-16}" width="{w}" height="20" fill="{color}"/><text x="{x+88+w}" y="{y}">{median(wall):.0f}</text>')
path.with_suffix('.svg').write_text('\n'.join(svg + ['</svg>\n']))
