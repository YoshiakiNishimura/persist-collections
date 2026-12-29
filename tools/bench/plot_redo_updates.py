"""Plot matched throughput ratios. Include the final checkpoint, exclude reopen."""
import csv
from pathlib import Path
from statistics import median
import sys

path = Path(sys.argv[1])
with path.open() as f:
    rows = list(csv.DictReader(f))
assert len(rows) == 96
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="840" height="342">',
       '<rect width="100%" height="100%" fill="#f6f9fb"/>',
       '<g font-family="sans-serif" font-size="15" fill="#123047">',
       '<text x="20" y="30">Redo / COW throughput including drain · 256 increments · 8 paired runs</text>']
pipeline = any(r['plan'] == 'pipeline-group' for r in rows)
plans = ['redo-group', 'pipeline-group'] if pipeline else ['cow-group', 'redo-group']
if pipeline:
    svg[-1] = svg[-1].replace('Redo / COW', 'Pipeline / Redo')
data = []
for mode in ['hot', 'split']:
    for n in ['1', '4', '8']:
        rates = []
        for plan in plans:
            group = [r for r in rows if (r['keys'], r['clients'], r['plan']) == (mode, n, plan)]
            assert [int(r['round']) for r in group] == list(range(1, 9))
            rate = [256e9/(int(r['wall_ns'])+int(r['drain_ns'])) for r in group]
            rates.append(rate)
            print(mode, n, plan, *map(round, [min(rate), median(rate), max(rate)]),
                  *(round(median(int(r[k]) for r in group)/1e6, 3)
                    for k in ['p50_ns', 'p99_ns', 'drain_ns', 'reopen_ns']),
                  round(median(256/int(r['groups']) for r in group), 2))
        ratios = [b/a for a, b in zip(*rates)]
        print('paired', round(median(ratios), 3), sum(r > 1 for r in ratios))
        data.append((mode, n, ratios))
scale = 575/max(1, max(max(rs) for _, _, rs in data))
svg.append(f'<path d="M{145+scale} 48 v250" stroke="#bd5728" stroke-dasharray="4 3"/>')
for j, (mode, n, ratios) in enumerate(data):
    y = 68+42*j
    svg.append(f'<text x="20" y="{y+5}">{mode} × {n}</text>')
    for i, r in enumerate(ratios):
        svg.append(f'<circle cx="{145+r*scale}" cy="{y+3*i-10}" r="3" fill="#5784ae"/>')
    x = 145+median(ratios)*scale
    svg.append(f'<path d="M{x} {y-14} v28" stroke="#007160" stroke-width="4"/>')
    svg.append(f'<text x="746" y="{y+5}">{median(ratios):.2f}×</text>')
svg.append('<text x="20" y="327">Orange = parity · blue = paired runs · green = median · higher is better</text></g></svg>')
path.with_suffix('.svg').write_text('\n'.join(svg))
