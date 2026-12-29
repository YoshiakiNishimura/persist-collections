"""Render paired scaling panels and print median latency/retry diagnostics."""
import csv
import sys
from pathlib import Path
from statistics import median

path = Path(sys.argv[1])
with path.open() as f:
    rows = list(csv.DictReader(f))
names = dict(pc="COW refresh", latest="COW latest", history="History", group="COW grouped",
             redb="redb", sqlite="SQLite", lmdb="LMDB", rocksdb="RocksDB")
assert len(rows) == 384
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1040" height="700">',
       '<rect width="100%" height="100%" fill="#fafafa"/>',
       '<g font-family="sans-serif" font-size="13" fill="#123047">']


def label(x, y, s):
    svg.append(f'<text x="{x}" y="{y}">{s}</text>')


label(20, 24, '256 durable increments / run   |   median commits/s, range over 8 runs   |   higher is better')
scale = 325 / max(256e9 / int(r['wall_ns']) for r in rows)
for col, mode in enumerate(['hot', 'split']):
    x = 20 + col * 515
    label(x, 50, 'One shared key' if not col else 'One key per client (same small tree)')
    for section, n in enumerate(['1', '4', '8']):
        y = 76 + section * 207
        label(x, y, n + ' client(s)')
        for plan, name in names.items():
            group = [r for r in rows if (r['plan'], r['clients'], r['keys']) == (plan, n, mode)]
            assert sorted(int(r['round']) for r in group) == list(range(1, 9))
            rates = [256e9 / int(r['wall_ns']) for r in group]
            y += 22
            label(x, y, name)
            a = x + 102
            color = '#008278' if plan in ('latest', 'group') else '#698cb2'
            svg.append(f'<rect x="{a}" y="{y-12}" width="{median(rates)*scale}" height="12" fill="{color}"/>')
            svg.append(f'<path d="M{a+min(rates)*scale} {y-6} H{a+max(rates)*scale}" stroke="#123047"/>')
            label(x+438, y, round(median(rates)))
            print(mode, n, plan, *map(round, [min(rates), median(rates), max(rates)]),
                  round(median(int(r['p99_ns']) for r in group)/1e6, 2),
                  median(int(r['retries']) for r in group),
                  median(int(r['generations'] or 0) for r in group))
path.with_suffix('.svg').write_text('\n'.join(svg + ['</g></svg>']))
