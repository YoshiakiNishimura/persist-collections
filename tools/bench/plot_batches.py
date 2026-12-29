"""Checked batch throughput, including hint costs; latency applies to a batch."""
import csv
from pathlib import Path
from statistics import median
import sys

path = Path(sys.argv[1])
with path.open() as f:
    rows = list(csv.DictReader(f))
plans = ['direct', 'ahead', 'adaptive']
colors = ['#577695', '#00776b', '#855491']
rounds = 6
if any(r['plan'] == 'rocksdb' for r in rows):
    plans.extend(['lmdb-random', 'redb', 'sqlite', 'rocksdb'])
    colors.extend(['#996337'] * 4)
    rounds = 7
assert len(rows) == 2 * rounds * len(plans)
assert {r['plan'] for r in rows} == set(plans)
assert all(int(r['max_events']) > 0 for r in rows)
assert len({(r['cap_bytes'], r['count'], r['batch_size'], r['window'], r['period']) for r in rows}) == 1
assert all(int(r['resident_before']) == int(r['oom_kill']) == 0 for r in rows)
for i in range(1, rounds+1):
    assert len({r['second_seed'] for r in rows if int(r['round']) == i}) == 1


def rate(r):
    return int(r['count']) * 1e9 / int(r['read_ns'])


scale = 350/max(map(rate, rows))
section = 45 + 36*len(plans)
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="880" height="{84+2*section}">',
       '<rect width="100%" height="100%" fill="#f8fafc"/>',
       '<g font-family="sans-serif" font-size="15" fill="#163452">']


def label(x, y, text):
    svg.append(f'<text x="{x}" y="{y}">{text}</text>')


label(20, 28, f"Ordered batches of {rows[0]['batch_size']} keys · {int(rows[0]['cap_bytes']) >> 20} MiB limit · medians and ranges")
label(153, 60, 'Lookups/s')
label(610, 60, 'Batch p99 ms')
label(751, 60, 'Read MiB')
for phase in (1, 2):
    y = 91 + section*(phase-1)
    label(20, y, 'Cold start' if phase == 1 else 'Changed keys')
    for plan, color in zip(plans, colors, strict=True):
        group = sorted((r for r in rows if int(r['pass']) == phase and r['plan'] == plan),
                       key=lambda r: int(r['round']))
        assert [int(r['round']) for r in group] == list(range(1, rounds+1))
        rates = list(map(rate, group))
        if plan == 'direct':
            base = rates
        ratios = [a/b for a, b in zip(rates, base)]
        p50, p99, volume = [median(int(r[k]) for r in group)/unit for k, unit in
                            [('p50_ns', 1e6), ('p99_ns', 1e6), ('io_bytes', 2**20)]]
        lo, mid, hi = min(rates), median(rates), max(rates)
        print(phase, plan, *map(round, (lo, mid, hi)), *(round(x, 3) for x in
              (p50, p99, volume, median(ratios))), sum(x > 1 for x in ratios))
        y += 36
        label(33, y, plan)
        svg.append(f'<rect x="153" y="{y-16}" width="{mid*scale}" height="18" fill="{color}"/>')
        svg.append(f'<path d="M{153+lo*scale} {y-7} H{153+hi*scale}" stroke="#1d3447"/>')
        label(520, y, f'{mid:,.0f}')
        label(610, y, f'{p99:.2f}')
        label(751, y, f'{volume:.1f}')
path.with_suffix('.svg').write_text('\n'.join(svg + ['</g></svg>']))
