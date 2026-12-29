"""Median rates with observed range. Read volume is Linux process accounting."""
import csv
from pathlib import Path
from statistics import median
import sys

path = Path(sys.argv[1])
with path.open() as f:
    rows = list(csv.DictReader(f))
plans = ["pread", "mapped", "lmdb-random", "redb", "sqlite", "rocksdb"]
assert len(rows) == 2*len(plans)**2
assert all(int(r["max_events"]) > 0 and int(r["resident_before"]) == 0 and
           int(r["oom_kill"]) == 0 and int(r["io_bytes"]) > 0 for r in rows)
assert len({(r["cap_bytes"], r["count"]) for r in rows}) == 1
cap = int(rows[0]["cap_bytes"]) >> 20
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="900" height="514">',
       '<rect width="100%" height="100%" fill="#f8fafb"/>',
       '<g font-family="sans-serif" font-size="15" fill="#123047">']


def label(x, y, text):
    svg.append(f'<text x="{x}" y="{y}">{text}</text>')


def rate(r):
    return 1e9*int(r['count'])/int(r['read_ns'])


label(18, 28, f'{cap} MiB service limit · random 1 KiB reads · median and range over 6 runs')
label(160, 56, 'Lookups/s')
label(655, 56, 'p99 µs')
label(762, 56, 'Read MiB/pass')
scale = 400/max(map(rate, rows))
for i, plan in enumerate(plans):
    for phase in (1, 2):
        data = [r for r in rows if r['plan'] == plan and int(r['pass']) == phase]
        assert sorted(int(r['round']) for r in data) == list(range(1, 7))
        speeds = list(map(rate, data))
        lo, mid, hi = min(speeds), median(speeds), max(speeds)
        p99 = median(int(r['p99_ns']) for r in data)/1000
        io = median(int(r['io_bytes']) for r in data)/2**20
        y = 84 + i*66 + (phase-1)*23
        if phase == 1:
            label(18, y+11, plan)
        color = '#4878a3' if phase == 1 else '#008276'
        svg.append(f'<rect x="160" y="{y-13}" width="{scale*mid}" height="14" fill="{color}"/>')
        svg.append(f'<path d="M{160+scale*lo} {y-6} H{160+scale*hi}" stroke="#123047"/>')
        label(574, y, f'{mid:,.0f}')
        label(655, y, f'{p99:,.1f}')
        label(762, y, f'{io:,.1f}')
        print(plan, phase, *map(round, (lo, mid, hi)), round(p99, 1), round(io, 1))
label(18, 490, 'Blue = cold start · green = same key sequence again · reads from Linux process accounting')
path.with_suffix('.svg').write_text('\n'.join(svg + ['</g></svg>']))
