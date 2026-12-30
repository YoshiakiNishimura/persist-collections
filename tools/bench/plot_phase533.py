"""Reconstruct policy decisions from verified traces and compare both phase orders."""
import sys
import csv
import hashlib
import random
from collections import OrderedDict
from pathlib import Path
from statistics import median

variant = sys.argv[1:]
assert variant in ([], ['hint'], ['late'], ['compare'], ['access'])
access = variant == ['access']
compare = variant == ['compare']
base = Path('measurements/register536' if access else 'measurements/register535' if compare else 'measurements/register534-'+variant[0] if variant else 'measurements/register533')
count = 12288
weights = [(k+1)**(-0.7) for k in range(262144)]
plans = [('small', 'Bypass'), ('smallfifo', 'FIFO'), ('smallshadow', 'Shadow')]
if variant:
    plans = [('smallnever', 'Bypass'), ('smallalways', 'FIFO'), ('smallhint', variant[0].title())]
if compare:
    plans = [('smallnever', 'PC'), ('smallhint', 'PC hint'), ('sqlite', 'SQLite'),
             ('redb', 'redb'), ('rocksdb', 'RocksDB'), ('lmdb_random', 'LMDB NR')]
if access:
    plans = [('smallnever', 'Normal'), ('smallrandom', 'Random'), ('smallmapped', 'Mapped')]
height = 450+92*(len(plans)-3)
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="850" height="{height}" font-family="sans-serif" fill="#173753">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="20" y="28">Median requests/s by pass · each column scaled independently · 6 runs</text>']


def predict(ids):
    tags = OrderedDict()
    active = False
    n = hits = 0
    for pos, k in enumerate(ids, 1):
        if k % 16:
            continue
        n += 1
        if k in tags:
            hits += 1
        else:
            if len(tags) == 768:
                tags.popitem(last=False)
            tags[k] = None
        if n == 192:
            if hits != 96 and active != (hits > 96):
                active = not active
                yield pos
            n = hits = 0


for i, order in enumerate(['first', 'last']):
    with open(f'{base}-{order}.csv') as f:
        rows = list(csv.DictReader(f))
    data = {(int(r['seed']), r['plan'], int(r['pass'])): r for r in rows}
    assert len(data) == len(rows) == 36*len(plans)
    seeds = range(528, 534)
    for seed in seeds:
        rng = random.Random(seed)
        ids = rng.choices(range(len(weights)), weights, k=count*3)
        repeated = rng.choices(range(len(weights)), weights, k=count)*3
        ids = ids+repeated if i else repeated+ids
        digest = hashlib.sha256(''.join(f'{v}\n' for v in ids).encode()).hexdigest()
        assert all(r['digest'] == digest and int(r['oom_kill']) == 0
                   for (s, _, _), r in data.items() if s == seed)
        if not variant:
            print('Prediction', order, seed, list(predict(ids)))
    rates = []
    for plan, label in plans:
        if compare:
            assert {int(data[s, plan, 1]['position']) for s in seeds} == set(range(6))
        series = [[int(data[s, plan, p]['total_ns']) for p in range(1, 7)] for s in seeds]
        totals = [6*count*1e9/sum(ns) for ns in series]
        rates.append([median(count*1e9/t for t in col) for col in zip(*series)])
        mb = median(int(data[s, plan, 1]['io_bytes']) for s in seeds)/2**20
        latency = median(int(data[s, plan, 4]['p99_ns']) for s in seeds)/1000
        rss = median(int(data[s, plan, 1]['rss_kib']) for s in seeds)/1024 if compare or access else None
        extra = f'{rss:.1f}|' if compare or access else ''
        print(f'|{order}|{label}|' + ''.join(f'{v:,.0f}|' for v in rates[-1]) +
              f'{median(totals):,.0f} ({min(totals):,.0f}–{max(totals):,.0f})|{latency:.1f}|{mb:.1f}|{extra}')
    for p, col in enumerate(zip(*rates)):
        x, y = 100+124*p, 65+(198+46*(len(plans)-3))*i
        replay = (p < 3) != bool(i)
        name = 'Replay' if replay else 'Fresh'
        svg.append(f'<text x="{x}" y="{y}">{name} {p%3+1}</text>')
        for j, v in enumerate(col):
            line = y+40+46*j
            if not p:
                svg.append(f'<text x="15" y="{line}">{plans[j][1]}</text>')
            color = '#00846b' if j == (1 if compare else 2) else '#3970ac'
            svg.append(f'<text x="{x}" y="{line}">{v:,.0f}</text><rect x="{x}" y="{line+5}" width="{100*v/max(col)}" height="9" fill="{color}"/>')
svg.append('</svg>')
base.with_suffix('.svg').write_text('\n'.join(svg)+'\n')
