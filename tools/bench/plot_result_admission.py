"""Run in tools/bench. Each panel has an independent throughput axis."""
import csv
import sys
from pathlib import Path
from statistics import median

shadow = sys.argv[1:] == ['532']
base = Path('measurements/register532' if shadow else 'measurements/register531')
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="880" height="240" font-family="sans-serif" fill="#173753">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="20" y="30">Pass 3 · median requests/s · 6 runs · independent scales</text>']
for i, suffix in enumerate(['', '-replay']):
    with open(f'{base}{suffix}.csv') as f:
        data = list(csv.DictReader(f))
    assert len(data) == 54 and all(int(r['oom_kill']) == 0 for r in data)
    assert all(len({r['digest'] for r in data if int(r['seed']) == s}) == 1
               for s in range(528, 534))
    title = ['Independent', 'Exact replay'][i]
    x = 145 + 360*i
    svg.append(f'<text x="{x}" y="70">{title}</text>')
    rates = []
    for j, (plan, name) in enumerate([('small', 'Bypass'), ('smallfifo', 'FIFO'),
                                      ('smallshadow', 'Shadow FIFO') if shadow else ('smallsecond', 'Second touch')]):
        passes = []
        for p in '123':
            rows = [r for r in data if r['plan'] == plan and r['pass'] == p]
            assert len(rows) == len({r['seed'] for r in rows}) == 6
            speeds = [12288e9/int(r['total_ns']) for r in rows]
            passes.append(median(speeds))
        rates.append(passes[-1])
        p99 = median(int(r['p99_ns']) for r in rows)/1000
        mib = median(int(r['io_bytes']) for r in rows)/2**20
        print(f'|{title}|{name}|{passes[0]:,.0f}|{passes[1]:,.0f}|{passes[2]:,.0f} ({min(speeds):,.0f}–{max(speeds):,.0f})|{p99:.2f}|{mib:.1f}|')
        if not i:
            svg.append(f'<text x="16" y="{110+48*j}">{name}</text>')
    for j, rate in enumerate(rates):
        w = 245*rate/max(rates)
        y = 110+48*j
        svg.append(f'<rect x="{x}" y="{y-16}" width="{w}" height="20" fill="#007768"/><text x="{x+w+5}" y="{y}">{rate:,.0f}</text>')
svg.append('</svg>')
base.with_suffix('.svg').write_text('\n'.join(svg)+'\n')

if shadow:
    import hashlib
    import random
    from collections import OrderedDict

    weights = [(k+1)**(-0.7) for k in range(262144)]
    for suffix in ['', '-replay']:
        with open(f'{base}{suffix}.csv') as f:
            digests = {int(r['seed']): r['digest'] for r in csv.DictReader(f)}
        for seed, digest in sorted(digests.items()):
            ids = random.Random(seed).choices(range(len(weights)), weights,
                                              k=12288 if suffix else 36864)
            assert hashlib.sha256(''.join(f'{k}\n' for k in ids).encode()).hexdigest() == digest
            tags = OrderedDict()
            active = False
            switches = []
            n = hits = 0
            for pos, k in enumerate(ids * (3 if suffix else 1), 1):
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
                        switches.append(pos)
                    n = hits = 0
            print('Predicted switches', suffix, seed, switches)
