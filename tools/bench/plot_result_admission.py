"""Run in tools/bench. Each panel has an independent throughput axis."""
import csv
from pathlib import Path
from statistics import median

base = Path('measurements/register531')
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
                                      ('smallsecond', 'Second touch')]):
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
