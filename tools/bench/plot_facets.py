"""Summarize paired exact-count + top-32 queries after the warmup."""
import csv
import sys
from statistics import median
from pathlib import Path

bounded = '--bounded' in sys.argv
path = Path(__file__).parent / ('measurements/facet458.csv' if bounded else 'measurements/facet457.csv')
plans = ['sqlite', 'limit', 'stream', 'compact'] if bounded else ['sqlite', 'concat', 'merge', 'stream']
with path.open() as src:
    rows = list(csv.DictReader(src))
assert len(rows) == 9*64*4
for i in range(0, len(rows), 4):
    group = rows[i:i+4]
    assert set(r['engine'] for r in group) == set(plans)
    assert len({(r['mode'], r['query'], r['round'], r['count']) for r in group}) == 1
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="800" height="420" font-family="sans-serif" fill="#142f44">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="20" y="30" font-size="20">Exact count and latest 32 · queries/s · warm · 256 per bar</text>']
bars = []
for mode in ['all', 'any']:
    for plan in plans:
        rounds = [[int(r['ns']) for r in rows if r['engine'] == plan and r['mode'] == mode
                   and int(r['round']) == j] for j in range(1, 9)]
        assert all(len(t) == 32 for t in rounds)
        ns = sorted(sum(rounds, []))
        rates = [32e9/sum(t) for t in rounds]
        rate = len(ns)*1e9/sum(ns)
        print(mode, plan, round(rate), round(min(rates)), round(max(rates)),
              round(median(ns)/1e3, 1), round(ns[253]/1e3, 1))
        bars.append((mode, plan, rate))
peak = max(x[2] for x in bars)
for i, (mode, plan, rate) in enumerate(bars):
    y = 70 + i*41 + 13*(i//4)
    w = 550 * rate / peak
    color = ['#536578', '#477eab', '#116599', '#007567'][i%4]
    svg.append(f'<text x="20" y="{y}">{mode} · {plan}</text><rect x="150" y="{y-17}" width="{w}" height="21" fill="{color}"/><text x="{158+w}" y="{y}">{rate:,.0f}</text>')
path.with_suffix('.svg').write_text('\n'.join(svg+['</svg>\n']))
