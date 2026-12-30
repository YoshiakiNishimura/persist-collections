"""Validate registration timings. Optional argument: separate strace -yy -T log."""
import csv
import re
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median

base = Path(__file__).parent / 'measurements'
if len(sys.argv) == 2:
    totals = defaultdict(lambda: [0, 0])
    with open(sys.argv[1]) as log:
        for line in log:
            if '/.tmp' not in line:
                continue
            op = line.split('(')[0]
            name = line.split('>')[0].split('/.tmp')[-1].partition('/')[2]
            name = re.sub(r'stage-anchor-.*', 'stage-anchor', name) or 'parent'
            result = int(line.split(' = ')[-1].split()[0])
            assert result >= 0
            row = totals[name, op]
            row[0] += 1
            row[1] += result
    with (base/'syscalls459.csv').open('w') as out:
        w = csv.writer(out, lineterminator='\n')
        w.writerow(['file', 'call', 'calls', 'bytes'])
        for key, v in sorted(totals.items()):
            w.writerow([*key, *v])
with (base/'register459.csv').open() as f:
    rows = list(csv.DictReader(f))
assert len(rows) == 1728
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="800" height="245" font-family="sans-serif" fill="#173851">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="20" y="32" font-size="19">One durable registration · 1 KiB body + request ID + 6 postings</text>',
       '<text x="20" y="66">Registrations/s · 6 rounds × 128 commits per strategy</text>']
for i, plan in enumerate(['sqlite', 'pc']):
    samples = []
    rates = []
    for j in range(6):
        run = [r for r in rows if r['engine'] == plan and int(r['round']) == j]
        assert [int(r['id']) for r in run] == list(range(144))
        samples.extend(run[16:])
        rates.append(128e9 / sum(int(r['commit_ns']) for r in run[16:]))
    ns = sorted(int(r['commit_ns']) for r in samples)
    rate = len(ns)*1e9 / sum(ns)
    print(plan, round(rate,2), round(min(rates)), round(max(rates)), median(ns)/1e6,
          ns[760]/1e6, median(int(r['read_ns']) for r in samples)/1e3)
    y = 121+66*i
    label = ['SQLite WAL FULL', 'PC COW'][i]
    color = ['#536578', '#007567'][i]
    w = rate*.82
    svg.append(f'<text x="20" y="{y}">{label}</text><rect x="174" y="{y-22}" width="{w}" height="30" fill="{color}"/><text x="{183+w}" y="{y}">{rate:.0f}</text>')
(base/'register459.svg').write_text('\n'.join(svg+['</svg>\n']))
