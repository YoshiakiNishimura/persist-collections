"""Report commit throughput with and without end-of-round checkpoint work."""
from pathlib import Path
from statistics import median
import csv

base = Path(__file__).parent / "measurements"
with (base/"register460.csv").open() as f:
    rows = list(csv.DictReader(f))
assert len(rows) == 2592
assert len({tuple(r['engine'] for r in rows if r['round'] == str(j) and r['id'] == '0')
            for j in range(6)}) == 6
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="825" height="335" font-family="sans-serif" fill="#173851">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="20" y="32" font-size="19">Registrations/s · 6 rounds × 144 individual commits</text>',
       '<text x="20" y="66" fill="#536578">Commit alone</text>',
       '<text x="205" y="66" fill="#007567">Commit + final checkpoint</text>']
rates = {}
for i, (plan, label) in enumerate([('pc', 'PC COW'), ('sqlite', 'SQLite WAL FULL'), ('redo', 'PC Redo')]):
    commits, cp, reads, per = [], [], [], []
    for j in range(6):
        run = [r for r in rows if r['engine'] == plan and int(r['round']) == j]
        assert [int(r['id']) for r in run] == list(range(144))
        times = [int(r['commit_ns']) for r in run]
        commits.extend(times)
        reads.extend(int(r['read_ns']) for r in run)
        cost, = {int(r['checkpoint_ns']) for r in run}
        cp.append(cost)
        per.append(144e9/(sum(times)+cost))
    rates[plan] = per
    raw = len(commits)*1e9/sum(commits)
    net = len(commits)*1e9/(sum(commits)+sum(cp))
    print(plan, round(raw), round(net), round(min(per)), round(max(per)),
          round(median(commits)/1e6, 3), round(sorted(commits)[855]/1e6, 3),
          round(sum(cp)/6e6, 3), round(median(reads)/1e3, 2))
    y = 122+80*i
    svg.append(f'<text x="20" y="{y}">{label}</text>')
    for j, (rate, color) in enumerate([(raw, '#536578'), (net, '#007567')]):
        h = y-26+26*j
        w = rate*.72
        svg.append(f'<rect x="174" y="{h}" width="{w}" height="21" fill="{color}"/><text x="{183+w}" y="{h+16}">{rate:.0f}</text>')
print("Redo faster than SQLite:", sum(x>y for x,y in zip(rates["redo"], rates["sqlite"])))
(base/'register460.svg').write_text('\n'.join(svg+['</svg>\n']))
