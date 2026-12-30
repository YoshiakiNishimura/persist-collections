"""Validate five-engine runs and compare paired 32-key batches."""
import csv
from pathlib import Path
from statistics import median

path = Path(__file__).parent / 'measurements/ram456.csv'
rows = {}
with path.open() as f:
    for r in csv.DictReader(f):
        assert int(r['count']) == 4096 and int(r['batch_size']) == 32
        assert r['resident_before'] == r['oom_kill'] == '0'
        assert int(r['cap_bytes']) == 256 * 2**20
        rows[r['plan'], int(r['round']), int(r['pass'])] = r
assert len(rows) == 196
plans = ['sqlite', 'redb', 'rocksdb', 'lmdb-random', 'direct', 'ahead', 'adaptive']
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="830" height="515" fill="#19334b" font-family="sans-serif">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="20" y="30" font-size="20">8192 random reads · median queries/s · 7 runs</text>',
       '<text x="20" y="57" fill="#396496">Input order</text><text x="150" y="57" fill="#007969">Sorted + restored</text>']
bars = []
for i, base in enumerate(plans):
    for j, suffix in enumerate(['', '-sorted']):
        name = base + suffix
        samples = []
        for k in range(1, 8):
            a, b = (rows[name, k, p] for p in (1, 2))
            for col in ['second_seed', 'unique_first', 'unique_second', 'shared_keys']:
                assert a[col] == b[col] == rows['direct', k, 1][col]
            assert a['db_bytes'] == b['db_bytes']
            if base != 'rocksdb':
                assert a['db_bytes'] == rows[base, k, 1]['db_bytes']
            ns = int(a['read_ns']) + int(b['read_ns'])
            samples.append([8192e9 / ns, ns / 1e6, int(a['p99_ns'])/1e6,
                            int(b['p99_ns'])/1e6, (int(a['io_bytes'])+int(b['io_bytes']))/2**20])
        rates = [x[0] for x in samples]
        if not j:
            reference = rates
        print(name, *(round(median(x), 2) for x in zip(*samples)),
              round(min(rates)), round(max(rates)), sum(x > y for x, y in zip(rates, reference)))
        bars.append((i, j, median(rates)))
peak = max(rate for _, _, rate in bars)
for i, j, rate in bars:
    y = 88 + 61*i + j*21
    w = rate / peak * 560
    color = ['#396496', '#007969'][j]
    if not j:
        label = plans[i] if i < 4 else 'PC ' + plans[i]
        svg.append(f'<text x="20" y="{y+12}">{label}</text>')
    svg.append(f'<rect x="158" y="{y-14}" width="{w}" height="17" fill="{color}"/><text x="{166+w}" y="{y}">{rate:,.0f}</text>')
path.with_suffix('.svg').write_text('\n'.join(svg + ['</svg>\n']))
