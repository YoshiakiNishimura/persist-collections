"""Plot same-trace timing CSV. Bars show medians, lines show min to max."""
import csv
from pathlib import Path
from statistics import median
import sys

source = Path(sys.argv[1])
with source.open() as f:
    rows = list(csv.DictReader(f))
names = {'pc': 'persist COW', 'redb': 'redb', 'rocksdb': 'RocksDB',
         'sqlite': 'SQLite', 'lmdb': 'LMDB'}
if any(r['engine'] == 'budget' for r in rows):
    del names['pc']
    names['budget'] = 'COW (page)'
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1100" height="742" viewBox="0 0 1100 742">',
       '<rect width="1100" height="742" rx="16" fill="#f4f7fb"/>',
       '<g font-family="sans-serif" fill="#142d41">']

def label(x, y, s, size=14, weight=400):
    svg.append(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}">{s}</text>')

adjacent = 'mode' in rows[0] and 'commit99_ns' in rows[0]
cold = 'read_bytes' in rows[0]
label(36, 44, 'Durable upserts   /   adjacent absent vs existing keys' if adjacent else 'Random points   /   262,144 keys × 1 KiB' if cold else 'Durable ordered maps   /   100,000 integer pairs', 25, 700)
mixed = 'wall_ns' in rows[0]
scan = 'scan_ns' in rows[0]
label(36, 72, 'WSL ext4     •     2,048 lookups     •     5 runs     •     line = min to max' if cold else 'WSL ext4     •     single client     •     10 runs     •     lower is better     •     line = min to max' if scan else 'WSL ext4     •     single client     •     5 runs     •     elapsed ms, lower is better     •     line = min to max')
for j, (title, field, width) in enumerate([
    ('1,024 new keys  /  total ms', 'update_ns', 'insert'),
    ('1,024 overwrites  /  total ms', 'update_ns', 'overwrite'),
    ('New keys  /  p99 ms', 'commit99_ns', 'insert'),
    ('Overwrites  /  p99 ms', 'commit99_ns', 'overwrite')] if adjacent else [
    ('Cold  /  total ms', 'total_ns', 'cold'),
    ('Repeat  /  total ms', 'total_ns', 'repeat'),
    ('Cold  /  p99 µs', 'p99_ns', 'cold'),
    ('Cold  /  process read MiB', 'read_bytes', 'cold')] if cold else [
    ('1,024 cycles  /  total ms', 'wall_ns', '9'),
    ('Synchronous writes  /  total ms', 'write_ns', '9'),
    ('Open + close read views  /  total ms', 'view_ns', '9'),
    ('9,216 point reads  /  total ms', 'probe_ns', '9')] if mixed else [
    ('100 ranges of 1,000 rows  /  ms', 'scan_ns', '0'),
    ('Range p50  /  µs', 'p50_ns', '0'),
    ('Range p99  /  µs', 'p99_ns', '0'),
    ('Logical file sizes  /  MB', 'bytes', '0')] if scan else [
    ('Ordered load  /  100k rows', 'load_ns', '1'),
    ('Point lookups  /  10k keys', 'get_ns', '1'),
    ('1,024 updates  /  1 per commit', 'update_ns', '1'),
    ('1,024 updates  /  128 per commit', 'update_ns', '128')]):
    x = 25 + j % 2 * 535
    y = 98 + j // 2 * 300
    svg.append(f'<rect x="{x}" y="{y}" width="515" height="282" rx="12" fill="white"/>')
    label(x+18, y+32, title, 18, 700)
    data = {k: [int(r[field])/(2**20 if field=='read_bytes' else 1e3 if field in ('p50_ns','p99_ns') else 1e6) for r in rows if r['engine']==k and r['mode' if adjacent else 'pass' if cold else 'width']==width] for k in names}
    assert all(len(v)==(10 if scan else 5) for v in data.values())
    scale = 300/max(map(max, data.values()))
    for i, k in enumerate(sorted(names, key=lambda e: median(data[e]))):
        values = data[k]
        mid = median(values)
        cy = y+67+i*44
        label(x+18, cy+5, names[k])
        start = x+117
        color = '#10a78d' if k in ('pc', 'budget') else '#76a1cd'
        svg.append(f'<rect x="{start}" y="{cy-10}" width="{mid*scale}" height="20" fill="{color}" rx="3"/>')
        svg.append(f'<path d="M{start+min(values)*scale} {cy}H{start+max(values)*scale}" stroke="#142d41" stroke-width="2"/>')
        label(x+429, cy+5, f'{mid:,.2f}', 14, 600)
label(36, 722, '100,000 preloaded even keys. One commit per put. Fresh database per run. Reopen and verify all expected values.' if adjacent else 'Per-file Linux cache eviction before open. Host cache may remain warm. Every value verified.' if cold else 'Independent scales. One durable update then nine checked reads per cycle. All 100k keys checked on reopen.' if mixed else 'Independent scales. Warm scans, reusable output vector. All keys and values checked outside timing.' if scan else 'Independent scales. Load and lookup use the single-update runs. Clean reopen verifies all 100k keys outside timing.')
source.with_suffix('.svg').write_text('\n'.join(svg+['</g></svg>'])+'\n')
