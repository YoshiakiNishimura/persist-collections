"""Compare paired hot/split runs with the same 256 increments."""
from collections import defaultdict
import csv
from pathlib import Path
from statistics import median

base = Path('measurements/register514')
runs = defaultdict(dict)
probes = []
with base.with_suffix('.csv').open() as f:
    for row in csv.DictReader(f):
        run = int(row['run'])
        key = row['plan'],row['keys']
        assert run not in runs[key]
        runs[key][run] = (256e9/int(row['wall_ns']), int(row['retries']),
                          int(row['p50_ns'])/1e6, int(row['p99_ns'])/1e6)
        if key[1]=='hot':
            probes.extend(int(row[k])/1e6 for k in ['before_ns','after_ns'])
assert len(runs)==14 and all(set(v)==set(range(7)) for v in runs.values())
print('probe ms',min(probes),median(probes),max(probes))
scale = 465/max(median(x[0] for x in v.values()) for v in runs.values())
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="860" height="540" font-family="sans-serif" fill="#173753"><rect width="100%" height="100%" fill="white"/>',
       '<text x="20" y="32" font-size="20">Durable increments/s · 4 writers · median of 7 runs</text>']
for i,(p,name) in enumerate([('pc','PC KeyRange'),('history','PC History'),('admission','PC History + gate'),
                            ('sqlite-wal','SQLite WAL'),('lmdb','LMDB'),('rocksdb','RocksDB'),('redb','redb')]):
    hot,split = runs[p,'hot'],runs[p,'split']
    ratio = median(hot[t][0]/split[t][0] for t in hot)
    y = 70+i*70
    svg.append(f'<text x="18" y="{y+12}">{name}</text>')
    for mode,v,color in [('split',split,'#3970ac'),('hot',hot,'#ad5e26')]:
        rate,retry,p50,p99=map(median,zip(*v.values()))
        rates = [a[0] for a in v.values()]
        print(f'|{name}|{mode}|{rate:.0f} ({min(rates):.0f}–{max(rates):.0f})|{retry}|{p50:.2f}|{p99:.2f}|')
        w = rate*scale
        svg.append(f'<text x="194" y="{y}">{mode}</text><rect x="250" y="{y-15}" width="{w}" height="18" fill="{color}"/><text x="{265+w}" y="{y}">{rate:,.0f}</text>')
        y+=26
    print('hot/split',p,round(ratio,3))
svg.append('</svg>')
base.with_suffix('.svg').write_text('\n'.join(svg)+'\n')
