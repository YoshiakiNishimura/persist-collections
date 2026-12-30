"""Summarize process setup plus cumulative point calls, in ms."""
import csv
from pathlib import Path
from statistics import median, quantiles

base = Path(__file__).parent/'measurements'
with (base/'register492.csv').open() as f:
    rows = list(csv.DictReader(f))
assert len(rows)==72
for i in range(12):
    trace = [r for r in rows if int(r['trial'])==i]
    assert len(trace)==6 and len({r['trace_sha256'] for r in trace})==1
plans = {'pc':'PC · positioned','mapped_point_branch':'PC · mmap','sqlite':'SQLite',
         'lmdb':'LMDB','redb':'redb','rocksdb':'RocksDB'}
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="990" height="408">',
       '<rect width="100%" height="100%" fill="#f7fafc"/><g font-family="sans-serif" fill="#162f45">',
       '<text x="18" y="34" font-size="22">Startup + random point reads · 256 MiB payload</text>',
       '<text x="18" y="62">Median ms over 12 processes per plan · independent scales · shorter is faster</text>']
data = []
for i,(plan,label) in enumerate(plans.items()):
    sample = [r for r in rows if r['engine']==plan]
    assert sorted(int(r['position']) for r in sample)==sorted(list(range(6))*2)
    def col(k):
        return [int(r[k]) for r in sample]
    times = [[(int(r['open_ns'])+int(r[k]))/1e6 for r in sample]
             for k in ('first_ns','sum32_ns','sum1024_ns')]
    data.append(list(map(median,times)))
    print(plan,round(median(col('open_ns'))/1e6,3),*[round(n,3) for n in data[-1]],
          [round(n,2) for n in quantiles(times[-1],method='inclusive')],
          round(12*1024e9/sum(col('sum1024_ns'))),median(col('input_blocks'))/2048,median(col('major')))
    svg.append(f'<text x="18" y="{132+i*47}">{label}</text>')
for j,title in enumerate(['1 key','32 keys','1,024 keys']):
    x = 174+270*j
    svg.append(f'<text x="{x}" y="98" font-weight="bold">{title}</text>')
    scale = 168/max(row[j] for row in data)
    for i,row in enumerate(data):
        y = 115+i*47
        color = '#007d73' if i<2 else '#527ba0'
        svg.append(f'<rect x="{x}" y="{y}" width="{row[j]*scale}" height="22" fill="{color}"/>')
        svg.append(f'<text x="{x+row[j]*scale+6}" y="{y+17}">{row[j]:,.2f}</text>')
(base/'register492.svg').write_text('\n'.join(svg+['</g></svg>']))
