"""Summarize process setup plus cumulative point calls, in ms."""
import csv, sys
from pathlib import Path
from statistics import median, quantiles

schemas = sys.argv[1:]==["497"]
leaf = sys.argv[1:]==['493']
scratch = sys.argv[1:]==['499']
units = scratch or sys.argv[1:]==['498']
optimized = units or sys.argv[1:]==['496']
n = 8 if optimized else 6
name = 'register499' if scratch else 'register498' if units else 'register497' if schemas else 'register496' if optimized else 'register493' if leaf else 'register492'
base = Path(__file__).parent/'measurements'
with (base/(name+'.csv')).open() as f:
    rows = list(csv.DictReader(f))
assert len(rows)==2*n*n
for i in range(2*n):
    trace = [r for r in rows if int(r['trial'])==i]
    assert len(trace)==n and len({r['trace_sha256'] for r in trace})==1
plans = {'pc':'PC · positioned','mapped_point_branch':'PC · mmap','sqlite':'SQLite',
         'lmdb':'LMDB','redb':'redb','rocksdb':'RocksDB'}
if optimized:
    assert all(r['resident']=='0' for r in rows)
    plans = {'pc':'PC · original','point_branch':'PC · positioned',
             'mapped_point_branch':'PC · mmap','sqlite':'SQLite',
             'lmdb':'LMDB','lmdb_random':'LMDB · random','redb':'redb','rocksdb':'RocksDB'}
if units:
    plans = {'pc':'PC · original','sql_rowid_2':'SQLite · 8 KiB'}
    for key,label in [('pos','PC read'),('map','PC mmap')]:
        for factor in (1,2,4):
            plans[f'{key}_{factor}']=f'{label} · {4*factor} KiB'
if scratch:
    plans = {'pc':'PC · original','sql_rowid_2':'SQLite · 8 KiB',
             'pos_1':'Read · 4 KiB','pos_2':'Read · 8 KiB','wide_2':'Buffer · 8 KiB',
             'pos_4':'Read · 16 KiB','wide_4':'Buffer · 16 KiB','map_2':'Map · 8 KiB'}
if schemas:
    assert all(r['resident']=='0' for r in rows)
    plans = {'pc':'PC · original','point_branch':'PC · positioned',
             'sql_without_1':'No rowid · 4 KiB','sql_without_2':'No rowid · 8 KiB',
             'sql_rowid_1':'Rowid · 4 KiB','sql_rowid_2':'Rowid · 8 KiB'}
if leaf:
    with (base/'register492.csv').open() as f:
        previous = {r['trial']:r['trace_sha256'] for r in csv.DictReader(f)}
    assert all(previous[r['trial']]==r['trace_sha256'] and r['resident']=='0' for r in rows)
    for r in rows:
        r['engine'] = r['mode']+r['budget']
    plans = {mode+limit:label+' · '+size for mode,label in
             [('pc','All'),('point_branch','Branch'),('mapped_point_branch','Map')]
             for limit,size in [('0','default'),('4096','4 KiB')]}
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="990" height="408">',
       '<rect width="100%" height="100%" fill="#f7fafc"/><g font-family="sans-serif" fill="#162f45">',
       '<text x="18" y="34" font-size="22">Startup + random point reads · 256 MiB payload</text>',
       '<text x="18" y="62">Median ms over 12 processes per plan · independent scales · shorter is faster</text>']
if leaf:
    svg[-2] = svg[-2].replace('Startup + random point reads','Leaf budget + random I/O')
if optimized:
    svg[0] = svg[0].replace('408','502')
    svg[-1] = svg[-1].replace('12 processes','16 processes')
if schemas:
    svg[-2] = svg[-2].replace('Startup + random point reads','SQLite layout vs PC · cold reads')
if units:
    svg[-2] = svg[-2].replace('Startup + random point reads','Aligned leaf budgets vs SQLite')
if scratch:
    svg[-2] = svg[-2].replace('Aligned leaf budgets vs SQLite','Reusable aligned read buffers')
data = []
for i,(plan,label) in enumerate(plans.items()):
    sample = [r for r in rows if r['engine']==plan]
    assert sorted(int(r['position']) for r in sample)==sorted(list(range(n))*2)
    def col(k):
        return [int(r[k]) for r in sample]
    times = [[(int(r['open_ns'])+int(r[k]))/1e6 for r in sample]
             for k in ('first_ns','sum32_ns','sum1024_ns')]
    data.append(list(map(median,times)))
    print(plan,round(median(col('open_ns'))/1e6,3),*[round(n,3) for n in data[-1]],
          [round(n,2) for n in quantiles(times[-1],method='inclusive')],
          round(2*n*1024e9/sum(col('sum1024_ns'))),median(col('input_blocks'))/2048,median(col('major')))
    if optimized or schemas:
        print('  us p50/p99/p99.9, file/RSS MiB',
              [round(median(col(k))/1000,1) for k in ['p50_ns','p99_ns','p999_ns']],
              round(median(col('file_bytes'))/2**20,2),round(median(col('rss_kib'))/1024,2))
    svg.append(f'<text x="18" y="{132+i*47}">{label}</text>')
for j,title in enumerate(['1 key','32 keys','1,024 keys']):
    x = 174+270*j
    svg.append(f'<text x="{x}" y="98" font-weight="bold">{title}</text>')
    scale = 168/max(row[j] for row in data)
    for i,row in enumerate(data):
        y = 115+i*47
        color = '#007d73' if (i%2 if leaf else i<(3 if optimized else 2)) else '#527ba0'
        if units:
            color = ['#527ba0','#b75b39','#007d73','#007d73','#007d73','#505ba1','#505ba1','#505ba1'][i]
        if scratch and i>=2:
            color = '#007d73' if i in (4,6) else '#527ba0'
        svg.append(f'<rect x="{x}" y="{y}" width="{row[j]*scale}" height="22" fill="{color}"/>')
        svg.append(f'<text x="{x+row[j]*scale+6}" y="{y+17}">{row[j]:,.2f}</text>')
(base/(name+'.svg')).write_text('\n'.join(svg+['</g></svg>']))
