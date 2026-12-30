"""Trial means after first lookup. Traces include process setup."""
import csv, sys
from pathlib import Path
from statistics import median,quantiles

base=Path(__file__).parent/'measurements'
five=sys.argv[1:]==['509']
learn=five or sys.argv[1:]==['508']
variable=learn or sys.argv[1:]==['507']
early=variable or sys.argv[1:]==['506']
padding=early or sys.argv[1:]==['505']
name='register508' if learn else 'register507' if variable else 'register506' if early else 'register505' if padding else 'register504'
if five:
    name='register509'
n=10 if five else 8 if padding else 9
with (base/(name+'.csv')).open() as f:
    rows=list(csv.DictReader(f))
with (base/(name+'-calls.csv')).open() as f:
    calls={r['plan']:int(r['calls']) for r in csv.DictReader(f)}
assert len(rows)==2*n*n
for trial in range(2*n):
    group=[r for r in rows if int(r['trial'])==trial]
    assert len(group)==n and len({r['trace'] for r in group})==1
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="960" height="570">',
     '<rect width="100%" height="100%" fill="#f7fafc"/><g font-family="sans-serif" fill="#162f45">',
     '<text x="24" y="36" font-size="23">Cold start · disjoint 32-row ranges</text>',
     '<text x="24" y="67">Median of 18 trial means · 128 scans after first lookup · lower is faster</text>']
plans=['buffer','mapped','win32','win128','win512','sqlite','redb','rocksdb','lmdb']
labels=['PC · buffer','PC · mmap','PC · 32 KiB','PC · 128 KiB','PC · 512 KiB','SQLite','redb','RocksDB','LMDB']
if padding:
    svg[-1]=svg[-1].replace('18 trial','16 trial')
    plans=['buffer','sqlite','win32','pad32','win128','pad128','win512','pad512']
    labels=['PC · buffer','SQLite','32 KiB','32 + hint','128 KiB','128 + hint','512 KiB','512 + hint']
if early:
    plans=['buffer','sqlite','pad32','new32','pad48','new48','pad64','new64']
    labels=['PC · buffer','SQLite','32 KiB','32 + early','48 KiB','48 + early','64 KiB','64 + early']
if variable:
    plans=['buffer','sqlite','new32','new48','new160','auto','low','high']
    labels=['PC · buffer','SQLite','32 KiB','48 KiB','160 KiB','Plan · 7 rows','Plan · 3 rows','Plan · 14 rows']
    svg[2]=svg[2].replace('32-row','8, 32 and 128-row')
    svg[3]=svg[3].replace('128 scans','129 scans')
if learn:
    plans=['buffer','sqlite','new48','new160','auto','low','global','regional']
    labels=['PC · buffer','SQLite','48 KiB','160 KiB','Plan · 7 rows','Plan · 3 rows','Global','Regional']
if five:
    plans=['buffer','global','regional','half','double','sqlite','redb','lmdb','lmdb_random','rocksdb']
    labels=['PC · buffer','PC · global','PC · regional','PC · half','PC · double','SQLite','redb','LMDB','LMDB · random','RocksDB']
    svg[0]=svg[0].replace('570','620')
    svg[3]=svg[3].replace('16 trial','20 trial')
scans=129 if variable else 128
data=[]
for i,label in enumerate(labels):
    plan=plans[i]
    sample=[r for r in rows if r['plan']==plan]
    assert sorted(int(r['position']) for r in sample)==sorted(list(range(n))*2)
    def col(k):
        return [int(r[k]) for r in sample]
    q=quantiles([t/(scans*1000) for t in col('total_ns')],method='inclusive')
    if five:
        order=sorted(t/(scans*1000) for t in col('total_ns'))
        print('median interval',round(order[5]),round(order[14]),end=' ')
    data.append([q[1],median(col('input_blocks'))/2048])
    print(plan,[round(x) for x in q],round(2*n*scans*1e9/sum(col('total_ns'))),
          *[round(median(col(k))/1000) for k in ('p50_ns','p95_ns','p99_ns')],
          round(data[-1][1],2),calls[plan])
    svg.append(f'<text x="24" y="{147+i*48}">{label}</text>')
for j,label in enumerate(['µs per range','Input MiB per process']):
    x=162+394*j
    svg.append(f'<text x="{x}" y="104" font-weight="bold">{label}</text>')
    scale=305/max(row[j] for row in data)
    for i,row in enumerate(data):
        w=scale*row[j]
        y=129+i*48
        color='#008576' if (plans[i].startswith('new' if early else 'pad') if padding else i<2) else '#527ba0'
        if variable:
            color='#008576' if i>=(6 if learn else 5) else '#527ba0'
        if five:
            color='#008576' if i<5 else '#527ba0'
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="24" fill="{color}"/>')
        svg.append(f'<text x="{x+w+6}" y="{y+18}">{row[j]:.1f}</text>')
(base/(name+'.svg')).write_text('\n'.join(svg+['</g></svg>']))
