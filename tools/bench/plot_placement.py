"""Space and time for OS-page-aware placement of synthetic 1KiB values."""
import csv, sys
from pathlib import Path
from statistics import median, quantiles

packing = sys.argv[1:]==['495']
name = 'register495' if packing else 'register494'
base = Path(__file__).parent/'measurements'
with (base/(name+'.csv')).open() as f:
    rows = list(csv.DictReader(f))
assert len(rows)==128
for trial in range(16):
    group = [r for r in rows if int(r['trial'])==trial]
    assert len(group)==8 and len({r['trace_sha256'] for r in group})==1
assert all(r['resident']=='0' and r['unit']=='4096' for r in rows)
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="960" height="410">',
       '<rect width="100%" height="100%" fill="#f7fafc"/><g font-family="sans-serif" fill="#162f45">',
       '<text x="18" y="34" font-size="22">Leaf placement · space and cold point read latency</text>',
       '<text x="18" y="62">256 MiB payload · 1,024 unique keys · median of 16 fresh readers per plan</text>']
data = []
policies = ['packed','16','8','full']
labels = ['Packed','Cap 1/16','Cap 1/8','Full']
if packing:
    policies = ['packed','full','predict-packed','predict-full']
    labels = ['Half · packed','Half · aligned','Fit · packed','Fit · aligned']
    svg[2] = svg[2].replace('Leaf placement','Split policy and placement')
    with (base/'register495-build.csv').open() as f:
        builds = list(csv.DictReader(f))
    assert len(builds)==32
    for policy in policies:
        sample = [r for r in builds if r['layout']==policy]
        assert sorted(int(r['position']) for r in sample)==sorted(list(range(4))*2)
        print(policy,'build ms, RSS MiB, output MiB',
              [round(median(int(r[k]) for r in sample)/scale,2)
               for k,scale in [('ns',1e6),('rss_kib',1024),('output_blocks',2048)]])
for i,(policy,label) in enumerate(zip(policies,labels)):
    result = []
    for mode in ('point_branch','mapped_point_branch'):
        sample = [r for r in rows if r['budget']==policy and r['mode']==mode]
        assert sorted(int(r['position']) for r in sample)==sorted(list(range(8))*2)
        def mid(k):
            return median(int(r[k]) for r in sample)
        times = [(int(r['open_ns'])+int(r['sum1024_ns']))/1e6 for r in sample]
        size = mid('file_bytes')/2**20
        result.append(median(times))
        print(policy,mode,round(size,2),mid('crossing'),
              [round(n,2) for n in quantiles(times,method='inclusive')],
              round(16*1024e9/sum(int(r['sum1024_ns']) for r in sample)),
              round(mid('input_blocks')/2048,2),mid('major'),round(mid('p99_ns')/1000))
    data.append([size,*result])
    svg.append(f'<text x="18" y="{152+i*66}">{label}</text>')
for j,title in enumerate(['Arena MiB','Positioned ms','mmap ms']):
    x = 145+270*j
    svg.append(f'<text x="{x}" y="105" font-weight="bold">{title}</text>')
    scale = 176/max(row[j] for row in data) if not j else 176/max(max(row[1:]) for row in data)
    for i,row in enumerate(data):
        y = 134+i*66
        color = '#007d73' if j else '#527ba0'
        svg.append(f'<rect x="{x}" y="{y}" width="{row[j]*scale}" height="23" fill="{color}"/>')
        svg.append(f'<text x="{x+row[j]*scale+6}" y="{y+17}">{row[j]:.2f}</text>')
(base/(name+'.svg')).write_text('\n'.join(svg+['</g></svg>']))
