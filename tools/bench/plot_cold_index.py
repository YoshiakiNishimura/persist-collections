"""Build and read phase summaries. Quartiles use inclusive interpolation."""
import csv
from pathlib import Path
from statistics import median,quantiles

base=Path(__file__).parent/'measurements'
with (base/'register490.csv').open() as f:
    rows=list(csv.DictReader(f))
assert len(rows)==54
assert all(int(r['resident_before'])==0 for r in rows)
for trial in range(18):
    sample=[r for r in rows if int(r['trial'])==trial]
    assert len({r['trace_sha256'] for r in sample})==1
    assert sorted(r['pattern'] for r in sample)==['normal','random','sequential']
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="900" height="465" viewBox="0 0 900 465">',
     '<rect width="100%" height="100%" fill="#f7fafc"/>',
     '<g font-family="sans-serif" fill="#172e42"><text x="26" y="38" font-size="21">Cold leaf index build · 256 MiB of values</text>',
     '<text x="26" y="66" font-size="15">Median milliseconds · 18 fresh readers per policy · all switch to random for queries</text>']
arms=['random','normal','sequential']
results=[]
for arm in arms:
    samples=[r for r in rows if r['pattern']==arm]
    assert [sum(int(r['position'])==p for r in samples) for p in range(3)]==[6]*3
    def col(key):
        return [int(r[key]) for r in samples]
    elapsed=[n/1e6 for n in col('build_ns')]
    q1,m,q3=quantiles(elapsed,n=4,method='inclusive')
    results.append((arm,m))
    print(arm, 'ms',*[round(x,3) for x in (min(elapsed),q1,m,q3,max(elapsed))],
          'build major/minor',median(col('build_major')),median(col('build_minor')),
          'bytes',median(col('build_read_bytes')),'query major/read',sum(col('query_major')),sum(col('query_read_bytes')),
          'calls/s',round(18*8192e9/sum(col('timed_ns'))),
          'verified phase ms',round(median(col('query_phase_ns'))/1e6,2))
for i,(title,arms) in enumerate([('All policies',results),('Detail · normal and sequential',results[1:])]):
    scale=540/max(ms for arm,ms in arms)
    y=112+i*194
    svg.append(f'<text x="26" y="{y}" font-weight="bold">{title}</text>')
    for j,(arm,ms) in enumerate(arms):
        top=y+18+j*44
        w=ms*scale
        color={'random':'#b75b39','normal':'#527da8','sequential':'#008675'}[arm]
        svg.extend([f'<text x="26" y="{top+19}">{arm}</text>',
                    f'<rect x="165" y="{top}" width="{w}" height="26" fill="{color}"/>',
                    f'<text x="{180+w}" y="{top+19}">{ms:,.2f} ms</text>'])
(base/'register490.svg').write_text('\n'.join(svg+['</g></svg>']))
