"""Reopen timing, stratified by replay order to separate first-open cost."""
import csv
import sys
from pathlib import Path
from statistics import median

base=Path(__file__).parent/'measurements'
groups=[]
overlap = sys.argv[1:] == ['--overlap']
inputs = (('single CPU','477'),('two CPUs','477two')) if overlap else (('one','476one'),('eight','476eight'))
legend = 'CPU affinity / exit / reopen order · blue = serial · green = overlap' if overlap else 'Records per commit / exit / reopen order · blue = baseline · green = buffered replay'
for width, suffix in inputs:
    with (base/f'register{suffix}.csv').open() as f:
        rows=list(csv.DictReader(f))
    assert len(rows)==120
    for mode in ('kill','close'):
        for t in range(30):
            pair=[r for r in rows if int(r['trial'])==t and r['mode']==mode]
            assert len({r['sha256'] for r in pair})==1
            assert {r['version'] for r in pair}=={'baseline','candidate'}
        for rank in ('0','1'):
            stats=[]
            for version in ('baseline','candidate'):
                times=[int(r['open34_ns'])/1e6 for r in rows if
                       (r['mode'],r['rank'],r['version'])==(mode,rank,version)]
                assert len(times)==15
                stats.append((median(times),min(times),max(times),15000/sum(times)))
            print(width,mode,rank,*(round(v,3) for stat in stats for v in stat))
            groups.append((width,mode,int(rank)+1,stats))
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="850" height="550" viewBox="0 0 850 550">',
     '<rect width="100%" height="100%" fill="#f7fafc"/>',
     '<g font-family="sans-serif" fill="#172e42"><text x="24" y="34" font-size="20">Median reopen + 34 reads (ms) · 15 observations per bar</text>',
     f'<text x="24" y="60" font-size="14">{legend}</text>']
for i,(width,mode,rank,stats) in enumerate(groups):
    y=100+57*i
    svg.append(f'<text x="24" y="{y+8}">{width} / {mode} / #{rank}</text>')
    for j,(ms,*_) in enumerate(stats):
        color=['#86acd0','#00ae98'][j]
        top=y-17+j*21
        w=ms*140
        svg.extend([f'<rect x="190" y="{top}" width="{w}" height="18" fill="{color}"/>',
                    f'<text x="{200+w}" y="{top+14}">{ms:.3f}</text>'])
(base/('register477.svg' if overlap else 'register476.svg')).write_text('\n'.join(svg+['</g></svg>']))
