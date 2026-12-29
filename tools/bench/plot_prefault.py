"""Summarize per-process latency quantiles, never pool runs."""
import csv
import sys
from statistics import median
from pathlib import Path
from itertools import groupby

def q(xs, p=990):
    return sorted(xs)[(len(xs)*p-1)//1000]/1000

runs = {}
with open(sys.argv[1]) as f:
    for key, rows in groupby(csv.DictReader(f), lambda r:(int(r['width']),r['policy'],int(r['round']))):
        rows=list(rows)
        assert len(rows)==128 and key not in runs
        ns=int(rows[0]['setup_ns'])+int(rows[0]['drain_ns'])
        writes, rotations, points, early=[],[],[],[]
        for r in rows:
            writes.append(int(r['write_ns']))
            ns+=writes[-1]+int(r['batch_ns'])
            batch=list(map(int,r['points_ns'].split()))
            points.extend(batch)
            if int(r['epoch']) and int(r['age'])==1:
                rotations.append(writes[-1])
            if int(r['epoch'])>=2 and int(r['age'])<=4:
                early.extend(batch[1:])
        assert len(rotations)==3
        runs[key]=(128*(key[0]+1)*1e9/ns,q(writes),median(rotations)/1000,
                   q(points),q(points,999),q(early),int(rows[0]['minor']),int(rows[0]['major']))
assert len(runs)==144
print('|読取数 / 方式|ops/s 中央 [最小–最大]|対lazy勝数|書込p99|切替時書込中央値|検索p99|検索p99.9|切替直後p99|minor / major|')
print('|---|'+'---:|'*8)
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="720" height="290" font-family="sans-serif" fill="#193449">',
     '<rect width="100%" height="100%" fill="white"/>',
     '<text x="16" y="26">Point p99 (µs) · median of 24 runs · lower is better</text>']
scale=470/max(t[3] for t in runs.values())
y=60
for w in (19,99):
    base=[runs[w,'lazy',i][0] for i in range(1,25)]
    for mode,color in zip(('lazy','inline','worker'),('#687895','#128473','#3367ac')):
        trials=[runs[w,mode,i] for i in range(1,25)]
        rates=[t[0] for t in trials]
        wins=sum(a>b for a,b in zip(rates,base)) if mode!='lazy' else '—'
        rate,write,rot,p,tail,first,minor,major=map(median,zip(*trials))
        print(f'|{w} / {mode}|{rate:,.0f} [{min(rates):,.0f}–{max(rates):,.0f}]|{wins}|{write:.1f}|{rot:.1f}|{p:.2f}|{tail:.2f}|{first:.2f}|{minor:g} / {major:g}|')
        svg.append(f'<text x="16" y="{y}">{w} / {mode}</text><rect x="145" y="{y-15}" width="{scale*p}" height="18" fill="{color}"/><text x="{155+scale*p}" y="{y}">{p:.2f}</text>')
        y+=36
    y+=10
Path(sys.argv[2]).write_text('\n'.join(svg+['</svg>\n']))
