"""GC notification timing, with per-release delays measured in update ticks."""
from collections import defaultdict
import csv
import sys
from pathlib import Path
from statistics import median

interval = sys.argv[1:] == ['522']
base = Path('measurements/register522' if interval else 'measurements/register520')
runs = defaultdict(list)
with base.with_suffix('.csv').open() as src:
    for row in csv.DictReader(src):
        runs[row['pattern'],row['plan'],int(row['seed'])].append(row)
assert len(runs)==60
summary = {}
for key,rows in runs.items():
    assert [int(r['update']) for r in rows]==list(range(1,257))
    delays = sorted(int(r['step_ns'])/1e6 for r in rows)
    released = [i for i,r in enumerate(rows) if r['release']=='1']
    assert len(released)==12
    swept = [i for i,r in enumerate(rows) if r['swept']=='true']
    # Count the first terminal collection as the next tick if no in-run sweep follows.
    skips = [next(j-i for j in swept+[256] if j>=i) for i in released]
    assert max(skips)<=16
    debt = [int(r['debt']) for r in rows]
    if key[1]=='interval':
        maximum = 16 if key[0]=='regular' else 24
        assert max(debt)<=maximum
        assert max(skips)<=(14 if key[0]=='regular' else 5)
        assert all(debt[i-1]==0 for i in released[1:]+[len(rows)])
    if key[1]=='wake':
        assert max(debt)<= (8 if key[0]=='regular' else 16)
    summary[key] = (256e9/int(rows[-1]['run_ns']),median(delays),delays[253],len(swept),
                    max(debt),max(skips),sum(i in swept for i in released))
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="900" height="400" font-family="sans-serif" fill="#173753"><rect width="100%" height="100%" fill="white"/>',
       '<text x="24" y="34" font-size="20">Pinned history · median of 10 runs · 256 updates per run</text>']
for col,(label,metric) in enumerate([('Sweeps',3),('Peak eligible files',4),('Max skipped updates',5)]):
    x = 160+245*col
    svg.append(f'<text x="{x}" y="72">{label}</text>')
    scale = 160/max(v[metric] for v in summary.values())
    for i,(pattern,plan) in enumerate(sorted({k[:2] for k in summary})):
        trials = [summary[pattern,plan,t] for t in range(520,530)]
        meds = list(map(median,zip(*trials)))
        y = 110+45*i
        if col==0:
            rates = [v[0] for v in trials]
            print(f'|{pattern}|{plan}|{meds[0]:.1f} ({min(rates):.1f}–{max(rates):.1f})|{meds[1]:.2f}|{meds[2]:.2f}|{meds[3]:g}|{meds[4]:g}|{meds[5]:g}|{sum(v[6] for v in trials)}|')
            svg.append(f'<text x="16" y="{y}">{pattern} / {plan}</text>')
        value = meds[metric]
        color = {'wake':'#00846b','miss':'#ad5e26','full':'#3970ac','interval':'#3970ac'}[plan]
        w = scale*value
        svg.append(f'<rect x="{x}" y="{y-15}" width="{w}" height="18" fill="{color}"/><text x="{x+w+7}" y="{y}">{value:g}</text>')
svg.append('</svg>')
base.with_suffix('.svg').write_text('\n'.join(svg)+'\n')
