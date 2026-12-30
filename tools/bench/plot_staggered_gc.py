"""Summarize complete equal-work trials, keeping the final drain in throughput."""
from collections import defaultdict
from pathlib import Path
from statistics import median
import csv

base = Path('measurements/register519')
runs = defaultdict(list)
with base.with_suffix('.csv').open() as f:
    for row in csv.DictReader(f):
        runs[row['plan'],int(row['round'])].append(row)
assert len(runs)==18
metrics = {}
for key,rows in runs.items():
    assert [int(x['update']) for x in rows]==list(range(1,1025))
    total,tail = int(rows[-1]['run_ns']),int(rows[-1]['drain_ns'])
    delays = sorted(int(x['step_ns'])/1e6 for x in rows)
    metrics[key] = (1024e9/total,median(delays),delays[1013],delays[1022],
                    sum(x['swept']=='true' for x in rows),
                    sum(int(x['gc_ns']) for x in rows)/1e6,
                    max(int(x['debt']) for x in rows),tail/1e6)
plans = ['paced','wake','defer']
colors = ['#396cab','#00846b','#ad5e26']
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="970" height="390" font-family="sans-serif" fill="#173753"><rect width="100%" height="100%" fill="white"/>',
       '<text x="25" y="35" font-size="20">History GC · 1,024 durable writes · medians of six runs</text>']
for i,plan in enumerate(plans):
    trials = [metrics[plan,t] for t in range(1,7)]
    med = list(map(median,zip(*trials)))
    r = [v[0] for v in trials]
    print(plan,round(min(r),1),round(max(r),1),[round(v,2) for v in med])
    print('paired vs paced',median(metrics[plan,t][0]/metrics['paced',t][0] for t in range(1,7)))
    for j,(label,col) in enumerate([('Updates/s incl. drain',0),('Peak eligible files',6),('Final drain (ms)',7)]):
        x = 30+310*j
        y = 138+80*i
        if not i:
            svg.append(f'<text x="{x}" y="82">{label}</text>')
        peak = max(median(metrics[p,t][col] for t in range(1,7)) for p in plans)
        w = 190*med[col]/peak
        svg.append(f'<text x="{x}" y="{y-14}">{plan}</text><rect x="{x}" y="{y}" width="{w}" height="20" fill="{colors[i]}"/><text x="{x+w+8}" y="{y+17}">{med[col]:.1f}</text>')
svg.append('</svg>')
base.with_suffix('.svg').write_text('\n'.join(svg)+'\n')
