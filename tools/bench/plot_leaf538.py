"""Aggregate independent allocation and timing runs by seed, engine and decoder."""
import csv
from statistics import median
from pathlib import Path

base = Path('measurements/register538')
def load(kind):
    with open(f'{base}-{kind}.csv') as f:
        rows = list(csv.DictReader(f))
    data = {(int(r['seed']), r['engine'], r['decoder'], int(r['pass'])): r for r in rows}
    assert len(rows) == len(data) == 96 and all(int(r['requests'])==12288 for r in rows)
    return data

times, alloc = load('time'), load('alloc')
assert times.keys() == alloc.keys()
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="780" height="260" font-family="sans-serif" fill="#173753">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="20" y="32">Warm point reads/s · median pass 3 · 8 paired seeds · CPU 2</text>']
bars=[]
for engine in ['borrow_branch', 'mapped_borrow_branch']:
    baseline=[]
    for decoder in ['vec','scan']:
        keys=[(s,engine,decoder,3) for s in range(528,536)]
        rates=[12288e9/int(times[k]['total_ns']) for k in keys]
        p99=median(int(times[k]['p99_ns']) for k in keys)/1000
        calls=[int(alloc[k]['calls'])/12288 for k in keys]
        assert all(c == (3 if decoder=='vec' else 2) for c in calls)
        extra=median((int(alloc[k]['requested_bytes'])-int(alloc[k]['value_bytes']))/12288 for k in keys)
        label=('mmap' if engine.startswith('mapped') else 'pread')+' '+decoder
        bars.append((label,median(rates)))
        delta='—'
        if baseline:
            ratios=[v/b for v,b in zip(rates,baseline)]
            delta=f'{median(ratios)-1:+.1%} ({sum(r>1 for r in ratios)}/8)'
        else:
            baseline=rates
        print(f'|{label}|{median(rates):,.0f} ({min(rates):,.0f}–{max(rates):,.0f})|{p99:.3f}|{calls[0]:.0f}|{extra:.1f}|{delta}|')
for i,(label,rate) in enumerate(bars):
    y=76+48*i
    w=480*rate/max(v for _,v in bars)
    color='#00846b' if i%2 else '#3970ac'
    svg.append(f'<text x="20" y="{y}">{label}</text><rect x="146" y="{y-16}" width="{w}" height="20" fill="{color}"/><text x="{155+w}" y="{y}">{rate:,.0f}</text>')
svg.append('</svg>')
base.with_suffix('.svg').write_text('\n'.join(svg)+'\n')
