import csv
from statistics import median
from pathlib import Path
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="800" height="420" font-family="sans-serif" fill="#18344a"><rect width="100%" height="100%" fill="white"/><text x="15" y="25">Median end-to-end time (ms)</text>']
print('|上限 MiB / 方式|総時間 ms [最小–最大]|検索/s|p99 µs|最大 ms|ゲストKiB/件|major faults|')
print('|---|---:|---:|---:|---:|---:|---:|')
y=65
for file in ['ram403','ram403b']:
    with open('measurements/'+file+'.csv') as f:
        rows=list(csv.DictReader(f))
    for mode in ('auto','rotate','online','reclaim'):
        q=[r for r in rows if r['plan']==mode]
        assert len(q)==24
        label=f'{int(q[0]["cap"])>>20} / {mode}'
        t=[int(r["total_ns"])/1e6 for r in q[::2]]
        rates=[8192e9/(int(a["read_ns"])+int(b["read_ns"])) for a,b in zip(q[::2],q[1::2])]
        io=[(int(a["io_bytes"])+int(b["io_bytes"]))/8192/1024 for a,b in zip(q[::2],q[1::2])]
        def mid(k):return median(int(r[k]) for r in q)
        print(f'|{label}|{median(t):.1f} [{min(t):.1f}–{max(t):.1f}]|{median(rates):,.0f}|{mid("p99_ns")/1000:.1f}|{mid("max_ns")/1e6:.2f}|{median(io):.3f}|{mid("major"):g}|')
        svg.append(f'<text x="15" y="{y}">{label}</text><rect x="155" y="{y-16}" width="{median(t)}" height="20" fill="#00766a"/><text x="{165+median(t)}" y="{y}">{median(t):.1f}</text>')
        y+=44
Path('measurements/ram403.svg').write_text('\n'.join(svg+['</svg>\n']))
