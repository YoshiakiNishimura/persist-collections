import csv
from pathlib import Path
from statistics import median
path=Path("measurements/rotation380.csv")
with path.open() as stream:
    rows=list(csv.DictReader(stream))
assert len(rows)==4608
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="910" height="477">',
     '<rect width="100%" height="100%" fill="#f7fafc"/>',
     '<g font-family="sans-serif" fill="#17344f" font-size="15">',
     '<text x="20" y="30">Writer latency · median µs · write (orange) + sync_data (green)</text>']
data=[]
for width in (1,19,99):
    for label in ("initial","rotated","ordinary"):
        def kind(r):
            return "initial" if r["step"]=="1" else "rotated" if r["rotated"]=="1" else "ordinary"
        group=[r for r in rows if int(r["width"])==width and kind(r)==label]
        assert len(group)==dict(initial=12,rotated=36,ordinary=1488)[label]
        def summary(k):
            times=sorted(int(r[k])/1000 for r in group)
            return median(times),times[(len(times)*99-1)//100]
        w,wp=summary("write_ns")
        s,sp=summary("sync_ns")
        a,ap=summary("append_ns")
        print(f"|{width} / {label}|{len(group)}|{w:.1f}/{wp:.1f}|{s:.1f}/{sp:.1f}|{a:.1f}/{ap:.1f}|")
        data.append((f"{width} / {label}",w,s))
scale=600/max(w+s for _,w,s in data)
for i,(label,w,s) in enumerate(data):
    y=52+45*i
    svg.append(f'<text x="20" y="{y+17}">{label}</text>')
    x=160
    for v,c in [(w,"#ac5022"),(s,"#087768")]:
        svg.append(f'<rect x="{x}" y="{y}" width="{v*scale}" height="22" fill="{c}"/>')
        x+=v*scale
    svg.append(f'<text x="{x+6}" y="{y+17}">{w:.1f} + {s:.1f}</text>')
path.with_suffix(".svg").write_text('\n'.join(svg+['</g></svg>'])+'\n')
