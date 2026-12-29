import csv
from pathlib import Path
from statistics import median

path = Path("measurements/rotation379.csv")
with path.open() as f:
    rows=list(csv.DictReader(f))
assert len(rows)==108
fields=list(rows[0])[3:]
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="880" height="340">',
     '<rect width="100%" height="100%" fill="#f7fafc"/>',
     '<g font-family="sans-serif" fill="#17344f" font-size="15">',
     '<text x="20" y="30">Writer rotation phases · median µs · 108 rotations, all read widths</text>']
for w in (1,19,99):
    group=[r for r in rows if int(r["width"])==w]
    assert all(sum(int(r["round"])==i for r in group)==3 for i in range(1,13))
    print(f"|{w}|"+'|'.join(f'{median(int(r[k]) for r in group)/1000:.1f}' for k in fields)+'|')
values=[median(int(r[k]) for r in rows)/1000 for k in fields]
for i,(k,v) in enumerate(zip(fields,values)):
    y=50+39*i
    width=610*v/max(values)
    svg.append(f'<text x="20" y="{y+17}">{k[:-3]}</text><rect x="130" y="{y}" width="{width:.2f}" height="21" fill="#087768"/><text x="{140+width}" y="{y+17}">{v:.1f}</text>')
path.with_suffix(".svg").write_text('\n'.join(svg+['</g></svg>'])+'\n')
