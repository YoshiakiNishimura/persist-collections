"""Compare aggregate throughput and publication count by interval size."""
import csv
import sys
from pathlib import Path
from statistics import median

gather = sys.argv[1:] == ["gather"]
path = Path("measurements/fold334.csv" if gather else "measurements/fold333.csv")
summary = sys.argv[1:] == ["summary"]
if summary:
    path = Path("measurements/fold335.csv")
plan = sys.argv[1:] == ["plan"]
if plan:
    path = Path("measurements/fold336.csv")
rows = list(csv.DictReader(path.open()))
assert len(rows)==(108 if plan else 48 if summary else 54)
data = []
for width in [4,4096,65536]:
    for method in (["scan","delta","auto"] if plan else ["before","summary"] if summary else ["during","drain","before"] if gather else ["vec","direct","ahead"]):
        g = [r for r in rows if (int(r["width"]),r["method"]) == (width,method)]
        assert [int(r["round"]) for r in g]==list(range(1,13 if plan else 9 if summary else 7))
        rates = [256e9/int(r["wall_ns"]) for r in g]
        if method in ("vec","during","scan") or (summary and method=="before"):
            base = rates
        ratio = median(x/y for x,y in zip(rates,base))
        tail = median(int(r["p99_ns"]) for r in g)/1e6
        groups = median(int(r["groups"]) for r in g)
        if plan:
            scans,inc,changes=[median(int(r[field]) for r in g) for field in ["scans","incremental","switches"]]
            data.append((f"{width:,} / {method}",median(rates),scans))
            print(f"|{width:,}|{method}|{median(rates):.0f} ({min(rates):.0f}–{max(rates):.0f})|"
                  f"{ratio:.2f}×|{tail:.2f}|{groups:g}|{scans:g}|{inc:g}|{changes:g}|")
            continue
        if summary:
            scans = groups if method=="summary" else 256
            data.append((f"{width:,} / {method}",median(rates),scans))
            print(f"|{width:,}|{method}|{median(rates):.0f} ({min(rates):.0f}–{max(rates):.0f})|"
                  f"{ratio:.2f}×|{tail:.2f}|{groups:g}|{scans:g}|")
            continue
        data.append((f"{width:,} / {method}",median(rates),groups))
        print(f"|{width:,}|{method}|{median(rates):.0f} ({min(rates):.0f}–{max(rates):.0f})|"
              f"{ratio:.2f}×|{tail:.2f}|{groups:g}|")
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="840" height="510">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<g font-family="sans-serif" font-size="15" fill="#143553">',
       '<text x="20" y="25">Ordered updates · four writers · median of six runs</text>',
       '<text x="202" y="55">Updates/s ↑</text><text x="540" y="55">Publications per 256 updates</text>']
if summary:
    svg[0] = svg[0].replace("510","370")
    svg[3] = svg[3].replace("six","eight")
    svg[4] = svg[4].replace("Publications","Full scans")
if plan:
    svg[3] = svg[3].replace("six","twelve")
    svg[4] = svg[4].replace("Publications","Full scans")
for i,(label,rate,groups) in enumerate(data):
    y = 76+i*46+(i//(2 if summary else 3))*8
    svg.append(f'<text x="20" y="{y+17}">{label}</text>')
    for j,(x,value,color) in enumerate([(202,rate,"#167569"),(540,groups,"#995321")]):
        width = 224*value/max(row[j+1] for row in data)
        svg.append(f'<rect x="{x}" y="{y}" width="{width}" height="22" fill="{color}"/>'
                   f'<text x="{x+width+6}" y="{y+17}">{value:.1f}</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
