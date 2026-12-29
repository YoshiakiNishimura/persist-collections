"""Paired warm interval reads."""
import csv
from pathlib import Path
from statistics import median

path = Path("measurements/overlay331.csv")
rows = list(csv.DictReader(path.open()))
assert len(rows) == 144
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="800" height="492">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<g font-family="sans-serif" font-size="15" fill="#193149">',
       '<text x="20" y="27">Median paired range speedup · baseline 1× · eight rounds per case</text>']
for i,(width,stride) in enumerate((w,s) for w in [64,4096,65536] for s in [0,64,1]):
    label = f'{width:,} / '+{0:"clean",64:"sparse",1:"dense"}[stride]
    pair = []
    for method in ["map","merge"]:
        g = [r for r in rows if (int(r["width"]),int(r["stride"]),r["method"]) == (width,stride,method)]
        assert [int(r["round"]) for r in g] == list(range(1,9))
        pair.append(g)
    assert all(a["rows"]==b["rows"] for a,b in zip(*pair))
    rates = [[1e11/int(r["total_ns"]) for r in group] for group in pair]
    ratios = [b/a for a,b in zip(*rates)]
    speed = median(ratios)
    tails = [median(int(r["p99_ns"]) for r in group)/1000 for group in pair]
    print(f'|{label}|{median(rates[0]):,.0f}|{median(rates[1]):,.0f}|'
          f'{speed:.2f}× ({min(ratios):.2f}–{max(ratios):.2f})|{tails[0]:.1f} → {tails[1]:.1f}|')
    y = 45+i*48
    size = 170*speed
    svg.append(f'<text x="20" y="{y+19}">{label}</text><rect x="178" y="{y}" width="{size}" height="24" fill="#14796a"/>'
               f'<text x="{185+size}" y="{y+19}">{speed:.2f}×</text>')
svg.append('<path d="M348 37V468" stroke="#10253a" stroke-dasharray="5 4"/>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
