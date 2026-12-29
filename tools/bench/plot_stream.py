"""Warm digest scans with two read-ahead settings and materialized control."""
import csv
from pathlib import Path
from statistics import median

path = Path("measurements/overlay332.csv")
rows = list(csv.DictReader(path.open()))
assert len(rows) == 162
data = []
for width in [64,4096,65536]:
    for stride in [0,64,1]:
        label = f'{width:,} / '+{0:"clean",64:"sparse",1:"dense"}[stride]
        samples = []
        for method in ["vec","direct","stream"]:
            g = [r for r in rows if (int(r["width"]),int(r["stride"]),r["method"]) == (width,stride,method)]
            assert [int(r["round"]) for r in g] == list(range(1,7))
            samples.append(g)
        assert len({r["rows"] for g in samples for r in g}) == 1
        rates = [[1e11/int(r["total_ns"]) for r in group] for group in samples]
        ratios = [b/a for a,b in zip(rates[0],rates[2])]
        tails = [median(int(r["p99_ns"]) for r in group)/1000 for group in samples]
        ram = [median(int(r["peak_kib"]) for r in group)/1024 for group in samples]
        data.append((label,median(ratios),ram[0],ram[2]))
        print(f'|{label}|'+''.join(f'{median(g):,.0f}|' for g in rates)+
              f'{median(ratios):.2f}× ({min(ratios):.2f}–{max(ratios):.2f})|'
              f'{tails[0]:.1f} → {tails[2]:.1f}|{ram[0]:.2f} → {ram[2]:.2f}|')
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="780" height="502">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<g font-family="sans-serif" font-size="15" fill="#193149">',
       '<text x="18" y="30">Peak RSS (MiB) · blue Vec / green streaming with 16 KiB read-ahead</text>']
scale = 510/max(max(x[2:]) for x in data)
for i,(label,ratio,base,stream) in enumerate(data):
    y = 50+i*50
    svg.append(f'<text x="18" y="{y+23}">{label}</text>')
    for j,(value,color) in enumerate([(base,"#385d93"),(stream,"#14796a")]):
        top = y+j*19
        svg.append(f'<rect x="176" y="{top}" width="{value*scale}" height="16" fill="{color}"/>'
                   f'<text x="{183+value*scale}" y="{top+14}">{value:.2f}</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
