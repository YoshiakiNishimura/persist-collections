"""Median paired changes. Keep the order of rounds for host drift."""
import csv
from pathlib import Path
from statistics import median

path = Path("measurements/cert326.csv")
rows = list(csv.DictReader(path.open()))
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="790" height="558">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<g font-family="sans-serif" font-size="15" fill="#203753">',
       '<text x="20" y="28">Updates/s · six paired rounds · direct (blue), drain (green), wait ≤180 µs (orange)</text>']
for i,(keys,n) in enumerate((k,c) for k in ["split","hot"] for c in ["1","4","8"]):
    y = 45+i*85
    svg.append(f'<text x="20" y="{y+33}">{keys} × {n}</text>')
    for j,(mode,color) in enumerate(zip(["direct","0","180"], ["#325999","#118075","#bd642c"])):
        g = [r for r in rows if (r["keys"],r["clients"],r["window"]) == (keys,n,mode)]
        assert [int(r["round"]) for r in g] == list(range(1,7))
        rates = [256e9/int(r["wall_ns"]) for r in g]
        if not j:
            base = rates
        ratios = [b/a for a,b in zip(base,rates)]
        tail = median(int(r["p99_ns"]) for r in g)/1e6
        retries = median(int(r["retries"]) for r in g)
        pubs = median(sum(int(r[f"g{c}"]) for c in range(1,9)) for r in g)
        print(f'|{keys} × {n}|{mode}|{median(rates):.0f} ({min(rates):.0f}–{max(rates):.0f})|'
              f'{median(ratios):.2f}×|{tail:.1f}|{retries:g}|{pubs:g}|')
        width = 555*median(rates)/max(256e9/int(r["wall_ns"]) for r in rows)
        top = y+j*22
        svg.append(f'<rect x="110" y="{top}" width="{width}" height="18" fill="{color}"/>'
                   f'<text x="{118+width}" y="{top+15}">{median(rates):.0f}</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
