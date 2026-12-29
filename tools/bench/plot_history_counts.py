"""Run in tools/bench. Report paired rounds and per-run tail latency."""
import csv
from pathlib import Path
from statistics import median

path = Path("measurements/count323.csv")
rows = list(csv.DictReader(path.open()))
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="780" height="430">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<g font-family="sans-serif" font-size="15" fill="#142e48">',
       '<text x="18" y="25">MVCC durable updates/s · median of six rounds · blue sidecar / green inline</text>']
for i, (key, n) in enumerate((k, str(c)) for k in ("split", "hot") for c in (1, 4, 8)):
    y = 48 + i * 64
    svg.append(f'<text x="18" y="{y+20}">{key} × {n}</text>')
    rates, stats = [], []
    for j, color in enumerate(["#385d93", "#16806f"]):
        group = sorted((r for r in rows if r["keys"] == key and r["clients"] == n
                        and int(r["limit"]) == 4096*j), key=lambda r: int(r["round"]))
        assert [int(r["round"]) for r in group] == list(range(1, 7))
        v = [256e9/int(r["wall_ns"]) for r in group]
        rates.append(v)
        width = median(v)*0.65
        top = y+j*22
        svg.append(f'<rect x="110" y="{top}" width="{width}" height="18" fill="{color}"/>'
                   f'<text x="{117+width}" y="{top+15}">{median(v):.0f}</text>')
        stats.append(f'{median(v):.0f} ({min(v):.0f}–{max(v):.0f})')
        stats.append(f'{median(int(r["p99_ns"]) for r in group)/1e6:.1f}')
        stats.append(str(median(int(r["retries"]) for r in group)))
    ratios = [b/a for a,b in zip(*rates)]
    print(f'|{key} × {n}|{stats[0]}|{stats[3]}|{median(ratios):.2f}× ({sum(x>1 for x in ratios)}/6)|'
          f'{stats[1]} → {stats[4]}|{stats[2]} → {stats[5]}|')
path.with_suffix(".svg").write_text("\n".join(svg + ["</g></svg>"])+"\n")
