import csv
from pathlib import Path
from statistics import median

folder = Path(__file__).parent / "measurements"
rows = list(csv.DictReader((folder/"burst447.csv").open()))
assert len(rows) == 54
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="760" height="395">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="16" y="24">Median synchronous updates/s</text>',
       '<text x="485" y="24">Median trial p99 (ms)</text>']
scale = 218/max(256e9/int(r["wall_ns"]) for r in rows)
tail = 175/max(int(r["p99_ns"])/1e6 for r in rows)
for i,(n,case) in enumerate([("8","partition"), ("4","partition"), ("8","shared")]):
    for j,p in enumerate(("initial","long","burst")):
        group = [r for r in rows if (r["clients"],r["case"],r["plan"]) == (n,case,p)]
        assert len(group) == 6
        def values(k):
            return [int(r[k]) for r in group]
        rates = [256e9/x for x in values("wall_ns")]
        metrics = [min(rates), median(rates), max(rates), median(values("p50_ns"))/1e6,
                   median(values("p99_ns"))/1e6, median(values("groups")), median(values("full")),
                   median(values("gather_ns"))/1e6, median(values("blocked")),sum(values("retries"))]
        print(n,case,p,*[round(m,2) for m in metrics])
        y = 58 + i*117 + j*36
        color = ["#64748b","#3667a3","#04796e"][j]
        svg.append(f'<text x="16" y="{y}">{n} {case} / {p}</text>')
        for x, v, factor in ((182,metrics[1],scale),(485,metrics[4],tail)):
            w = v*factor
            svg.append(f'<rect x="{x}" y="{y-15}" width="{w}" height="18" fill="{color}"/>'
                       f'<text x="{x+w+5}" y="{y}">{v:.1f}</text>')
(folder/"burst447.svg").write_text("\n".join(svg+["</svg>"])+"\n")
