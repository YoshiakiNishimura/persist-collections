"""Latency measured from the due time, including missed dispatch deadlines."""
import csv
from pathlib import Path
from statistics import median

folder = Path(__file__).parent / "measurements"
with (folder / "arrival448.csv").open() as f:
    rows = list(csv.DictReader(f))
assert len(rows) == 256 * 36
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="800" height="365">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="16" y="24">Due time to completion, ms | median of six trials (separate scales)</text>']
for panel, arrivals in enumerate(("1", "8")):
    summary = []
    for p in ("initial","long","burst"):
        trials = []
        for t in range(6):
            g = [r for r in rows if (r["arrivals"],r["plan"],r["round"]) == (arrivals,p,str(t))]
            assert len(g) == 256
            r = g[0]
            # Count the last arrival interval in the offered horizon.
            wall = int(r["wall_ns"])
            horizon = 256//int(arrivals)*20_000_000
            trials.append([int(r["p50_ns"])/1e6,int(r["p99_ns"])/1e6,
                           sorted(int(x["lag_ns"]) for x in g)[253]/1e6,
                           int(r["groups"]),int(r["full"]),int(r["gather_ns"])/1e6,
                           256e9/max(horizon,wall), max(0,wall-horizon)/1e6,
                           sum(int(x["latency_ns"])>20_000_000 for x in g),int(r["retries"])])
        stats = [median(c) for c in zip(*trials)]
        print(arrivals,p,*[round(x,2) for x in stats], "p99 range",
              *[round(f(x[1] for x in trials),2) for f in (min,max)])
        summary.append((p,stats))
    y = 55 + 155*panel
    svg.append(f'<text x="16" y="{y}">{arrivals} per 20 ms</text>'
               f'<text x="166" y="{y}">p50</text><text x="487" y="{y}">p99</text>')
    for i,(p,stats) in enumerate(summary):
        line = y+30+36*i
        svg.append(f'<text x="18" y="{line}">{p}</text>')
        for k,x in enumerate([166,487]):
            w = 218*stats[k]/max(m[k] for _,m in summary)
            color = ["#657583","#4765a1","#00756a"][i]
            svg.append(f'<rect x="{x}" y="{line-15}" width="{w}" height="19" fill="{color}"/>'
                       f'<text x="{x+w+6}" y="{line}">{stats[k]:.2f}</text>')
(folder/"arrival448.svg").write_text("\n".join(svg+["</svg>"])+"\n")
