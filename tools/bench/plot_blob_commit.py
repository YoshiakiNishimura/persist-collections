"""Run in tools/bench. Counters and checkpoint duration repeat within a trial."""
import csv
from statistics import median as med

rows = list(csv.DictReader(open("measurements/blob405.csv")))
rates = {}
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="720" height="245" font-family="sans-serif"><rect width="100%" height="100%" fill="white"/><text x="16" y="28">4 KiB synchronous puts/s including final checkpoint · median of 12 trials</text>']
for i, plan in enumerate(["cow", "leaf", "redo", "bounded"]):
    stats = []
    for s in range(12):
        trial = [r for r in rows if r["plan"] == plan and int(r["seed"]) == s]
        ns = sorted(int(r["ns"]) for r in trial)
        assert len(ns) == 96
        drain, wchar, wb = (int(trial[0][k]) for k in ("checkpoint_ns","wchar","write_bytes"))
        stats.append([96e9/(sum(ns)+drain),med(ns)/1e3,ns[91]/1e3,ns[-1]/1e3,drain/1e6,wchar/96/1024,wb/96/1024])
    rates[plan] = [x[0] for x in stats]
    v = med(rates[plan])
    ratios = [x/y for x,y in zip(rates[plan],rates["cow"])]
    print(plan, *(round(med(col),2) for col in zip(*stats)), round(min(rates[plan])),round(max(rates[plan])), round(med(ratios),2),sum(x>1 for x in ratios))
scale = 490/max(map(med,rates.values()))
for i, plan in enumerate(rates):
    v = med(rates[plan])
    width = scale * v
    y = 50+47*i
    svg.append(f'<text x="16" y="{y+20}">{plan}</text><rect x="110" y="{y}" height="28" width="{width}" fill="#14796e"/><text x="{120+width}" y="{y+20}">{v:.0f}</text>')
open("measurements/blob405.svg","w").write("\n".join(svg+["</svg>",""]))
