"""Report medians across runs. Prime and checkpoint counters repeat per run."""
import csv
import sys
from statistics import median

prefix = sys.argv[1:] == ["prefix"]
stem = "measurements/blob411" if prefix else "measurements/blob410"
with open(stem+".csv") as f:
    rows = list(csv.DictReader(f))
series = []
for period in (8, 32, 96):
    for plan in ("append", "prefix" if prefix else "fixed", "dense"):
        samples = []
        for seed in range(6):
            trial = [r for r in rows if int(r["seed"]) == seed and int(r["period"]) == period and r["plan"] == plan]
            ns = sorted(int(r["ns"]) for r in trial)
            assert len(ns) == 192
            prime, ck, wb = (int(trial[0][k]) for k in ("prime_ns", "checkpoint_ns", "write_bytes"))
            samples.append((192e9/(sum(ns)+prime+ck), median(ns)/1e3, ns[182]/1e3,
                            prime/1e6, ck/1e6, wb/(1024*192)))
        rates = [s[0] for s in samples]
        print(period, plan, round(min(rates)), round(max(rates)),
              *(round(median(col), 2) for col in zip(*samples)))
        series.append((period, plan, median(rates)))
scale = 450/max(v for _, _, v in series)
with open(stem+".svg", "w") as f:
    print('<svg xmlns="http://www.w3.org/2000/svg" width="720" height="400" font-family="sans-serif">',
          '<rect width="100%" height="100%" fill="white"/>',
          '<text x="15" y="26">Puts per checkpoint · median puts/s including all preparation and checkpoints</text>',file=f)
    for i, (period, plan, value) in enumerate(series):
        y = 45 + i*36 + 12*(i//3)
        color = {"prefix":"#547496", "fixed":"#547496", "dense":"#087864", "append":"#676576"}[plan]
        print(f'<text x="16" y="{y+18}">{period} / {plan}</text><rect x="150" y="{y}" width="{scale*value}" height="24" fill="{color}"/>'
              f'<text x="625" y="{y+18}">{value:.0f}</text>', file=f)
    print("</svg>", file=f)
