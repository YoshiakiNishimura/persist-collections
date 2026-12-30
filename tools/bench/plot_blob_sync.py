"""Display median trial statistics, paired redo speed ratios and min/max bars."""
import csv
import sys
from statistics import median

dense = sys.argv[1:] == ["dense"]
stem = "measurements/blob409" if dense else "measurements/blob406"
rates = {}
with open(stem+".csv") as f:
    rows = list(csv.DictReader(f))
for engine in ("dense" if dense else "cow", "redo", "sqlite", "redb", "rocksdb", "lmdb"):
    trials = []
    for seed in range(12):
        run = [r for r in rows if r["engine"] == engine and int(r["seed"]) == seed]
        ns = sorted(int(r["ns"]) for r in run)
        assert len(ns) == 96
        drain, rss, blocks = (int(run[0][k]) for k in ("drain_ns", "rss_kib", "out_blocks"))
        prime = int(run[0].get("prime_ns", 0))
        trials.append((96e9/(sum(ns)+drain+prime), median(ns)/1000, ns[91]/1000, ns[-1]/1000,
                       drain/1e6, rss/1024, blocks, prime/1e6))
    rates[engine] = [t[0] for t in trials]
    print(engine, *(round(median(c), 2) for c in zip(*trials)))
scale = 510 / max(map(max, rates.values()))
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="735" height="345" font-family="sans-serif">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="15" y="26">4 KiB synchronous puts/s · median and min–max over 12 trials</text>']
for i, (engine, rates_i) in enumerate(rates.items()):
    lo, mid, hi = min(rates_i), median(rates_i), max(rates_i)
    ratios = [x/y for x, y in zip(rates["dense" if dense else "redo"], rates_i)]
    print(engine, round(lo), round(mid), round(hi), round(median(ratios), 2), sum(r>1 for r in ratios))
    y = 65 + i*48
    a, b, c = (110 + x*scale for x in (lo, mid, hi))
    color = "#096a60" if i < 2 else "#425884"
    svg.append(f'<text x="15" y="{y+5}">{engine}</text><path d="M{a} {y}H{c}" stroke="{color}" stroke-width="4"/>'
               f'<circle cx="{b}" cy="{y}" r="7" fill="{color}"/><text x="645" y="{y+5}">{mid:.0f}</text>')
with open(stem+".svg", "w") as f:
    print(*svg, "</svg>", sep="\n", file=f)
