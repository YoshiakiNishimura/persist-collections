"""Run from tools/bench. Interval overheads appear once, process totals repeat."""
import csv
from statistics import median

with open("measurements/forecast414.csv") as f:
    rows = list(csv.DictReader(f))
rates = {}
for plan in ("warm_peak","dense","sqlite","redb","rocksdb","lmdb"):
    trials = []
    for seed in range(12):
        run = [r for r in rows if r["plan"]==plan and int(r["seed"])==seed]
        assert len(run)==272
        ns = sorted(int(r["ns"]) for r in run)
        prime, ck = (sum(int(r[k]) for r in run) for k in ("prime_ns","checkpoint_ns"))
        rss, blocks, allocated, reopen = (int(run[0][k]) for k in ("rss_kib","out_blocks","allocated","reopen_ns"))
        elapsed = sum(ns)+prime+ck
        trials.append((272e9/elapsed,median(ns)/1e3,ns[269]/1e3,ns[-1]/1e3,
                       prime/1e6,ck/1e6,100*(prime+ck)/elapsed,rss/1024,blocks,allocated/2**20,reopen/1e6))
    rates[plan] = [t[0] for t in trials]
    print(plan,round(min(rates[plan])),round(max(rates[plan])),*(round(median(c),2) for c in zip(*trials)))
with open("measurements/forecast414.svg","w") as f:
    print('<svg xmlns="http://www.w3.org/2000/svg" width="760" height="330" font-family="sans-serif"><rect width="100%" height="100%" fill="white"/><text x="15" y="26">4 KiB synchronous puts/s · variable intervals · 12 trials and median</text>',file=f)
    scale = 510/max(map(max,rates.values()))
    for i,(plan,values) in enumerate(rates.items()):
        y = 62+46*i
        print(f'<text x="15" y="{y+5}">{plan}</text>',file=f)
        for rate in values:
            print(f'<circle cx="{130+scale*rate}" cy="{y}" r="5" fill="#6784a2"/>',file=f)
        x = 130+scale*median(values)
        print(f'<path stroke="#0a695d" stroke-width="4" d="M{x} {y-11}v22"/><text x="660" y="{y+5}">{median(values):.0f}</text>',file=f)
        ratios = [a/b for a,b in zip(rates["dense"],values)]
        print(plan,"paired dense ratio",round(median(ratios),3),sum(r>1 for r in ratios))
    print("</svg>",file=f)
