import csv
import sys
from statistics import median

peak = sys.argv[1:] == ["peak"]
stem = "measurements/forecast413" if peak else "measurements/forecast412"
plans = ("ewma", "peak", "warm_avg", "warm_peak") if peak else ("append", "last", "ewma", "dense")
spare = sys.argv[1:] == ["spare"]
if spare:
    stem, plans = "measurements/forecast415", ("dense","spare","half","full")
with open(stem+".csv") as f:
    rows = list(csv.DictReader(f))
series = {}
for plan in plans:
    trials = []
    errors = []
    for seed in range(8):
        run = [r for r in rows if r["plan"] == plan and int(r["seed"]) == seed]
        ns = sorted(int(r["ns"]) for r in run)
        assert len(ns) == 272
        heads = [r for r in run if r["op"]=="0"]
        assert len(heads) == 6
        prime, ck, hint = (sum(int(r[k]) for r in heads) for k in ("prime_ns","checkpoint_ns","hint"))
        expected = 524288 if plan.startswith("warm") else 0
        history = []
        for r in heads:
            if not spare and plan not in ("append", "dense"):
                assert int(r["hint"]) == expected
                actual = int(r["actual"])
                errors.append(expected-actual)
                history.append(actual)
                if plan.endswith("peak"):
                    expected = min(1<<20,max(history[-4:])+4096)
                    continue
                expected = actual if plan=="last" or r["epoch"]=="0" else (3*expected+actual)//4
        trials.append((272e9/(sum(ns)+prime+ck),median(ns)/1000,ns[258]/1000,prime/1e6,ck/1e6,2*hint/1024,ns[269]/1000))
    rates = [x[0] for x in trials]
    series[plan] = rates
    print(plan, round(min(rates)),round(max(rates)),*(round(median(c),2) for c in zip(*trials)))
    if errors:
        print("under,over,mae KiB",sum(x<0 for x in errors),sum(x>0 for x in errors),sum(map(abs,errors))/len(errors)/1024)
with open(stem+".svg","w") as f:
    print('<svg xmlns="http://www.w3.org/2000/svg" width="740" height="240" font-family="sans-serif"><rect width="100%" height="100%" fill="white"/><text x="15" y="28">Variable checkpoints · puts/s with preparation · 8 trials, median marked</text>',file=f)
    scale = 500/max(map(max,series.values()))
    for i,(plan,rates) in enumerate(series.items()):
        y = 65+46*i
        print(f'<text x="16" y="{y+5}">{plan}</text>',file=f)
        for rate in rates:
            print(f'<circle cx="{110+scale*rate}" cy="{y}" r="5" fill="#6784a2"/>',file=f)
        x = 110+scale*median(rates)
        print(f'<path stroke="#0a695d" stroke-width="4" d="M{x} {y-11}v22"/><text x="645" y="{y+5}">{median(rates):.0f}</text>',file=f)
    print("</svg>",file=f)
