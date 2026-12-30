"""Aggregate complete trials. p99 is pooled across all batches of one arm."""
import csv
import sys
from statistics import median

pipeline = sys.argv[1:] == ["pipeline"]
stem = "measurements/atomic422" if pipeline else "measurements/atomic421"
with open(stem+".csv") as f:
    rows = list(csv.DictReader(f))
plans = ["dense","full","sqlite","redb","rocksdb","lmdb"]
if pipeline:
    plans[:2] = ["full","pipeline"]
series = []
for width in (4,8):
    for plan in plans:
        samples, times = [], []
        for seed in range(12):
            run = [r for r in rows if int(r["seed"])==seed and r["plan"]==plan and int(r["width"])==width]
            assert len(run)*width == 272
            ns = [int(r["ns"]) for r in run]
            times.extend(ns)
            prime,ck = (sum(int(r[k]) for r in run) for k in ("prime_ns","checkpoint_ns"))
            elapsed = sum(ns)+prime+ck
            samples.append((272e9/elapsed,prime/1e6,ck/1e6,100*(prime+ck)/elapsed,int(run[0]["blocks"])))
        rates = [r[0] for r in samples]
        if plan==plans[0]:
            base = rates
        ratio = [x/y for x,y in zip(rates,base)]
        print(width,plan,round(min(rates)),round(max(rates)),*(round(median(c),2) for c in zip(*samples)),
              round(median(times)/1000), round(sorted(times)[len(times)*99//100]/1000),
              round(median(ratio),3),sum(x>1 for x in ratio))
        series.append((width,plan,median(rates)))
scale = 465/max(r[2] for r in series)
with open(stem+".svg","w") as f:
    print('<svg xmlns="http://www.w3.org/2000/svg" width="720" height="510" font-family="sans-serif"><rect width="100%" height="100%" fill="white"/><text x="16" y="25">Atomic 4 KiB values/s · batch width 4 and 8 · variable checkpoints</text>',file=f)
    for i,(width,plan,rate) in enumerate(series):
        y = 40+36*i+18*(i//len(plans))
        color = "#107462" if plan in ("dense","full","pipeline") else "#41678a"
        print(f'<text x="16" y="{y+18}">{width} / {plan}</text><rect x="140" y="{y}" width="{rate*scale}" height="24" fill="{color}"/><text x="636" y="{y+18}">{rate:.0f}</text>',file=f)
    print("</svg>",file=f)
