"""Aggregate complete trials. p99 is pooled across all batches of one arm."""
import csv
import sys
from statistics import median

pipeline = sys.argv[1:] == ["pipeline"]
stem = "measurements/atomic422" if pipeline else "measurements/atomic421"
coalesce = sys.argv[1:] == ["coalesce"]
if coalesce:
    stem = "measurements/atomic423"
if sys.argv[1:] == ["capacity"]:
    stem = "measurements/atomic425"
if sys.argv[1:] == ["bounded"]:
    stem = "measurements/atomic426"
with open(stem+".csv") as f:
    rows = list(csv.DictReader(f))
plans = ["dense","full","sqlite","redb","rocksdb","lmdb"]
if pipeline:
    plans[:2] = ["full","pipeline"]
if coalesce:
    plans[:2] = ["full","coalesce"]
if sys.argv[1:] == ["capacity"]:
    plans[:2] = ["coalesce","capacity"]
if sys.argv[1:] == ["bounded"]:
    plans[:2] = ["drain","bounded"]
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
            samples.append((272e9/elapsed,prime/1e6,ck/1e6,100*(prime+ck)/elapsed,int(run[0]["blocks"]),int(run[0].get("rss_kib",0))/1024,sum(int(r.get("published",0)) for r in run),max(int(r["checkpoint_ns"]) for r in run)/1e6))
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
        color = "#107462" if plan in ("bounded","drain","dense","full","pipeline","coalesce","capacity") else "#41678a"
        print(f'<text x="16" y="{y+18}">{width} / {plan}</text><rect x="140" y="{y}" width="{rate*scale}" height="24" fill="{color}"/><text x="636" y="{y+18}">{rate:.0f}</text>',file=f)
    print("</svg>",file=f)
