import csv
import sys
from math import ceil
from statistics import median

atomic = sys.argv[1:] == ["atomic"]
stem = "measurements/blob420" if atomic else "measurements/blob417"
with open(stem+".csv") as f:
    rows = list(csv.DictReader(f))
series = []
for plan in ("pc","sqlite","redb","rocksdb","lmdb","atomic" if atomic else "dense"):
    for width in (1,4,8):
        samples = []
        for seed in range(12):
            run = [r for r in rows if r["plan"]==plan and int(r["width"])==width and int(r["seed"])==seed]
            times = sorted(int(r["ns"]) for r in run)
            assert len(times)*width==96
            overhead = int(run[0]["prime_ns"])+int(run[0]["drain_ns"])
            samples.append((96e9/(sum(times)+overhead),median(times)/1000,times[ceil(.95*len(times))-1]/1000,int(run[0]["blocks"])))
        rates = [s[0] for s in samples]
        if width==1:
            base = rates
        print(plan,width,round(min(rates)),round(max(rates)),*(round(median(c)) for c in zip(*samples)),round(median(x/y for x,y in zip(rates,base)),2))
        series.append((plan,width,median(rates)))
scale = 465/max(r[2] for r in series)
with open(stem+".svg","w") as f:
    print('<svg xmlns="http://www.w3.org/2000/svg" width="732" height="655" font-family="sans-serif"><rect width="100%" height="100%" fill="white"/><text x="12" y="26">4 KiB values/s · group size 1, 4, 8 · medians across 12 trials</text>',file=f)
    for i,(plan,width,value) in enumerate(series):
        y = 42+30*i+12*(i//3)
        if i==15 and not atomic:
            print(f'<path d="M12 {y-10}H716" stroke="#444"/>',file=f)
        color = "#937033" if plan=="dense" else "#186956" if plan in ("pc","atomic") else "#465f8b"
        print(f'<text x="12" y="{y+16}">{plan} / {width}</text><rect x="130" y="{y}" width="{value*scale}" height="20" fill="{color}"/><text x="620" y="{y+16}">{value:.0f}</text>',file=f)
    if atomic:
        print('<text x="12" y="641">pc = COW · atomic = Fixed PCR2 with preparation and checkpoint</text></svg>',file=f)
    else:
        print('<text x="12" y="641">dense = independent prefix-durable puts, no atomic batch guarantee</text></svg>',file=f)
