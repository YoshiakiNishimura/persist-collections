import csv
from statistics import median

with open("measurements/crc419.csv") as f:
    rows = list(csv.DictReader(f))
with open("measurements/sync419.csv") as f:
    sync = list(csv.DictReader(f))
series=[]
for stage,size,n in sorted({(r["stage"],int(r["bytes"]),int(r["width"])) for r in rows}):
    runs=[]
    for fast in ("false","true"):
        selected=[r for r in rows if (r["stage"],int(r["bytes"]),int(r["width"]),r["fast"])==(stage,size,n,fast)]
        assert [int(r["round"]) for r in selected]==list(range(1,13 if stage=="crc" else 49))
        runs.append([int(r["ns"])/int(r["reps"]) for r in selected])
    factor=median(x/y for x,y in zip(*runs))
    print(stage,size,n,*(round(median(v),1) for v in runs),round(factor,2),round(min(runs[1]),1),round(max(runs[1]),1))
    series.append((stage,size,n,factor))
for width in (1,8):
    runs=[]
    for fast in ("false","true"):
        rates=[]
        latencies=[]
        for seed in range(12):
            trial=[r for r in sync if (int(r["seed"]),int(r["width"]),r["fast"])==(seed,width,fast)]
            ns=[int(r["ns"]) for r in trial]
            assert len(ns)*width==96
            latencies.extend(ns)
            rates.append(96e9/(sum(ns)+int(trial[0]["prime_ns"])+int(trial[0]["checkpoint_ns"])))
        runs.append(rates)
        print(width,fast,round(median(rates)),round(min(rates)),round(max(rates)),
              round(median(latencies)/1e3),round(sorted(latencies)[len(latencies)*99//100]/1e3))
    ratios=[x/y for x,y in zip(runs[1],runs[0])]
    print("rate ratio", round(median(ratios),3),sum(x>1 for x in ratios))
with open("measurements/crc419.svg","w") as f:
    print('<svg xmlns="http://www.w3.org/2000/svg" width="760" height="450" font-family="sans-serif"><rect width="100%" height="100%" fill="white"/><text x="16" y="25">CPU dispatch · paired speedup, excluding file I/O</text>',file=f)
    scale=435/max(row[3] for row in series)
    for i,(stage,size,n,factor) in enumerate(series):
        y=43+i*36
        color="#087864" if stage=="encode" else "#466787"
        print(f'<text x="16" y="{y+16}">{stage} {size} B × {n}</text><rect x="195" y="{y}" width="{factor*scale}" height="22" fill="{color}"/><text x="658" y="{y+16}">{factor:.2f}×</text>',file=f)
    print(f'<path d="M{195+scale} 39v396" stroke="#cf8712"/></svg>',file=f)
