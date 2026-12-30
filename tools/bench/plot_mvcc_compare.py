"""Each trial is 256 completions, including conflicts and backoff."""
import csv
import sys
from statistics import median

stem=sys.argv[1]
with open(stem+".csv") as f:
    rows=list(csv.DictReader(f))
plans=list(dict.fromkeys(r["plan"] for r in rows))
series=[]
with open(stem+"-summary.csv","w") as f:
    output=csv.writer(f,lineterminator="\n")
    output.writerow("clients,case,plan,low,median,high,median_retries,p50_ms,p99_ms,max_ms".split(","))
    for case in ["partition","shared"]:
        for name in plans:
            group=[r for r in rows if r["case"]==case and r["plan"]==name]
            assert sorted(int(r["position"]) for r in group)==list(range(6))
            rates=[256e9/int(r["wall_ns"]) for r in group]
            stats=[rows[0]["clients"],case,name,*(round(fn(rates)) for fn in (min,median,max)),
                   median(int(r["retries"]) for r in group),
                   *(round(median(int(r[k+"_ns"]) for r in group)/1e6,2) for k in ["p50","p99","max"])]
            output.writerow(stats)
            print(*stats)
            series.append((case,name,median(rates)))
with open(stem+".svg","w") as f:
    print(f'<svg xmlns="http://www.w3.org/2000/svg" width="680" height="530"><rect width="100%" height="100%" fill="white"/><text x="12" y="26">Durable range transactions/s · {rows[0]["clients"]} clients · median of 6 runs</text>',file=f)
    for i,(case,name,rate) in enumerate(series):
        y=43+37*i+23*(i//6)
        color="#008570" if name in ("admission","grouped","ordered-range") else "#445b7b"
        length=385*rate/max(v[2] for v in series)
        print(f'<text x="12" y="{y+17}">{case} / {name}</text><rect x="207" y="{y}" width="{length}" height="24" fill="{color}"/><text x="{218+length}" y="{y+17}">{rate:.0f}</text>',file=f)
    print("</svg>",file=f)
