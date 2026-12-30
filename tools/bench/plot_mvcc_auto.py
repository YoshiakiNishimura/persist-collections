import csv
from statistics import median as med
import sys

stem=sys.argv[1]
with open(stem+".csv") as f:
    data=list(csv.DictReader(f))
series=[]
with open(stem+"-summary.csv","w") as f:
    out=csv.writer(f,lineterminator="\n")
    out.writerow("clients,case,plan,rate_min,rate_median,rate_max,p50_ms,p99_ms,planning_ns,retries".split(","))
    for n in ("2","4","8"):
        for mode in ("partition","shared"):
            for plan in ("history","ordered-range","auto-range"):
                runs=[r for r in data if r["plan"]==plan and r["case"]==mode and r["clients"]==n]
                assert sorted(int(r["position"]) for r in runs)==[0,0,1,1,2,2]
                rate=[256e9/(int(r["wall_ns"])+int(r["planning_ns"])) for r in runs]
                row=[n,mode,plan,*(round(fn(rate)) for fn in (min,med,max)),
                     *(round(med(int(r[k+"_ns"]) for r in runs)/1e6,2) for k in ("p50","p99")),
                     med(int(r["planning_ns"]) for r in runs),sum(int(r["retries"]) for r in runs)]
                out.writerow(row)
                print(*row)
                series.append((n,mode,plan,med(rate)))
with open(stem+".svg","w") as f:
    print('<svg xmlns="http://www.w3.org/2000/svg" width="710" height="660"><rect width="100%" height="100%" fill="white"/><text x="12" y="24">Durable range transactions/s · median of six runs · includes planning</text>',file=f)
    for i,(n,mode,p,v) in enumerate(series):
        y=42+i*30+13*(i//3)
        color=["#506585","#ad6524","#00826a"][i%3]
        width=395*v/max(r[3] for r in series)
        print(f'<text x="12" y="{y+16}">{n} / {mode} / {p}</text><rect x="215" y="{y}" width="{width}" height="22" fill="{color}"/><text x="{225+width}" y="{y+16}">{v:.0f}</text>',file=f)
    print("</svg>",file=f)
