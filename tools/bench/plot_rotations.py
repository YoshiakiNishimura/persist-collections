"""PCR2 groups: floor(1 MiB / (32 KiB + positive framing)) = 31."""
import csv
import sys
from statistics import median

stem=sys.argv[1]
with open(stem+".csv") as f:
    data=list(csv.DictReader(f))
plans=list(dict.fromkeys(x["plan"] for x in data))[:2]+["redb"]
series=[]
for plan in plans:
    rows=[x for x in data if x["plan"]==plan]
    assert len(rows)==136*12
    times=[median(int(x["write_ns"])/1000 for x in rows if int(x["batch"])==b) for b in range(136)]
    series.append(times)
    print(plan,"first, subsequent, rotation (us)",*(round(median(int(x["write_ns"])/1000 for x in rows if low<=int(x["batch"])<high and bool(int(x["batch"])%31)==regular)) for low,high,regular in [(0,31,True),(31,136,True),(31,136,False)]))
    print("p99 reads by segment (ns)",end=" ")
    for j in range(5):
        reads=sorted(int(x[f"read{i}_ns"]) for x in rows if int(x["batch"])//31==j for i in range(72))
        print(reads[len(reads)*99//100],end=" ")
    print()
limit=(int(max(map(max,series)))//1000+1)*1000
with open(stem+"-rotations.svg","w") as f:
    print('<svg xmlns="http://www.w3.org/2000/svg" width="780" height="330"><rect width="100%" height="100%" fill="white"/><text x="12" y="23">Median atomic commit (µs) by batch · dotted lines mark PC rotations</text>',file=f)
    for n in range(0,limit+1,1000):
        y=287-n*220/limit
        print(f'<text x="8" y="{y+4}">{n}</text><path d="M56 {y}h700" stroke="#ddd"/>',file=f)
    for i in range(0,136,31):
        x=56+i*5
        print(f'<text x="{x}" y="310">{i+1}</text><path d="M{x} 67v220" stroke="#888" stroke-dasharray="3 4"/>',file=f)
    for i,(plan,times,color) in enumerate(zip(plans,series,["#ab431d","#00776a","#4559a1"])):
        pts=" ".join(f"{56+5*j},{287-t*220/limit:.2f}" for j,t in enumerate(times))
        print(f'<text x="{88+160*i}" y="51" fill="{color}">{plan}</text><polyline points="{pts}" stroke="{color}" fill="none" stroke-width="2"/>',file=f)
    print("</svg>",file=f)
