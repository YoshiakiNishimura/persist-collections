"""Read tails by distance to fixed-log switches. First point is own-write."""
import csv
import sys
from collections import defaultdict
from statistics import median
from point_trace import mixed_keys

samples=defaultdict(list)
with open(sys.argv[1]) as f:
    for row in csv.DictReader(f):
        samples[row["engine"],int(row["width"]),int(row["round"])].append(row)

def quantile(times,q):
    return sorted(times)[(q*len(times)-1)//1000]/1000

for width in (19,99):
    for engine in ("inherit" if ("inherit",width,1) in samples else "move","mapping" if ("mapping",width,1) in samples else "prime","redb"):
        groups=defaultdict(list)
        for seed in range(12):
            trace=list(mixed_keys(seed,width))
            rows=samples[engine,width,seed+1]
            assert len(rows)==128
            phases=defaultdict(list)
            pending=set()
            epoch=age=0
            for row,key in zip(rows,trace[::width+1]):
                if len(pending)==32 and key not in pending:
                    pending.clear()
                    epoch+=1
                    age=0
                pending.add(key)
                age+=1
                if epoch<2:
                    continue
                phase="first4" if age<=4 else "later"
                phases[phase].extend(map(int,row["points_ns"].split()[1:]))
            assert epoch==3
            for phase,times in phases.items():
                groups[phase].append([quantile(times,q) for q in (500,990,999)])
        for phase,group in groups.items():
            print(f"|{width} / {engine} / {phase}|"+'|'.join(f"{median(x):.2f}" for x in zip(*group))+"|")
