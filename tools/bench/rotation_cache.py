"""Compare fresh, inherited and retagged root slots on the same trace."""
import csv
from itertools import permutations
import os
import subprocess
import sys
import tempfile
from point_trace import mixed_keys

old, new, output = sys.argv[1:]
env={k:v for k,v in os.environ.items() if not k.startswith("PC_")}
env.update(PC_PRIME_SPARE="1",PC_POINT_STATS="1")
orders=list(permutations(["fresh","inherit","retag"]))
with open(output,"w") as stream:
    out=csv.writer(stream,lineterminator="\n")
    out.writerow("round,width,plan,epoch,age,hits,misses,evictions,pages,bytes,write_ns,batch_ns,points_ns".split(","))
    for seed in range(12):
        for width in ((19,99) if seed%2==0 else (99,19)):
            seq=list(mixed_keys(seed,width))
            for plan in orders[seed%6]:
                with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as d:
                    run=subprocess.run([old if plan=="inherit" else new,"move",d,str(width),"points"],
                        env=env if plan=="fresh" else env|{"PC_INHERIT":"1"},
                        input=" ".join(map(str,seq)),capture_output=True,text=True,timeout=120,check=True)
                lines=run.stdout.splitlines()
                assert len(lines)==129
                stats=iter(run.stderr.splitlines())
                pending=set()
                epoch=age=0
                for step,k in enumerate(seq[::width+1],1):
                    if len(pending)==32 and k not in pending:
                        pending.clear()
                        epoch+=1
                        age=0
                        prev=[0,0,0]
                    pending.add(k)
                    age+=1
                    if not epoch:
                        continue
                    h,m,e,p,b=map(int,next(stats).split(","))
                    delta=[x-y for x,y in zip((h,m,e),prev)]
                    prev=[h,m,e]
                    if epoch==1:
                        continue
                    w,t,*points=map(int,lines[step].split(","))
                    assert min(delta)>=0 and p<=4096 and b<=4<<20
                    assert len(points)==width and t>=sum(points)
                    out.writerow([seed+1,width,plan,epoch,age,*delta,p,b,w,t," ".join(map(str,points[1:]))])
                assert next(stats,None) is None and epoch==3
                stream.flush()
