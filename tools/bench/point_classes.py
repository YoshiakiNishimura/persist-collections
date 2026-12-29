"""Join deterministic cache-event replay to the original uninstrumented times."""
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from point_trace import mixed_keys

env={k:v for k,v in os.environ.items() if not k.startswith("PC_")}
env.update(PC_PRIME_SPARE="1",PC_POINT_CLASSES="1")
with Path("measurements/cache384.csv").open() as stream:
    source={(r["plan"],int(r["round"]),int(r["width"]),int(r["epoch"]),int(r["age"])):r
            for r in csv.DictReader(stream) if r["plan"]!="inherit"}
count=len(source)
with open(sys.argv[2],"w") as stream:
    writer=csv.writer(stream,lineterminator="\n")
    writer.writerow(["plan","round","width","epoch","age","classes"])
    for seed in range(12):
        for width in (19,99):
            seq=list(mixed_keys(seed,width))
            for plan in ("fresh","retag"):
                with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as d:
                    run=subprocess.run([sys.argv[1],"move",d,str(width),"points"],
                        env=env if plan=="fresh" else env|{"PC_INHERIT":"1"},
                        input=" ".join(map(str,seq)),capture_output=True,text=True,timeout=120,check=True)
                assert len(run.stdout.splitlines())==129
                stats=iter(run.stderr.splitlines())
                pending=set()
                epoch=age=0
                for step,k in enumerate(seq[::width+1]):
                    if len(pending)==32 and k not in pending:
                        sealed=pending
                        pending=set()
                        epoch+=1
                        age=0
                    pending.add(k)
                    age+=1
                    if not epoch:
                        continue
                    events=[tuple(map(int,next(stats).split(","))) for _ in range(width)]
                    if epoch==1:
                        continue
                    key=plan,seed+1,width,epoch,age
                    r=source.pop(key)
                    assert tuple(map(sum,zip(*events)))==(int(r["hits"]),int(r["misses"]))
                    labels=[]
                    for j,(h,m) in enumerate(events):
                        q=seq[step*(width+1)+1+j]
                        assert (h+m==0)==(q in pending or q in sealed)
                        labels.append("M" if m else "H" if h else "O")
                    assert labels[0]=="O"
                    writer.writerow([*key,"".join(labels[1:])])
                assert next(stats,None) is None and epoch==3
assert count and not source
