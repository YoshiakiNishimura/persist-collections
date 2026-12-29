"""One fixed trace per round. Every engine gets every position twice."""
import csv
import os
import random
import subprocess
import sys
import tempfile

rust, native, out = sys.argv[1:4]
mapping = sys.argv[4:]==["mapping"]
inherit = mapping or sys.argv[4:]==["inherit"]
prime = inherit or sys.argv[4:]==["prime"]
skew = prime or sys.argv[4:]==["skew"]

from point_trace import mixed_keys

reuse = sys.argv[4:]==["reuse"]
cache = reuse or sys.argv[4:]==["cache"]
plans = ["plain", "lmdb", "redb", "branch", "sqlite", "rocksdb"]
if skew:
    plans[3] = "move"
    if prime:
        plans[0] = "prime"
        if inherit:
            plans[3] = "inherit"
            if mapping:
                plans[0] = "mapping"
env = {k:v for k,v in os.environ.items() if not k.startswith("PC_")}
if cache:
    plans = ["plain","frozen","lmdb","branch","hot","redb"]
    if reuse:
        plans=["frozen","keep","carry","hot","reuse","move"]
    env["PC_POINT_STATS"]="1"
with open(out, "w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow("round,width,engine,setup_ns,drain_ns,step,write_ns,batch_ns,points_ns".split(",") + ("hits,misses,evictions,pages,bytes".split(",") if cache else []))
    for i in range(2*len(plans)):
        shift = i % len(plans)
        order = plans[shift:] + plans[:shift]
        if i >= len(plans):
            order.reverse()
        widths = [1,19,99] if skew else [19,99]
        for width in (widths if i%2==0 else widths[::-1]):
            rand = random.Random(i)
            trace = []
            for j in range(128):
                trace.append(((j*79+17)%128)*128)
                trace.extend([rand.randrange(16384) for _ in range(99)][:width])
            if skew:
                trace = list(mixed_keys(i,width))
            payload = " ".join(map(str, trace))
            for plan in order:
                binary = native if plan in ("lmdb","rocksdb") else rust
                with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as tmp:
                    flags = {}
                    if plan in ("prime","inherit","mapping"):
                        flags["PC_PRIME_SPARE"]="1"
                    if plan in ("inherit","mapping"):
                        flags["PC_INHERIT"]="1"
                    if plan=="mapping":
                        flags["PC_FROZEN_MAP"]="1"
                    result = subprocess.run([binary,"move" if flags else plan,tmp,str(width),"points"],
                        env=env|flags,text=True,input=payload,timeout=120,check=True,capture_output=True)
                    log = result.stdout.splitlines()
                    metrics = result.stderr.splitlines()
                    if cache and plan not in ("redb","lmdb"):
                        assert len(metrics)==96
                    else:
                        assert not metrics, metrics
                    assert len(log)==129
                    setup, drain = map(int,log[0].split(","))
                    for j,line in enumerate(log[1:]):
                        w,b,*times = map(int,line.split(","))
                        assert len(times)==width and b>=sum(times) and w>0 and min(times)>=0
                        extra = [""]*5 if cache else []
                        if metrics and j>=32:
                            extra = list(map(int,metrics[j-32].split(",")))
                            assert len(extra)==5
                        writer.writerow([i+1,width,plan,setup,drain,j+1,w,b," ".join(map(str,times)),*extra])
                    f.flush()
