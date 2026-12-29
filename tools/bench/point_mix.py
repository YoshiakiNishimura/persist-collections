"""One fixed trace per round. Every engine gets every position twice."""
import csv
import os
import random
import subprocess
import sys
import tempfile

rust, native, out = sys.argv[1:]
plans = ["plain", "lmdb", "redb", "branch", "sqlite", "rocksdb"]
env = {k:v for k,v in os.environ.items() if not k.startswith("PC_")}
with open(out, "w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow("round,width,engine,setup_ns,drain_ns,step,write_ns,batch_ns,points_ns".split(","))
    for i in range(2*len(plans)):
        shift = i % len(plans)
        order = plans[shift:] + plans[:shift]
        if i >= len(plans):
            order.reverse()
        for width in ([19,99] if i%2==0 else [99,19]):
            rand = random.Random(i)
            trace = []
            for j in range(128):
                trace.append(((j*79+17)%128)*128)
                trace.extend([rand.randrange(16384) for _ in range(99)][:width])
            payload = " ".join(map(str, trace))
            for plan in order:
                binary = native if plan in ("lmdb","rocksdb") else rust
                with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as tmp:
                    log = subprocess.check_output([binary,plan,tmp,str(width),"points"],
                        env=env,text=True,input=payload,timeout=120).splitlines()
                    assert len(log)==129
                    setup, drain = map(int,log[0].split(","))
                    for j,line in enumerate(log[1:]):
                        w,b,*times = map(int,line.split(","))
                        assert len(times)==width and b>=sum(times) and w>0 and min(times)>=0
                        writer.writerow([i+1,width,plan,setup,drain,j+1,w,b," ".join(map(str,times))])
                    f.flush()
