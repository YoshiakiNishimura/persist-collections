"""Aligned atomic batches with variable checkpoint intervals and identical images."""
import csv
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

rust, native, dest, *opts = sys.argv[1:]
size, total = 4096, 1 << 20
plans = ["dense", "full", "sqlite", "redb", "rocksdb", "lmdb"]
if opts == ["pipeline"]:
    plans[0] = "pipeline"
capacity = opts == ["capacity"]
coalesce = capacity or opts == ["coalesce"]
if coalesce:
    plans[0] = "coalesce"
if capacity:
    plans[1] = "capacity"
with open(dest, "w") as f:
    out = csv.writer(f,lineterminator="\n")
    out.writerow("seed,position,plan,width,epoch,op,key,ns,prime_ns,checkpoint_ns,blocks".split(",") + (["rss_kib","published"] if coalesce else []))
    for seed in range(12):
        rng = random.Random(seed+421)
        initial = rng.randbytes(total)
        image = bytearray(initial)
        counts = [8,32,96]*2
        rng.shuffle(counts)
        trace = []
        for epoch,count in enumerate(counts):
            for j,k in enumerate(rng.sample(range(0,256,8),count//8)):
                v = rng.randbytes(size*8)
                trace.append((epoch,j,k,v))
                image[k*size:(k+8)*size] = v
        order = [0,1,5,2,4,3]
        for position,i in enumerate(order if seed<6 else reversed(order)):
            plan = plans[(i+seed)%6]
            pc = plan in ("capacity","coalesce","pipeline","dense","full")
            for width in (4,8)[::1 if seed%2 else -1]:
                data = bytearray(initial)
                seq = []
                for epoch,j,k,v in trace:
                    for offset in range(0,8,width):
                        key = k+offset
                        seq.append((epoch,(8*j+offset)//width,key))
                        data.extend((key if pc else key*size).to_bytes(8,"little"))
                        data.extend(v[offset*size:(offset+width)*size])
                with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d:
                    if pc:
                        cmd = [Path(rust)/"forecast",plan,d,",".join(str(c//width) for c in counts),"0",str(width)]
                    else:
                        exe = native if plan in ("rocksdb","lmdb") else Path(rust)/"blob_patch"
                        cmd = [exe,plan,d,str(size),str(total),str(width*size)]
                    p = subprocess.run(["/usr/bin/time","-f","%O %M",*cmd],input=data,capture_output=True,timeout=120)
                    if p.returncode:
                        raise RuntimeError((seed,plan,p.stderr))
                    blocks,rss = map(int,p.stderr.split())
                    if subprocess.check_output(cmd,input=b"",timeout=120)!=image:
                        raise RuntimeError((seed,plan,width,"reopen mismatch"))
                    for (epoch,op,key),line in zip(seq,p.stdout.decode().splitlines(),strict=True):
                        prime,ck,ns = map(int,line.split(",")[2:]) if pc else (0,0,int(line))
                        out.writerow([seed,position,plan,width,epoch,op,key,ns,prime if not op else 0,
                                      ck if not op else 0,blocks] + ([rss,int(pc and not op and (plan=="full" or epoch==5 or (plan=="coalesce" and line.split(",")[1]=="1")))] if coalesce else []))
                    f.flush()
