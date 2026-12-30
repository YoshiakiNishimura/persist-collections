"""Matched binary puts across five engines. Run on one CPU, TMPDIR on ext4."""
import csv
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time

rust, native, dest, *opts = sys.argv[1:]
size, total = 4096, 1 << 20
plans = ["warm_peak", "dense", "sqlite", "redb", "rocksdb", "lmdb"]
if opts == ["spare"]:
    plans = ["full","half"] + plans
width = len(plans)
with open(dest, "w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow("seed,position,plan,epoch,op,key,prime_ns,checkpoint_ns,ns,rss_kib,out_blocks,allocated,reopen_ns".split(","))
    for seed in range(2*width):
        rng = random.Random(seed+412)
        image = bytearray(rng.randbytes(total))
        streams = [image.copy(), image.copy()]
        counts = [8, 32, 96] * 2
        rng.shuffle(counts)
        sequence = []
        for epoch, count in enumerate(counts):
            for op, key in enumerate(rng.sample(range(256), count)):
                sequence.append((epoch,op,key))
                val = rng.randbytes(size)
                for data, addr in zip(streams,(key,key*size)):
                    data.extend(addr.to_bytes(8, "little")+val)
                image[key*size:(key+1)*size] = val
        order = [0,1,5,2,4,3] if width==6 else [0,1,7,2,6,3,5,4]
        for position,i in enumerate(order if seed<width else reversed(order)):
            idx = (seed+i)%width
            plan = plans[idx]
            pc = idx < width-4
            with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d:
                if pc:
                    cmd = [Path(rust)/"forecast",plan,d,",".join(map(str,counts)),"0"]
                else:
                    cmd = [native if idx >= width-2 else Path(rust)/"blob_patch",plan,d,str(size),str(total),str(size)]
                p = subprocess.run(["/usr/bin/time","-f","%M %O",*cmd],input=streams[0 if pc else 1],
                                   capture_output=True,timeout=120)
                if p.returncode:
                    raise RuntimeError((seed,plan,p.stderr))
                rss, blocks = map(int,p.stderr.split())
                allocated = sum(path.stat().st_blocks*512 for path in Path(d).rglob("*") if path.is_file())
                t = time.perf_counter_ns()
                actual = subprocess.check_output(cmd,input=b"",timeout=120)
                elapsed = time.perf_counter_ns()-t
                if actual != image:
                    raise RuntimeError((seed,plan,"reopen mismatch"))
                for (epoch,op,key),line in zip(sequence,p.stdout.decode().splitlines(),strict=True):
                    prime, ck, ns = map(int,line.split(",")[2:]) if pc else (0,0,int(line))
                    writer.writerow([seed,position,plan,epoch,op,key,prime if op==0 else 0,ck if op==0 else 0,
                                     ns,rss,blocks,allocated,elapsed])
                f.flush()
