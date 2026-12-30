"""Synchronous contiguous groups. Redo is prefix-durable, not an atomic batch."""
import csv
import itertools
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

rust, native, dest, *opts = sys.argv[1:]
atomic = opts == ["atomic"]
size, total = 4096, 1 << 20
plans = ["pc", "dense", "sqlite", "redb", "rocksdb", "lmdb"]
if atomic:
    plans[1] = "atomic"
orders = list(itertools.permutations([1,4,8]))
with open(dest, "w") as f:
    out = csv.writer(f, lineterminator="\n")
    out.writerow("seed,position,plan,width,group,key,ns,prime_ns,drain_ns,blocks".split(","))
    for seed in range(12):
        rng = random.Random(417+seed)
        initial = rng.randbytes(total)
        image = bytearray(initial)
        keys = []
        for start in rng.sample(range(0,total//size,8),12):
            keys.extend(range(start,start+8))
            image[start*size:(start+8)*size] = rng.randbytes(8*size)
        order = [0,1,5,2,4,3]
        for position, i in enumerate(order if seed<6 else reversed(order)):
            plan = plans[(i+seed)%6]
            for width in orders[seed%6 if atomic else (position+seed)%6]:
                dense = plan in ("dense","atomic")
                data = bytearray(initial)
                for k in keys[::width]:
                    data.extend((k if dense else k*size).to_bytes(8,"little"))
                    data.extend(image[k*size:(k+width)*size])
                with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d:
                    binary = Path(rust)/("blob_commit" if dense else "blob_patch")
                    exe = native if plan in ("rocksdb","lmdb") else binary
                    args = ["0","96",str(width)] if dense else [str(width*size)]
                    cmd = [exe,plan,d,str(size),str(total),*args]
                    p = subprocess.run(["/usr/bin/time","-f","%O",*cmd], input=data, capture_output=True, timeout=120)
                    if p.returncode:
                        raise RuntimeError((seed,plan,width,p.stderr))
                    times = p.stdout.decode().splitlines()
                    prime = drain = 0
                    if dense:
                        drain, _, _, prime = map(int,times.pop(0).split(","))
                    if subprocess.check_output(cmd,input=b"",timeout=120)!=image:
                        raise RuntimeError((seed,plan,width,"mismatch"))
                    for j,(key,ns) in enumerate(zip(keys[::width],times,strict=True)):
                        out.writerow([seed,position,plan,width,j,key,int(ns),prime,drain,int(p.stderr)])
                    f.flush()
