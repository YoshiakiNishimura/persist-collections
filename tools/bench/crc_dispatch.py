"""Run on one WSL CPU with matching before/after release binaries in TMPDIR."""
import csv
import os
from pathlib import Path
import random
import subprocess
import tempfile

root = Path(os.environ["TMPDIR"])
def bench(exe, name):
    return subprocess.check_output([root/exe,name,"--ignored","--nocapture","--test-threads=1"],text=True).splitlines()

with open(root/"crc419.csv","w") as f:
    out = csv.writer(f,lineterminator="\n")
    out.writerow("stage,round,bytes,width,fast,reps,ns".split(","))
    for line in bench("newtest419","crc32_dispatch_cpu"):
        if line.startswith("crc,"):
            _,size,r,fast,k,ns = line.split(",")
            if int(r):
                out.writerow(["crc",r,size,1,fast,k,ns])
    for run in range(4):
        for fast in (False,True)[::1 if run%2==0 else -1]:
            for line in bench("newtest419" if fast else "oldtest419","group_encoding_cpu"):
                if line.startswith("cpu,"):
                    _,size,n,r,ref,k,ns = line.split(",")
                    if int(r) and ref=="false":
                        out.writerow(["encode",run*12+int(r),size,n,str(fast).lower(),k,ns])
        f.flush()
with open(root/"sync419.csv","w") as f:
    out = csv.writer(f,lineterminator="\n")
    out.writerow("seed,width,fast,op,ns,prime_ns,checkpoint_ns".split(","))
    for seed in range(12):
        rng = random.Random(417+seed)
        initial = rng.randbytes(1<<20)
        image = bytearray(initial)
        keys = []
        for start in rng.sample(range(0,256,8),12):
            keys.extend(range(start,start+8))
            image[start*4096:(start+8)*4096] = rng.randbytes(8*4096)
        for width in (1,8)[::1 if (seed//2)%2==0 else -1]:
            data = bytearray(initial)
            for k in keys[::width]:
                data.extend(k.to_bytes(8,"little"))
                data.extend(image[4096*k:4096*(k+width)])
            for fast in (False,True)[::1 if seed%2==0 else -1]:
                with tempfile.TemporaryDirectory(dir=root) as d:
                    cmd = [root/("new419" if fast else "old419"),"dense",d,"4096",str(len(image)),"0","96",str(width)]
                    header,*times = subprocess.check_output(cmd,input=data,timeout=120).decode().splitlines()
                    ck,_,_,prime = header.split(",")
                    cmd[0] = root/("old419" if fast else "new419")
                    if len(times)*width != 96 or subprocess.check_output(cmd,input=b"",timeout=120)!=image:
                        raise RuntimeError((seed,width,fast))
                    for i,ns in enumerate(times):
                        out.writerow([seed,width,str(fast).lower(),i,ns,prime,ck])
                    f.flush()
