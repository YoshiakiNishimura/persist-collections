"""Same aligned patches across KV adapters. Clean reopen in a separate process."""
import csv
import hashlib
import os
from pathlib import Path
import random
import resource
import subprocess
import sys
import tempfile

rust,native,dest=sys.argv[1:]
engines=["pc","sqlite","redb","rocksdb","lmdb"]
total=1<<20
patch=4096
steps=24
with open(dest,"w") as f:
    out=csv.writer(f,lineterminator="\n")
    out.writerow("round,engine,bytes,patch,chunk,sha256,final_bytes,output_blocks,op,offset,ns".split(","))
    for seed in range(10):
        rng=random.Random(seed+404)
        expected=bytearray(rng.randbytes(total))
        data=expected.copy()
        offsets=rng.sample(range(0,total,patch),steps)
        for pos in offsets:
            value=rng.randbytes(patch)
            data.extend(pos.to_bytes(8,"little")+value)
            expected[pos:pos+patch]=value
        digest=hashlib.sha256(data).hexdigest()
        for engine in engines[seed%5:]+engines[:seed%5]:
            for size in (total,patch)[::1 if seed%2 else -1]:
                with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d:
                    cmd=[native if engine in ("rocksdb","lmdb") else rust,engine,d,str(size),str(total),str(patch)]
                    before=resource.getrusage(resource.RUSAGE_CHILDREN).ru_oublock
                    times=list(map(int,subprocess.check_output(cmd,input=data,timeout=120).splitlines()))
                    blocks=resource.getrusage(resource.RUSAGE_CHILDREN).ru_oublock-before
                    footprint=sum(p.stat().st_size for p in Path(d).rglob("*") if p.is_file())
                    if len(times)!=steps or subprocess.check_output(cmd,input=b"",timeout=120)!=expected:
                        raise RuntimeError((seed,engine,size))
                    for i,(pos,ns) in enumerate(zip(offsets,times)):
                        out.writerow([seed,engine,total,patch,size,digest,footprint,blocks,i,pos,ns])
                    f.flush()
