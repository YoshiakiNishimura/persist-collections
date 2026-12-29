"""Interleave identical write/read traces with and without first-byte priming."""
import csv
import os
import subprocess
import sys
import tempfile
from point_trace import mixed_keys

env={k:v for k,v in os.environ.items() if not k.startswith("PC_")}
with open(sys.argv[2],"w") as stream:
    out=csv.writer(stream,lineterminator="\n")
    out.writerow("round,width,prime,step,rotation,setup_ns,write_ns,batch_ns,drain_ns".split(","))
    for seed in range(12):
        for width in ((1,19,99) if seed%2==0 else (99,19,1)):
            seq=list(mixed_keys(seed,width))
            for prime in ((0,1) if (seed//2)%2==0 else (1,0)):
                with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as path:
                    proc=subprocess.run([sys.argv[1],"move",path,str(width),"points"],
                        env=env|({"PC_PRIME_SPARE":"1"} if prime else {}),
                        input=" ".join(map(str,seq)),capture_output=True,text=True,
                        timeout=120,check=True)
                lines=proc.stdout.splitlines()
                assert len(lines)==129 and not proc.stderr
                setup,drain=map(int,lines[0].split(","))
                pending=set()
                for i,key in enumerate(seq[::width+1],1):
                    rotate=len(pending)==32 and key not in pending
                    if rotate:
                        pending.clear()
                    pending.add(key)
                    write,batch,*reads=map(int,lines[i].split(","))
                    assert len(reads)==width and batch>=sum(reads)
                    out.writerow([seed+1,width,prime,i,int(rotate),setup,write,batch,drain])
                stream.flush()
