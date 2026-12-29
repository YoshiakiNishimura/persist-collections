"""Rotate three fault policies. Report child-wide minor/major faults once per trial."""
import csv
from itertools import permutations
import os
import resource
import subprocess
import sys
import tempfile
from point_trace import mixed_keys

env={k:v for k,v in os.environ.items() if not k.startswith("PC_")}
env.update(PC_PRIME_SPARE="1",PC_INHERIT="1",PC_FROZEN_MAP="1",PC_PREFAULT_BYTES=sys.argv[3])
orders=list(permutations(["lazy","inline","worker"]))
with open(sys.argv[2],"w") as stream:
    out=csv.writer(stream,lineterminator="\n")
    out.writerow("round,width,policy,budget,minor,major,step,epoch,age,setup_ns,write_ns,batch_ns,drain_ns,points_ns".split(","))
    for seed in range(24):
        for width in ((19,99) if seed%2==0 else (99,19)):
            seq=list(mixed_keys(seed,width))
            for mode in orders[seed%6]:
                with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as path:
                    before=resource.getrusage(resource.RUSAGE_CHILDREN)
                    proc=subprocess.run([sys.argv[1],"move",path,str(width),"points"],
                        env=env if mode=="lazy" else env|{"PC_PREFAULT":mode},
                        input=" ".join(map(str,seq)),capture_output=True,text=True,
                        timeout=120,check=True)
                    after=resource.getrusage(resource.RUSAGE_CHILDREN)
                lines=proc.stdout.splitlines()
                assert len(lines)==129 and not proc.stderr
                setup,drain=map(int,lines[0].split(","))
                pending=set()
                epoch=age=0
                for i,key in enumerate(seq[::width+1],1):
                    if len(pending)==32 and key not in pending:
                        pending.clear()
                        epoch+=1
                        age=0
                    pending.add(key)
                    age+=1
                    write,batch,*reads=map(int,lines[i].split(","))
                    assert len(reads)==width and batch>=sum(reads)
                    out.writerow([seed+1,width,mode,sys.argv[3],after.ru_minflt-before.ru_minflt,
                        after.ru_majflt-before.ru_majflt,i,epoch,age,setup,write,batch,drain," ".join(map(str,reads))])
                assert epoch==3
                stream.flush()
