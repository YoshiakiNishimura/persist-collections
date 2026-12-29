"""Pair two strategies in fresh processes and reverse their order."""
import csv
import itertools
import os
import subprocess
import sys
import tempfile

binary, output = sys.argv[1:]
cases = list(itertools.product([128,4096,65536],[1,8,32]))
with open(output,"w") as f:
    writer=csv.writer(f,lineterminator="\n")
    writer.writerow("round,bytes,views,mode,before_kib,held_kib,read_ns,drop_ns,pins_ns".split(","))
    for i in range(6):
        for size,n in cases[i:]+cases[:i]:
            for mode in (["copy","shared"] if i%2==0 else ["shared","copy"]):
                with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d:
                    result=subprocess.check_output([binary,d,mode,str(size),str(n)],text=True,timeout=120)
                    a,b,r,t,*pins=map(int,result.strip().split(","))
                    assert len(pins)==n and min(pins)>0
                    writer.writerow([i+1,size,n,mode,a,b,r,t," ".join(map(str,pins))])
                    f.flush()
