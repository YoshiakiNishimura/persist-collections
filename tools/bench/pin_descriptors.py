"""Shift starting descriptor count, alternating baseline and candidate on ext4."""
import csv
import os
import subprocess
import sys
import tempfile
from contextlib import ExitStack

old,new,out=sys.argv[1:]
with open(out,"w") as f:
    writer=csv.writer(f,lineterminator="\n")
    writer.writerow("round,extra,mode,read_ns,drop_ns,pins_ns".split(","))
    for i in range(8):
        for extra in ([0,12,24] if i%2==0 else [24,12,0]):
            with ExitStack() as stack:
                files=[stack.enter_context(open(os.devnull,"rb")).fileno() for _ in range(extra)]
                pair=[("before",old),("after",new)]
                for mode,binary in (pair if (i//2)%2==0 else pair[::-1]):
                    with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d:
                        cmd=[binary,d,"shared","128","32"]
                        log=subprocess.check_output(cmd,pass_fds=files,text=True,timeout=90)
                        _,_,read,drop,*pins=map(int,log.strip().split(","))
                        assert len(pins)==32
                        writer.writerow([i+1,extra,mode,read,drop," ".join(map(str,pins))])
                        f.flush()
