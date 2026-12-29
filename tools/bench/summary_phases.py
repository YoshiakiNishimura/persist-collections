"""Run four strategies in rotated and reversed order; preserve controller state."""
import csv
import os
import subprocess
import sys
import tempfile

binary, out = sys.argv[1:3]
modes = ["scan", "auto", "stable", "delta"]
if sys.argv[-1] == "slide":
    modes = ["delta","stable","slide","stable-slide"]
sweep = sys.argv[3:] == ["overlap"]
if sweep:
    modes = ["delta", "slide"]
with open(out, "w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow("round,mode,phase,wall_ns,p50_ns,p99_ns,groups,scans,incremental,switches".split(","))
    for i in range(8):
        j = (i//2) % len(modes)
        order = modes[j:] + modes[:j]
        for mode in (order if i%2==0 else order[::-1]):
            with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as tmp:
                result = subprocess.check_output([binary,tmp,mode,"16","5",*sys.argv[3:]],text=True,timeout=90)
                lines = result.strip().splitlines()
                assert len(lines)==(7 if sweep else 5)
                for line in lines:
                    data = line.split(",")
                    if data[0]=="changing" and mode=="stable":
                        assert int(data[-2])==0 and int(data[-3])==128
                    if mode=="slide":
                        assert data[-4]==data[-3]
                    writer.writerow([i+1,mode,*data])
                f.flush()
