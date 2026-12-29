"""Compare old/new ordered point cores on the same pinned workload."""
import csv
import os
import subprocess
import sys
import tempfile

old, new, out = sys.argv[1:]
env = dict(os.environ, PC_HISTORY_LIMIT=str(os.sysconf("SC_PAGE_SIZE")))
with open(out, "w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow("round,core,wall_ns,retries,p50_ns,p99_ns,max_ns,groups".split(","))
    for i in range(8):
        pair = [("old",old),("new",new)]
        for label,binary in (pair if i%2 == 0 else pair[::-1]):
            with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as tmp:
                p = subprocess.run([binary,"pinned-group",tmp,"hot","4"],env=env,
                                   text=True,capture_output=True,check=True,timeout=120)
                w.writerow([i+1,label,*p.stdout.strip().split(","),int(p.stderr)])
