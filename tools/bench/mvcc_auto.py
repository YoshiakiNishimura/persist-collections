"""Balance client count, workload and plan for the same 256 operations."""
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile

exe,dest=sys.argv[1:]
root=Path(os.environ["TMPDIR"]).resolve()
if str(root).startswith("/mnt/"):
    raise ValueError("native TMPDIR required")
cases=[(n,mode) for n in (2,4,8) for mode in ("partition","shared")]
plans=["history","ordered-range","auto-range"]
page=os.sysconf("SC_PAGE_SIZE")
env={k:v for k,v in os.environ.items() if not k.startswith("PC_")}
env.update(PC_CAPTURE="one",PC_HISTORY_LIMIT=str(page),PC_ADMISSION="1",PC_FEEDBACK="on",
           PC_CERTIFY_US="180",PC_ADAPT_WINDOW="1",PC_DEFER_CONFLICT="1",PC_MVCC_SCAN="default",
           PC_GATHER_FIRST="1",PC_PLAN="delta",PC_FOLD_AHEAD=str(4*page),PC_PIN="1",PC_RANGE_WIDTH="64")
with open(dest,"w") as f:
    out=csv.writer(f,lineterminator="\n")
    out.writerow("round,position,clients,case,plan,selected,planning_ns,wall_ns,retries,p50_ns,p99_ns,max_ns".split(","))
    for seed in range(6):
        for n,mode in cases[seed:]+cases[:seed]:
            order=plans[seed%3:]+plans[:seed%3]
            for pos,p in enumerate(order if seed<3 else reversed(order)):
                with tempfile.TemporaryDirectory(dir=root) as d:
                    r=subprocess.run([exe,p,d,mode,str(n)],env=env,text=True,capture_output=True,timeout=180)
                    if r.returncode:
                        raise RuntimeError((seed,n,mode,p,r.stderr))
                    selected,ns=("GroupedMvcc" if p=="history" else "Ordered"),0
                    if p=="auto-range":
                        selected,ns=r.stderr.splitlines()[0].split(",")
                        if selected!=("Ordered" if mode=="shared" else "GroupedMvcc"):
                            raise ValueError(r.stderr)
                    stats=list(map(int,r.stdout.strip().split(",")))
                    if len(stats)!=5 or not 0<stats[2]<=stats[3]<=stats[4]<=stats[0]:
                        raise ValueError(stats)
                    out.writerow([seed,pos,n,mode,p,selected,ns,*stats])
                    f.flush()
