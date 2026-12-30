"""Identical counter RMW traces; one balanced six-plan rotation per workload."""
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile

rust,native,dest=sys.argv[1:4]
clients=int(sys.argv[4])
root=Path(os.environ["TMPDIR"]).resolve()
if str(root).startswith("/mnt/"):
    raise ValueError("Use WSL native storage")
plans=["grouped","admission","sqlite-wal","redb","lmdb","rocksdb"]
if sys.argv[5:]==["ordered"]:
    plans[:2]=["admission","ordered-range"]
with open(dest,"w") as f:
    out=csv.writer(f,lineterminator="\n")
    out.writerow("round,position,clients,case,plan,wall_ns,retries,p50_ns,p99_ns,max_ns".split(","))
    for seed in range(6):
        for case in ("shared","partition")[::1 if seed%2 else -1]:
            for pos,idx in enumerate([0,1,5,2,4,3]):
                p=plans[(seed+idx)%6]
                env={k:v for k,v in os.environ.items() if not k.startswith("PC_")}
                env.update(PC_PIN="1",PC_RANGE_WIDTH="64",PC_STREAM="1")
                adapter=p
                if p in ("grouped","admission"):
                    adapter="history"
                    env.update(PC_CAPTURE="one",PC_HISTORY_LIMIT=str(os.sysconf("SC_PAGE_SIZE")),
                               PC_CERTIFY_US="180",PC_ADAPT_WINDOW="1",PC_DEFER_CONFLICT="1",PC_MVCC_SCAN="default")
                    if p=="admission":
                        env.update(PC_ADMISSION="1",PC_FEEDBACK="on")
                if p=="ordered-range":
                    env.update(PC_GATHER_FIRST="1",PC_PLAN="delta",PC_FOLD_AHEAD=str(4*os.sysconf("SC_PAGE_SIZE")),PC_CERTIFY_US="180")
                exe=native if p in ("rocksdb","lmdb") else rust
                with tempfile.TemporaryDirectory(dir=root) as d:
                    result=subprocess.run([exe,adapter,d,case,str(clients)],env=env,text=True,capture_output=True,timeout=180)
                    if result.returncode:
                        raise RuntimeError((seed,p,case,result.stderr))
                    stats=list(map(int,result.stdout.strip().split(",")))
                    if len(stats)!=5 or not 0<stats[2]<=stats[3]<=stats[4]<=stats[0]:
                        raise ValueError(stats)
                    out.writerow([seed,pos,clients,case,p,*stats])
                    f.flush()
