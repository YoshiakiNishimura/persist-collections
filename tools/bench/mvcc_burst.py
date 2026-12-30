"""Compare initial deadline, longer deadline and demand-triggered extension."""
import csv
import itertools
import os
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(os.environ["TMPDIR"]).resolve()
assert not str(root).startswith("/mnt/")
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow("round,position,clients,case,plan,wall_ns,retries,p50_ns,p99_ns,max_ns,groups,full,gather_ns,blocked".split(","))
for trial, order in enumerate(itertools.permutations(["initial", "long", "burst"])):
    for clients, case in [(8,"partition"), (4,"partition"), (8,"shared")]:
        for pos, plan in enumerate(order):
            env = {k:v for k,v in os.environ.items() if not k.startswith("PC_")}
            env.update(PC_PIN="1", PC_STREAM="1", PC_RANGE_WIDTH="64",
                       PC_HISTORY_LIMIT=str(os.sysconf("SC_PAGE_SIZE")), PC_CAPTURE="one",
                       PC_CERTIFY_US="1000" if plan == "long" else "180",
                       PC_ADAPT_WINDOW="1", PC_DEFER_CONFLICT="1", PC_ADMISSION="1",
                       PC_FEEDBACK="on", PC_CERT_STATS="1")
            if plan == "burst":
                env["PC_BURST_US"] = "1000"
            with tempfile.TemporaryDirectory(dir=root) as d:
                res = subprocess.run([sys.argv[1],"history",d,case,str(clients)], env=env,
                                     capture_output=True, text=True, timeout=180)
                if res.returncode:
                    raise RuntimeError(res.stderr)
                hist, gate, elapsed = res.stderr.strip().splitlines()
                counts = list(map(int, hist.split(",")))
                assert sum(i*v for i,v in enumerate(counts,1)) == 256
                stats = list(map(int, res.stdout.strip().split(",")))
                assert len(stats)==5 and 0 < stats[2] <= stats[3] <= stats[4] <= stats[0]
                out.writerow([trial,pos,clients,case,plan,*stats,sum(counts),counts[clients-1],
                              int(elapsed),int(gate.split(",")[1])])
                sys.stdout.flush()
