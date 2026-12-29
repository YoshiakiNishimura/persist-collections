"""Compare range delivery and admission independently, in mirrored random blocks."""
import csv
import itertools
import os
import random
import subprocess
import sys
import tempfile

binary, output = sys.argv[1:]
rng = random.Random(346)
cases = list(itertools.product(["partition","shared"], ["none","gate","feedback"], ["vec","direct","default"]))
with open(output, "w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow("round,position,keys,policy,scan,wall_ns,retries,p50_ns,p99_ns,max_ns,groups,blocked,gather_ns".split(","))
    for i in range(10):
        if i%2 == 0:
            rng.shuffle(cases)
        for j,(keys,policy,scan) in enumerate(cases if i%2==0 else reversed(cases)):
            env = {k:v for k,v in os.environ.items() if not k.startswith("PC_")}
            env.update(PC_PIN="1", PC_CAPTURE="one", PC_HISTORY_LIMIT=str(os.sysconf("SC_PAGE_SIZE")),
                       PC_CERTIFY_US="180", PC_ADAPT_WINDOW="1", PC_DEFER_CONFLICT="1",
                       PC_RANGE_WIDTH="1024", PC_CERT_STATS="1")
            if policy != "none":
                env.update(PC_ADMISSION="1", PC_FEEDBACK="on" if policy=="feedback" else "off")
            if scan != "vec":
                env["PC_MVCC_SCAN"] = scan
            with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as tmp:
                run = subprocess.run([binary,"history",tmp,keys,"4"],env=env,text=True,
                                     capture_output=True,timeout=120)
                if run.returncode:
                    raise RuntimeError(run.stderr)
                lines = run.stderr.splitlines()
                hist = list(map(int,lines[0].split(",")))
                assert len(hist)==8 and sum(k*c for k,c in enumerate(hist,1))==256
                blocked,gather = ("","") if policy=="none" else (lines[1].split(",")[1],lines[2])
                writer.writerow([i+1,j+1,keys,policy,scan,*run.stdout.strip().split(","),sum(hist),blocked,gather])
                f.flush()
