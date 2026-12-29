"""Alternate grouped MVCC with and without advisory scheduling."""
import csv
import itertools
import os
import subprocess
import sys
import tempfile

binary, output = sys.argv[1:3]
feedback = sys.argv[3:] == ["feedback"]
cases = list(itertools.product([4,8], [64,1024], ["partition","shared"]))
with open(output, "w") as f:
    writer = csv.writer(f, lineterminator="\n")
    fields = "round,clients,width,keys,gate,wall_ns,retries,p50_ns,p99_ns,max_ns,probes,blocked,peak,b1,b2,b3,b4,b5,b6,b7,b8".split(",")
    if feedback:
        fields[4]="feedback"
        fields.append("gather_ns")
    writer.writerow(fields)
    for i in range(6):
        order = cases[i:] + cases[:i]
        for n,width,keys in (order if i%2 == 0 else order[::-1]):
            for gate in (i%2, 1-i%2):
                env = {k:v for k,v in os.environ.items() if not k.startswith("PC_")}
                env.update(PC_PIN="1", PC_CAPTURE="one", PC_HISTORY_LIMIT=str(os.sysconf("SC_PAGE_SIZE")),
                           PC_CERTIFY_US="180", PC_ADAPT_WINDOW="1", PC_DEFER_CONFLICT="1",
                           PC_RANGE_WIDTH=str(width), PC_CERT_STATS="1")
                if feedback:
                    env["PC_FEEDBACK"]="on" if gate else "off"
                if gate or feedback:
                    env["PC_ADMISSION"] = "1"
                with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as tmp:
                    run = subprocess.run([binary,"history",tmp,keys,str(n)],env=env,text=True,
                                         capture_output=True,timeout=120)
                    if run.returncode:
                        raise RuntimeError(run.stderr)
                    lines = run.stderr.splitlines()
                    hist = list(map(int,lines[0].split(",")))
                    stats = list(map(int,lines[1].split(","))) if gate or feedback else [0]*3
                    assert len(hist)==8 and sum(j*c for j,c in enumerate(hist,1))==256
                    assert len(stats)==3 and stats[2]<=n
                    writer.writerow([i+1,n,width,keys,gate,*run.stdout.strip().split(","),*stats,*hist,*([int(lines[2])] if feedback else [])])
                    f.flush()
