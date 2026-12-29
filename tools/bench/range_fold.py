"""Compare the same ordered RMW, with/without materialization and read-ahead."""
import csv
import itertools
import os
import subprocess
import sys
import tempfile

binary, out = sys.argv[1:3]
gather = sys.argv[3:] == ["gather"]
modes = ["during","drain","before"] if gather else ["vec","direct","ahead"]
summary = sys.argv[3:] == ["summary"]
orders = itertools.permutations(modes)
if summary:
    orders = [["before","summary"],["summary","before"]]*4
with open(out, "w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow("round,width,method,wall_ns,retries,p50_ns,p99_ns,max_ns,groups".split(","))
    for i, order in enumerate(orders):
        for width in ([4,4096,65536] if i%2 else [65536,4096,4]):
            for method in order:
                env = dict(os.environ, PC_PIN="1", PC_CERTIFY_US="180",
                           PC_HISTORY_LIMIT=str(os.sysconf("SC_PAGE_SIZE")), PC_FOLD_WIDTH=str(width))
                env.pop("PC_FOLD_AHEAD", None)
                env.pop("PC_GATHER_FIRST", None)
                env.pop("PC_SUMMARY",None)
                if method=="summary":
                    env["PC_SUMMARY"]="1"
                if method in ("drain","before","summary"):
                    env["PC_GATHER_FIRST"]="1"
                if method=="drain":
                    env["PC_CERTIFY_US"]="0"
                if method != "vec":
                    env["PC_FOLD_AHEAD"] = "0" if method=="direct" else str(16*1024)
                with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as tmp:
                    p = subprocess.run([binary,"ordered-range",tmp,"shared","4"],env=env,
                                       text=True,capture_output=True,timeout=180)
                    if p.returncode:
                        raise RuntimeError((width,method,p.stderr))
                    groups = int(p.stderr)
                    assert 64 <= groups <= 256
                    w.writerow([i+1,width,method,*p.stdout.strip().split(","),groups])
                    f.flush()
