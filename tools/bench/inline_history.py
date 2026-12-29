"""Alternating paired trials of a pinned history chain, one OS page budget."""
import csv
import os
import subprocess
import sys

binary, output = sys.argv[1:]
page = os.sysconf("SC_PAGE_SIZE")
with open(output, "w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow("round,limit,count,write_ns,validate_ns,gc_ns,compact_ns,arena_bytes,removed,sidecar_bytes,p50_ns,p99_ns,max_ns".split(","))
    for i in range(8):
        for limit in ([page, 0] if i % 2 else [0, page]):
            run = subprocess.run([binary, "--ignored", "--exact", "inline_cost", "--nocapture"],
                                 env=dict(os.environ, INLINE_LIMIT=str(limit)), capture_output=True,
                                 text=True, timeout=180)
            if run.returncode:
                raise RuntimeError(run.stderr[-800:])
            row, = [line.split("inline,", 1)[1].split(",") for line in run.stdout.splitlines() if "inline," in line]
            assert int(row[0]) == limit
            w.writerow([i+1, *row])
            f.flush()
