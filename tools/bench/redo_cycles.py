"""Linux, run with a native TMPDIR and paths to release five and output CSV."""
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile

binary, output = sys.argv[1:3]
engines = ["redo", "pipeline"] if "--pipeline" in sys.argv else ["pc", "redo"]
with open(output, "w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow("engine,pair,final_ns,reopen_ns,max_ns,wall_ns,view_ns,probe_ns,write_ns,p50_ns,p99_ns,rss_kib,bytes".split(","))
    for i in range(7):
        for engine in (engines[::-1] if i % 2 else engines):
            with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d:
                env = dict(os.environ, PC_REDO_KEYS="64", PC_ANCHOR_DATA="1")
                p = subprocess.run(["/usr/bin/time", "-f", "%M", binary, engine, d, "9"],
                                   env=env, text=True, capture_output=True)
                if p.returncode:
                    raise RuntimeError(p.stderr)
                size = sum(x.stat().st_size for x in Path(d).rglob("*") if x.is_file())
                values = p.stdout.strip().split(",")
                assert len(values) == 9
                writer.writerow([engine, i, *values, int(p.stderr.strip()), size])
                f.flush()
