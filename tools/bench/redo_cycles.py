"""Linux, run with a native TMPDIR and paths to release five and output CSV."""
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile

binary, output = sys.argv[1:3]
engines = ["redo", "pipeline"] if "--pipeline" in sys.argv else ["pc", "redo"]
if "--prepared" in sys.argv:
    engines = ["pipeline", "prepared"]
phase = "--phases" in sys.argv
with open(output, "w") as f:
    writer = csv.writer(f, lineterminator="\n")
    prefix = ["engine", "pair"] + (["rotate50_ns","rotate_max_ns","rotate_total_ns"] if phase else [])
    writer.writerow(prefix + "final_ns,reopen_ns,max_ns,wall_ns,view_ns,probe_ns,write_ns,p50_ns,p99_ns,rss_kib,bytes".split(","))
    for i in range(7):
        for engine in (engines[::-1] if i % 2 else engines):
            with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d:
                env = dict(os.environ, PC_REDO_KEYS="64", PC_ANCHOR_DATA="1")
                env.pop("PC_PREPARE", None)
                env.pop("PC_PHASE", None)
                if phase:
                    env["PC_PHASE"]="1"
                mode = engine
                if engine == "prepared":
                    env["PC_PREPARE"] = "1"
                    mode = "pipeline"
                p = subprocess.run(["/usr/bin/time", "-f", "%M", binary, mode, d, "9"],
                                   env=env, text=True, capture_output=True)
                if p.returncode:
                    raise RuntimeError(p.stderr)
                size = sum(x.stat().st_size for x in Path(d).rglob("*") if x.is_file())
                values = p.stdout.strip().split(",")
                assert len(values) == (12 if phase else 9)
                writer.writerow([engine, i, *values, int(p.stderr.strip()), size])
                f.flush()
