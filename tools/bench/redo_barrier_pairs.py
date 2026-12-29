"""Same 128 independent inserts, one barrier per key or one per group."""
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile

binary, out = sys.argv[1:]
env = {k:v for k,v in os.environ.items() if not k.startswith("PC_")}
env.update(PC_INSERT_DETAIL="1", PC_REDO_KEYS="128", PC_INSERT_COUNT="128")
with Path(out).open("w") as f:
    w = csv.writer(f,lineterminator="\n")
    w.writerow(["engine","run","elapsed_ns","drain_ns","open_ns","last_ack_ns","file_bytes"])
    for i in range(16):
        sizes = []
        for width in ([1,128] if i%2==0 else [128,1]):
            with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as d:
                log = subprocess.check_output([binary,"redo",d,str(width),"insert"],
                                              env=env,text=True,timeout=180).splitlines()
                wall, drain, reopen = map(int, log[0].split(","))
                times = list(map(int, log[1:]))
                assert len(times)*width==128 and wall>=sum(times)+drain
                sizes.append(sum(p.stat().st_size for p in Path(d).rglob("*") if p.is_file()))
                w.writerow(["single" if width==1 else "group",i+1,wall,drain,reopen,times[-1],sizes[-1]])
                f.flush()
        assert sizes[0]==sizes[1]
