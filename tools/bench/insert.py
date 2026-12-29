"""Single durable upserts on adjacent absent vs present keys. See five.py."""
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile

rust, native, output = sys.argv[1:]
engines = ["pc", "redb", "rocksdb", "sqlite", "lmdb"]
env = {k: v for k, v in os.environ.items() if not k.startswith("PC_")}
with open(output, "w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow("engine,mode,run,load_ns,get_ns,update_ns,commit50_ns,commit99_ns,bytes".split(","))
    for i in range(len(engines)):
        for name in engines[i:] + engines[:i]:
            for mode in (["insert", "overwrite"] if i % 2 else ["overwrite", "insert"]):
                binary = native if name in ("rocksdb", "lmdb") else rust
                with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as d:
                    metrics = subprocess.check_output([binary, name, d, "1", mode],
                                                       env=env, text=True, timeout=180)
                    size = sum(x.stat().st_size for x in Path(d).rglob("*") if x.is_file())
                    w.writerow([name, mode, i+1, *metrics.strip().split(","), size])
                    f.flush()
                    print(name, i+1, mode)
