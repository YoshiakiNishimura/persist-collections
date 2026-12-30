"""Separate diagnostic run. Compare seed-only and seed plus 96 puts."""
from collections import Counter
import csv
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

rust, dest = sys.argv[1:]
with open(dest, "w") as f:
    out = csv.writer(f, lineterminator="\n")
    out.writerow(["engine", "puts", "syscall", "calls", "elapsed_us"])
    for engine in ("redo", "redb"):
        for ops in (0, 96):
            rng = random.Random(404)
            image = bytearray(rng.randbytes(1 << 20))
            data = image.copy()
            redo = engine == "redo"
            for key in rng.sample(range(256), 96)[:ops]:
                value = rng.randbytes(4096)
                data.extend((key if redo else key*4096).to_bytes(8, "little") + value)
                image[key*4096:(key+1)*4096] = value
            with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d, tempfile.NamedTemporaryFile() as log:
                cmd = [Path(rust)/("blob_commit" if redo else "blob_patch"), engine, d,
                       "4096", "1048576", "0" if redo else "4096"]
                subprocess.run(["strace", "-f", "-T", "-o", log.name, "-e",
                                "trace=write,pwrite64,fdatasync,fsync,ftruncate,msync", *cmd],
                               input=data, stdout=subprocess.DEVNULL, check=True)
                if subprocess.check_output(cmd, input=b"") != image:
                    raise RuntimeError(engine)
                calls, us = Counter(), Counter()
                for line in Path(log.name).read_text().splitlines():
                    if "+++ exited" in line:
                        continue
                    m = re.fullmatch(r"\d+\s+(\w+)\(.*\)\s+= \d+ <([0-9.]+)>", line)
                    if not m:
                        raise ValueError(line)
                    name, secs = m.groups()
                    calls[name] += 1
                    us[name] += round(float(secs)*1e6)
                for name in sorted(calls):
                    out.writerow([engine, ops, name, calls[name], us[name]])
