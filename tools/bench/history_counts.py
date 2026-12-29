"""Pair history layouts at fixed work, including conflict retries in timing."""
import csv
import os
import subprocess
import sys
import tempfile
from pathlib import Path

binary, out = sys.argv[1:]
page = os.sysconf("SC_PAGE_SIZE")
with open(out, "w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow("round,clients,keys,limit,wall_ns,retries,p50_ns,p99_ns,max_ns,arena_bytes,sidecars,sidecar_bytes".split(","))
    for i in range(6):
        for n in ([1, 4, 8] if i % 2 == 0 else [8, 4, 1]):
            for keys in (["hot", "split"] if i % 3 else ["split", "hot"]):
                for limit in ([0, page] if i % 2 == 0 else [page, 0]):
                    env = dict(os.environ, PC_CAPTURE="one")
                    env.pop("PC_HISTORY_LIMIT", None)
                    if limit:
                        env["PC_HISTORY_LIMIT"] = str(limit)
                    with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as tmp:
                        run = subprocess.run([binary, "history", tmp, keys, str(n)], env=env,
                                             text=True, capture_output=True, timeout=300)
                        if run.returncode:
                            raise RuntimeError((i, n, keys, limit, run.stderr))
                        root = Path(tmp)
                        files = list((root/"history").glob("*.delta"))
                        assert len(files) == (0 if limit else 256)
                        w.writerow([i+1, n, keys, limit, *run.stdout.strip().split(","),
                                    (root/"pages.0").stat().st_size, len(files),
                                    sum(p.stat().st_size for p in files)])
                        f.flush()
