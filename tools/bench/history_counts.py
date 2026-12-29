"""Pair history layouts at fixed work, including conflict retries in timing."""
import csv
import os
import subprocess
import sys
import tempfile
from pathlib import Path

binary, out = sys.argv[1:3]
mode = sys.argv[3] if len(sys.argv) == 4 else "history"
assert mode in ("history", "pinned-group")
pinned = mode == "pinned-group"
page = os.sysconf("SC_PAGE_SIZE")
with open(out, "w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow(("round,clients,keys,limit,wall_ns,retries,p50_ns,p99_ns,max_ns,arena_bytes,sidecars,sidecar_bytes" + (",groups" if pinned else "")).split(","))
    for i in range(6):
        for n in ([1, 4, 8] if i % 2 == 0 else [8, 4, 1]):
            for keys in (["hot", "split"] if i % 3 else ["split", "hot"]):
                for limit in ([0, page] if i % 2 == 0 else [page, 0]):
                    env = dict(os.environ, PC_CAPTURE="one")
                    env.pop("PC_HISTORY_LIMIT", None)
                    if limit:
                        env["PC_HISTORY_LIMIT"] = str(limit)
                    with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as tmp:
                        run = subprocess.run([binary, mode, tmp, keys, str(n)], env=env,
                                             text=True, capture_output=True, timeout=300)
                        if run.returncode:
                            raise RuntimeError((i, n, keys, limit, run.stderr))
                        root = Path(tmp)
                        files = list((root/"history").glob("*.delta"))
                        groups = int(run.stderr) if pinned else 256
                        assert 1 <= groups <= 256 and len(files) == (0 if limit else groups)
                        w.writerow([i+1, n, keys, limit, *run.stdout.strip().split(","),
                                    (root/"pages.0").stat().st_size, len(files),
                                    sum(p.stat().st_size for p in files)] + ([groups] if pinned else []))
                        f.flush()
