"""Fixed work: 256 increments. Odd rounds reverse both clients and key layouts."""
import csv
import os
import subprocess
import sys
import tempfile

rust, native, out = sys.argv[1:]
plans = ["pc", "latest", "history", "group", "redb", "sqlite", "lmdb", "rocksdb"]
with open(out, "w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow("plan,clients,keys,round,wall_ns,retries,p50_ns,p99_ns,max_ns,generations".split(","))
    for i in range(len(plans)):
        for n in ([8, 4, 1] if i % 2 else [1, 4, 8]):
            for mode in (["split", "hot"] if i % 2 else ["hot", "split"]):
                for plan in plans[i:] + plans[:i]:
                    binary = native if plan in ("lmdb", "rocksdb") else rust
                    engine = "pc" if plan == "latest" else plan
                    env = dict(os.environ, PC_CAPTURE="one" if plan in ("latest", "history") else "two")
                    with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as d:
                        res = subprocess.run([binary, engine, d, mode, str(n)], env=env,
                                             text=True, capture_output=True, timeout=120)
                        if res.returncode:
                            raise RuntimeError((plan, n, mode, res.stderr))
                        writer.writerow([plan, n, mode, i+1, *res.stdout.strip().split(","),
                                         int(res.stderr) if plan == "group" else ""])
                        f.flush()
