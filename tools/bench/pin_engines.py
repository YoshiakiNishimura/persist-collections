"""Paired initial snapshot held/released, four durable RMW clients."""
import csv
import os
import subprocess
import sys
import tempfile

rust, native, out = sys.argv[1:]
engines = ["history", "sqlite-wal", "lmdb", "redb", "rocksdb"]
with open(out, "w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow("engine,keys,round,pinned,wall_ns,retries,p50_ns,p99_ns,max_ns".split(","))
    for i in range(6):
        for engine in engines[i:] + engines[:i]:
            binary = native if engine in ("lmdb", "rocksdb") else rust
            for keys in (["hot", "split"] if i % 3 else ["split", "hot"]):
                for pin in ([1, 0] if i % 2 else [0, 1]):
                    env = dict(os.environ, PC_CAPTURE="one",
                               PC_HISTORY_LIMIT=str(os.sysconf("SC_PAGE_SIZE")))
                    env.pop("PC_PIN", None)
                    if pin:
                        env["PC_PIN"] = "1"
                    with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as tmp:
                        line = subprocess.check_output([binary, engine, tmp, keys, "4"],
                                                       text=True, env=env, timeout=120)
                        writer.writerow([engine, keys, i+1, pin, *line.strip().split(",")])
                        f.flush()
