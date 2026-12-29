"""Four-client durable counter comparison. Run on a native TMPDIR."""
import csv
import os
import subprocess
import sys
import tempfile

rust, native, output = sys.argv[1:]
engines = ["pc", "redb", "lmdb", "history", "sqlite", "rocksdb", "mutex"]
with open(output, "w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow("engine,keys,run,wall_ns,retries,p50_ns,p99_ns,max_ns".split(","))
    for i in range(len(engines)):
        for engine in engines[i:] + engines[:i]:
            binary = native if engine in ("lmdb", "rocksdb", "mutex") else rust
            for mode in (["hot", "split"] if i % 2 else ["split", "hot"]):
                with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d:
                    result = subprocess.check_output([binary, engine, d, mode], text=True, timeout=120)
                    writer.writerow([engine, mode, i+1, *result.strip().split(",")])
                    f.flush()
