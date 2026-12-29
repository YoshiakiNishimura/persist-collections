"""Compare latest KeyRange, grouped transformations and optimistic RocksDB."""
import csv
import os
import subprocess
import sys
import tempfile

rust, native, output = sys.argv[1:]
with open(output, "w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow("engine,keys,run,wall_ns,retries,p50_ns,p99_ns,max_ns,cow_commits".split(","))
    for i in range(7):
        for keys in (["split", "hot"] if i % 2 == 0 else ["hot", "split"]):
            engines = ["pc", "group"] if i % 2 == 0 else ["group", "pc"]
            engines.insert(i % 3, "rocksdb")
            for engine in engines:
                with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d:
                    cmd = [native if engine == "rocksdb" else rust, engine, d, keys]
                    p = subprocess.run(cmd, env=dict(os.environ, PC_CAPTURE="one"),
                                       text=True, capture_output=True, timeout=120)
                    if p.returncode:
                        raise RuntimeError((cmd, p.stderr))
                    count = 256 if engine == "pc" else ""
                    if engine == "group":
                        count = int(p.stderr.strip())
                        assert 64 <= count <= 256
                    writer.writerow([engine, keys, i + 1, *p.stdout.strip().split(","), count])
                    f.flush()
