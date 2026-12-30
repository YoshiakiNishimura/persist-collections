"""Linux synchronous aligned puts, with a separate process for verification."""
import csv
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

rust, native, dest, *options = sys.argv[1:]
dense = options == ["dense"]
engines = ["cow", "redo", "sqlite", "redb", "rocksdb", "lmdb"]
if dense:
    engines[0] = "dense"
size, total = 4096, 1 << 20
with open(dest, "w") as f:
    out = csv.writer(f, lineterminator="\n")
    out.writerow(["seed", "position", "engine", "op", "key", "ns", "drain_ns", "rss_kib", "out_blocks"] + (["prime_ns"] if dense else []))
    for seed in range(12):
        rng = random.Random(seed + 404)
        image = bytearray(rng.randbytes(total))
        keys = rng.sample(range(total // size), 96)
        streams = [image.copy(), image.copy()]
        for k in keys:
            value = rng.randbytes(size)
            for buf, addr in zip(streams, (k, k*size)):
                buf.extend(addr.to_bytes(8, "little") + value)
            image[k*size:(k+1)*size] = value
        order = [(seed+i) % 6 for i in (0, 1, 5, 2, 4, 3)]
        for pos, idx in enumerate(order if seed < 6 else order[::-1]):
            engine = engines[idx]
            pc = idx < 2
            exe = native if idx >= 4 else str(Path(rust) / ("blob_commit" if pc else "blob_patch"))
            with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d:
                cmd = [exe, engine, d, str(size), str(total), str(0 if pc else size)]
                p = subprocess.run(["/usr/bin/time", "-f", "%M %O", *cmd], input=streams[0 if pc else 1],
                                   capture_output=True, timeout=120)
                if p.returncode:
                    raise RuntimeError((seed, engine, p.stderr))
                rss, blocks = map(int, p.stderr.split())
                times = p.stdout.decode().splitlines()
                header = times.pop(0).split(",") if pc else []
                drain = int(header[0]) if pc else 0
                prime = int(header[3]) if dense and pc else 0
                if subprocess.check_output(cmd, input=b"", timeout=120) != image:
                    raise RuntimeError((seed, engine, "reopen mismatch"))
                for i, (k, ns) in enumerate(zip(keys, times, strict=True)):
                    out.writerow([seed, pos, engine, i, k, int(ns), drain, rss, blocks] + ([prime] if dense else []))
                f.flush()
