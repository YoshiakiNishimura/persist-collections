"""Repeated synchronous checkpoints. Each trial uses a new native directory."""
import csv
import itertools
import os
import random
import subprocess
import sys
import tempfile

exe, dest, *opts = sys.argv[1:]
variant = "prefix" if opts == ["prefix"] else "fixed"
size, total = 4096, 1 << 20
with open(dest, "w") as f:
    out = csv.writer(f, lineterminator="\n")
    out.writerow("seed,period,plan,op,key,ns,checkpoint_ns,wchar,write_bytes,prime_ns".split(","))
    for seed, plans in enumerate(itertools.permutations(["append", variant, "dense"])):
        rng = random.Random(seed + 404)
        image = bytearray(rng.randbytes(total))
        data = image.copy()
        keys = rng.sample(range(total // size), 192)
        for k in keys:
            value = rng.randbytes(size)
            data.extend(k.to_bytes(8, "little") + value)
            image[k*size:(k+1)*size] = value
        periods = [8, 32, 96]
        for period in periods[seed%3:] + periods[:seed%3]:
            for plan in plans:
                with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d:
                    cmd = [exe, plan, d, str(size), str(total), "0", str(period)]
                    header, *times = subprocess.check_output(cmd, input=data, timeout=120).decode().splitlines()
                    if subprocess.check_output(cmd, input=b"", timeout=120) != image:
                        raise RuntimeError((seed, period, plan))
                    for i, (key, ns) in enumerate(zip(keys, times, strict=True)):
                        out.writerow([seed, period, plan, i, key, ns, *header.split(",")])
                    f.flush()
