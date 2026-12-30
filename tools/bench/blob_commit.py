"""Run under taskset with TMPDIR on local ext4. The input includes the seed image."""
import csv
import os
import random
import subprocess
import sys
import tempfile

exe, dest, *options = sys.argv[1:]
size, total = 4096, 1 << 20
plans = ["append", "fixed"] if options == ["layout"] else ["cow", "leaf", "redo", "bounded"]
dense = options == ["dense"]
if dense:
    plans = ["fixed", "dense"]
with open(dest, "w") as f:
    out = csv.writer(f, lineterminator="\n")
    out.writerow(["seed", "plan", "op", "key", "ns", "checkpoint_ns", "wchar", "write_bytes"] + (["prime_ns"] if dense else []))
    for seed in range(12):
        rng = random.Random(seed + 404)
        image = bytearray(rng.randbytes(total))
        data = image.copy()
        keys = rng.sample(range(total // size), 96)
        stop = (1, 32, 33, 96)[seed // 3]
        for i, key in enumerate(keys, 1):
            value = rng.randbytes(size)
            data.extend(key.to_bytes(8, "little") + value)
            image[key*size:(key+1)*size] = value
            if i == stop:
                prefix = image.copy()
        order = plans[seed%len(plans):] + plans[:seed%len(plans)]
        for plan in order[::-1] if (seed//4)%2 else order:
            for cut in (0, stop):
                with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d:
                    cmd = [exe, plan, d, str(size), str(total), str(cut)]
                    result = subprocess.run(cmd, input=data, stdout=subprocess.PIPE, timeout=120)
                    if result.returncode != (73 if cut else 0):
                        raise RuntimeError((seed, plan, cut, result.returncode))
                    actual = subprocess.check_output(cmd, input=b"", timeout=120)
                    if actual != (prefix if cut else image):
                        raise RuntimeError((seed, plan, cut, "reopen mismatch"))
                    if not cut:
                        header, *times = result.stdout.decode().splitlines()
                        for i, (key, ns) in enumerate(zip(keys, times, strict=True)):
                            out.writerow([seed, plan, i, key, ns, *header.split(",")[:4 if dense else 3]])
                        f.flush()
