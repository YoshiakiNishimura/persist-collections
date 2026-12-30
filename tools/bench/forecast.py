"""Variable checkpoints. Predictions see only previously checkpointed byte counts."""
import csv
import os
import random
import subprocess
import sys
import tempfile

exe, dest, *opts = sys.argv[1:]
size, total = 4096, 1 << 20
plans = ["append", "last", "ewma", "dense"]
if opts == ["peak"]:
    plans = ["ewma","peak","warm_avg","warm_peak"]
if opts == ["spare"]:
    plans = ["dense","spare","half","full"]
with open(dest, "w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow("seed,plan,epoch,count,op,key,hint,actual,prime_ns,checkpoint_ns,ns".split(","))
    for seed in range(8):
        rng = random.Random(seed+412)
        image = bytearray(rng.randbytes(total))
        data = image.copy()
        counts = [8, 32, 96] * 2
        rng.shuffle(counts)
        keys = []
        stop = sum(counts[:1+seed%5]) + 1
        for count in counts:
            for key in rng.sample(range(256), count):
                keys.append(key)
                val = rng.randbytes(size)
                data.extend(key.to_bytes(8, "little")+val)
                image[key*size:(key+1)*size] = val
                if len(keys) == stop:
                    prefix = image.copy()
        for i in ([0,1,3,2] if seed<4 else [2,3,1,0]):
            plan = plans[(seed+i)%4]
            for cut in (0, stop) if plan not in ("append", "dense") else (0,):
                with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d:
                    cmd = [exe,plan,d,",".join(map(str,counts)),str(cut)]
                    p = subprocess.run(cmd,input=data,stdout=subprocess.PIPE,timeout=120)
                    if p.returncode != (73 if cut else 0) or subprocess.check_output(cmd,input=b"",timeout=120) != (prefix if cut else image):
                        raise RuntimeError((seed,plan,cut))
                    if not cut:
                        lines = p.stdout.decode().splitlines()
                        assert len(lines)==len(keys)
                        idx = 0
                        for epoch,count in enumerate(counts):
                            for j in range(count):
                                writer.writerow([seed,plan,epoch,count,j,keys[idx],*lines[idx].split(",")])
                                idx += 1
                        f.flush()
