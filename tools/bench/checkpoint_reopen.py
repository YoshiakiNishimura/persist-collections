"""Exit after acknowledging the third interval's last atomic batch."""
import csv
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

exe,dest,*other=sys.argv[1:]
import shutil
size=4096
with open(dest,"w") as f:
    out=csv.writer(f,lineterminator="\n")
    out.writerow(["seed","plan","puts","segments","open_ns"] + (["arm"] if other else []))
    for seed in range(12):
        rng=random.Random(421+seed)
        image=bytearray(rng.randbytes(1<<20))
        data=image.copy()
        counts=[8,32,96]*2
        rng.shuffle(counts)
        for count in counts[:3]:
            for k in rng.sample(range(0,256,8), count//8):
                v=rng.randbytes(size*8)
                data.extend(k.to_bytes(8,"little")+v)
                image[k*size:(k+8)*size]=v
        done=sum(counts[:3])
        for plan in (("capacity","coalesce") if os.getenv("CAPACITY") else ("full","coalesce"))[::1 if seed%2 else -1]:
            with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d:
                cmd=[exe,plan,d,",".join(str(c//8) for c in counts),str(done//8),"8","open-time"]
                if subprocess.run(cmd,input=data,timeout=120).returncode!=73:
                    raise RuntimeError("unexpected exit")
                n=len(list(Path(d).glob("segment-*")))
                arms=[("old",exe),("new",other[0])] if other else [("",exe)]
                for arm,binary in arms[::1 if seed%2 else -1]:
                    with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as copy:
                        if other:
                            shutil.copytree(d,copy,dirs_exist_ok=True)
                            cmd[0],cmd[2]=binary,copy
                        result=subprocess.run(cmd,input=b"",capture_output=True,check=True,timeout=120)
                        if result.stdout!=image or n not in (1,2):
                            raise RuntimeError((seed,plan,n))
                        out.writerow([seed,plan,done,n,int(result.stderr)]+([arm] if other else []))
