"""Exit at the last acknowledged batch before or first two after rotation."""
import csv
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

exe,dest,*modes=sys.argv[1:]
with open(dest,"w") as f:
    out=csv.writer(f,lineterminator="\n")
    out.writerow(["batches","plan","segments","open_ns","output_blocks"])
    for i in range(12):
        done=31*(1+i//3)+i%3
        rng=random.Random(432+i)
        image=bytearray(rng.randbytes(1<<20))
        data=image.copy()
        for batch in range(done):
            k=rng.randrange(0,256,8)
            v=rng.randbytes(4096*8)
            if "predict" in modes and batch>=31:
                v=bytes([255 if batch%2 else 0])*(len(v)-1)+v[-1:]
            data.extend(k.to_bytes(8,"little")+v)
            image[k*4096:(k+8)*4096]=v
        for plan in (modes or ["PREPARE","REPEAT"])[::1 if i%2 else -1]:
            with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as d:
                env={k:v for k,v in os.environ.items() if not k.startswith("PC_MIX_")}
                if plan in ("expected","predict","tail"): env["PC_MIX_ESCAPE"]="1"
                if plan=="tail": env["PC_MIX_TAIL"]="1"
                if modes: env["PC_MIX_STORAGE"]="predict" if plan=="tail" else plan
                else: env["PC_MIX_"+plan]="1"
                cmd=[exe,"bounded",d,"136",str(done),"8","open-time"]
                p=subprocess.run(["/usr/bin/time","-q","-f","%O",*cmd],input=data,env=env,capture_output=True,timeout=60)
                n=len(list(Path(d).glob("segment-*")))
                if p.returncode!=73 or n not in (1,2):
                    raise RuntimeError((done,n,p.stderr))
                result=subprocess.run(cmd,input=b"",env=env,capture_output=True,check=True,timeout=60)
                if result.stdout!=image:
                    raise RuntimeError((done,plan))
                out.writerow([done,plan,n,int(result.stderr),int(p.stderr)])
