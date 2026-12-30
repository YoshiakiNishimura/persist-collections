"""Separate diagnostic run, including load, without changing any sync."""
import csv, os, random, re, subprocess, sys, tempfile
from pathlib import Path

exe, strace, dest = sys.argv[1:]
with open(dest, "w") as f:
    out = csv.writer(f, lineterminator="\n")
    out.writerow(["seed","plan","thread","target","call","us"])
    for seed in range(4):
        rng = random.Random(421+seed)
        image = bytearray(rng.randbytes(1<<20))
        data = image.copy()
        counts = [8,32,96]*2
        rng.shuffle(counts)
        for count in counts:
            for k in rng.sample(range(0,256,8), count//8):
                v = rng.randbytes(4096*8)
                data.extend(k.to_bytes(8,"little")+v)
                image[k*4096:(k+8)*4096] = v
        for plan in ("capacity","coalesce")[::1 if seed%2 else -1]:
            with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as root:
                d = Path(root)/"db"
                d.mkdir()
                cmd = [exe,plan,d,",".join(str(c//8) for c in counts),"0","8"]
                subprocess.run([strace,"-ff","-yy","-T","-e","trace=fdatasync,fsync","-o",Path(root)/"log",*cmd],input=data,stdout=subprocess.DEVNULL,check=True)
                assert subprocess.check_output(cmd,input=b"")==image
                for i,path in enumerate(sorted(Path(root).glob("log.*"),key=lambda p:int(p.suffix[1:]))):
                    for line in path.read_text().splitlines():
                        if not line.startswith(("fsync(", "fdatasync(")):
                            continue
                        m = re.fullmatch(r'(\w+)\(\d+<(.+)>\)\s+= 0 <([.\d]+)>',line)
                        if not m:
                            raise ValueError(line)
                        call,file,t = m.groups()
                        target = "log" if "/segment-" in file else "base" if "/base" in file else "dir"
                        out.writerow([seed,plan,i,target,call,round(float(t)*1e6)])
