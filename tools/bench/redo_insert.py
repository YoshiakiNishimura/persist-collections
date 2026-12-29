"""Time durable puts including final drain. Run pinned to one CPU on Linux."""
import argparse
import csv
import os
from pathlib import Path
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("binary")
p.add_argument("out", type=Path)
p.add_argument("--keys", type=int, required=True, help="distinct keys per checkpoint")
p.add_argument("--pairs", type=int, default=5)
args = p.parse_args()
# Each frame has 32 bytes of framing, 5 header bytes and two u64 varints.
if not 0 < args.keys <= 1024 or args.keys * (32 + 5 + 2 * 10) > 64 * 1024 or args.pairs < 1:
    p.error("invalid segment or repetition count")
env = {k:v for k,v in os.environ.items() if not k.startswith("PC_")}
env.update(PC_INSERT_DETAIL="1", PC_REDO_KEYS=str(args.keys))
with args.out.open("w") as f, args.out.with_suffix(".puts.csv").open("w") as g:
    summary = csv.writer(f, lineterminator="\n")
    trace = csv.writer(g, lineterminator="\n")
    summary.writerow("engine,run,keys,elapsed_ns,drain_ns,open_ns,p50_ns,p99_ns,p999_ns,max_ns,rotation_ns,bytes".split(","))
    trace.writerow(["engine","run","index","rotation","ns"])
    for i in range(args.pairs):
        for engine in (["pc","redo"] if i % 2 == 0 else ["redo","pc"]):
            with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as d:
                lines = subprocess.check_output([args.binary,engine,d,"1","insert"],
                                                env=env,text=True,timeout=180).splitlines()
                wall, drain, reopen = map(int, lines[0].split(","))
                times = list(map(int, lines[1:]))
                assert len(times) == 1024 and wall >= sum(times) + drain
                rotations = 0
                for j, ns in enumerate(times):
                    rotate = engine == "redo" and j > 0 and j % args.keys == 0
                    trace.writerow([engine,i+1,j,int(rotate),ns])
                    if rotate:
                        rotations += ns
                times.sort()
                size = sum(x.stat().st_size for x in Path(d).rglob("*") if x.is_file())
                summary.writerow([engine,i+1,args.keys,wall,drain,reopen,times[511],
                                  times[1013],times[1022],times[-1],rotations,size])
                f.flush()
                print(i+1, engine, wall)
