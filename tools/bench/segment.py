"""Balanced blocks: rotate six configurations, reverse each successive block."""
import argparse
import csv
import os
from pathlib import Path
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("rust")
p.add_argument("native")
p.add_argument("out", type=Path)
p.add_argument("--keys", type=int, required=True, help="individual commits per trial")
p.add_argument("--redo-keys", type=int, help="redo segment capacity (defaults to trial length)")
p.add_argument("--blocks", type=int, default=5)
p.add_argument("--barriers", action="store_true", help="alternate two local redo sync policies")
p.add_argument("--width",type=int,choices=(1,128),default=1)
p.add_argument("--pipeline",action="store_true",help="compare inline, background and prepared redo publication")
p.add_argument("--sweep",action="store_true",help="vary redo capacity between 1, 2, 4 and 8 groups")
p.add_argument("--checkpoint-buffer",type=int)
args = p.parse_args()
if args.checkpoint_buffer is not None and (args.checkpoint_buffer<1 or args.barriers or args.pipeline or args.sweep):
    p.error("choose a positive buffer size without another comparison")
if args.sweep and (args.keys!=1024 or args.width!=128 or args.pipeline or args.barriers or args.redo_keys is not None):
    p.error("sweep requires 1024 keys, width 128 and no other mode")
if args.pipeline and (args.width!=128 or args.barriers):
    p.error("pipeline needs width 128 without --barriers")
if args.keys % args.width or (args.redo_keys or args.keys) % args.width:
    p.error("trial and segment must contain whole groups")
if not 1 <= args.keys <= 1024 or args.blocks < 1:
    p.error("invalid keys or blocks")
if args.redo_keys is not None and not 1 <= args.redo_keys <= 1024:
    p.error("invalid redo segment capacity")
env = {k:v for k,v in os.environ.items() if not k.startswith("PC_")}
env.update(PC_INSERT_DETAIL="1", PC_REDO_KEYS=str(args.redo_keys or args.keys), PC_INSERT_COUNT=str(args.keys))
engines = ["pc", "redo", "lmdb", "sqlite", "redb", "rocksdb"]
if args.barriers:
    engines = ["data","sync"]
if args.pipeline:
    engines=["redo","pipeline","prepared"]
if args.sweep:
    engines=["redo128","pc","redo256","lmdb","redo512","redb","redo1024","sqlite","rocksdb"]
if args.checkpoint_buffer:
    engines=["direct","buffered"]
with args.out.open("w") as f, args.out.with_suffix(".puts.csv").open("w") as g:
    w, trace = (csv.writer(file, lineterminator="\n") for file in (f,g))
    capacity = [] if args.redo_keys is None else [args.redo_keys]
    w.writerow("engine,run,position,keys,elapsed_ns,drain_ns,open_ns,p50_ns,max_ns,bytes".split(",") + (["redo_keys"] if capacity or args.sweep else []) + (["width"] if args.width>1 else []))
    trace.writerow(["engine","run","index","ns"])
    for run in range(len(engines) * args.blocks):
        block, shift = divmod(run, len(engines))
        order = engines[shift:] + engines[:shift]
        if not args.barriers and not args.checkpoint_buffer and block % 2:
            order.reverse()
        for position, engine in enumerate(order):
            env.pop("PC_SYNC_WRITE", None)
            if args.barriers and engine=="sync":
                env["PC_SYNC_WRITE"]="1"
            env.pop("PC_PREPARE",None)
            if engine=="prepared":
                env["PC_PREPARE"]="1"
            target = "pipeline" if engine=="prepared" else "redo" if args.barriers else engine
            if args.sweep:
                capacity = [int(engine[4:])] if engine.startswith("redo") else [0]
                if capacity[0]:
                    target="redo"
                    env["PC_REDO_KEYS"]=str(capacity[0])
                else:
                    env.pop("PC_REDO_KEYS",None)
            if args.checkpoint_buffer:
                target="redo"
                env.pop("PC_CHECKPOINT_BUFFER",None)
                if engine=="buffered":
                    env["PC_CHECKPOINT_BUFFER"]=str(args.checkpoint_buffer)
            binary = args.native if engine in ("lmdb", "rocksdb") else args.rust
            with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as d:
                log = subprocess.check_output([binary,target,d,str(args.width),"insert"],
                                              env=env,text=True,timeout=180).splitlines()
                wall, drain, reopen = map(int, log[0].split(","))
                times = list(map(int, log[1:]))
                assert len(times) == args.keys//args.width and wall >= sum(times) + drain
                for j, ns in enumerate(times):
                    trace.writerow([engine,run+1,j,ns])
                size = sum(x.stat().st_size for x in Path(d).rglob("*") if x.is_file())
                w.writerow([engine,run+1,position+1,args.keys,wall,drain,reopen,
                            sorted(times)[(len(times)-1)//2],max(times),size,*capacity,*([args.width] if args.width>1 else [])])
                f.flush()
                g.flush()
        print("round", run+1)
