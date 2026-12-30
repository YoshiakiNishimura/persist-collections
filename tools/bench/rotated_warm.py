"""Compare forward and hot-prefix-last scans on one pinned bulk load."""
import csv
import hashlib
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
from private_cache import evict

exe, output, cpu, cap = sys.argv[1:5]
reserve = sys.argv[5:6]==["--reserve"] and len(sys.argv)==7
online = reserve or sys.argv[5:6]==["--online"] and len(sys.argv)==7
learn = online or sys.argv[5:]==["--learn"]
limit = int(cap) << 20
page = os.sysconf("SC_PAGE_SIZE")
rows = 1 << 18
count = 4096
wrapper = """
set -eu
cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
test "$(cat "$cg/memory.max")" = "$1"
test "$(cat "$cg/memory.swap.max")" = 0
shift
start=$(date +%s%N)
"$@"
echo $(($(date +%s%N)-start))
awk '$1=="oom_kill" {print $2}' "$cg/memory.events"
"""
with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as tmp, open(output,"w") as stream:
    db = Path(tmp)/"db"
    db.mkdir()
    settings = dict(PC_PROBES=str(count), PC_LEAF_BYTES=str(page), PC_PREDICT="1",
                    PC_PAGE_PREFIX=str(page), PC_BINARY="1", PC_BORROW="1", PC_MAPPING="random")
    env = {k:v for k,v in os.environ.items() if not k.startswith("PC_")}
    subprocess.run([exe,"pc",db,"load"],env=env|settings,check=True)
    pages, = db.glob("pages.*")
    length = pages.stat().st_size
    width = os.statvfs(db).f_bsize*32
    band = (length//10//width)*width
    trace = Path(tmp)/"keys"
    settings.update(PC_WARM_SCRATCH=str(width), PC_BAND=str(band), PC_POINT_TRACE=str(trace))
    out = csv.writer(stream,lineterminator="\n")
    out.writerow("round,hot,plan,cap,band,bytes,sha256,warm_ns,pages,missing,low_missing,high_missing,open_ns,open_io,count,read_ns,p99_ns,io_bytes,total_ns".split(",") + (["training","predicted","sample_ns","prior_hash"] if learn else []) + (["extra_bytes","extra_ns","max_ns"] if online else []) + (["minor","major"] if reserve else []))
    for seed in range(12):
        rng=random.Random((402 if online else 399)+seed)
        hot=rows//10
        keys=[rng.randrange(hot) if rng.randrange(10) else rng.randrange(hot,rows)
              for _ in range(2*count)]
        scenarios = ("low","high","low-high","high-low") if learn else ("low","high")
        if reserve: scenarios = ("high-low",)
        for side in scenarios[::1 if seed%2 else -1]:
            if learn:
                prior = Path(tmp)/"prior"
                prev = random.Random((10402 if online else 10401)+seed)
                history = [prev.randrange(hot) if prev.randrange(10) else prev.randrange(hot,rows) for _ in range(128)]
                prior.write_text(" ".join(str(k if side.startswith("low") else rows-1-k) for k in history))
                settings["PC_HISTORY"] = str(prior)
            trace.write_text(" ".join(str(k if side.endswith("low") else rows-1-k) for k in keys))
            digest=hashlib.sha256(trace.read_bytes()).hexdigest()
            modes = ("forward","rotate")[::1 if (seed//2)%2 else -1]
            if learn:
                from itertools import permutations
                modes = list(permutations(("auto","rotate","online") if online else ("forward","rotate","auto")))[seed%6]
            if reserve:
                modes=("auto","rotate","online","reclaim")
                modes=modes[seed%4:]+modes[:seed%4]
                if (seed//4)%2: modes=modes[::-1]
            for mode in modes:
                if evict(db)[3]: raise RuntimeError("eviction failed")
                if online: settings["PC_CORRECTION"]=sys.argv[6] if mode in ("online","reclaim") else "0"
                if reserve:
                    settings["PC_FAULT_PROBE"]="1"
                    settings.pop("PC_RECLAIM_PROBE",None)
                    if mode=="reclaim": settings["PC_RECLAIM_PROBE"]="1"
                settings["PC_ROTATE"]="auto" if mode in ("online","auto","reclaim") else str(band if mode=="rotate" else 0)
                cmd=["systemd-run","--user","--quiet","--pipe","--wait","-p",f"MemoryMax={limit}",
                     "-p","MemorySwapMax=0","taskset","-c",cpu,"bash","-c",wrapper,"probe",str(limit),
                     "/usr/bin/env",*[f"{k}={v}" for k,v in settings.items()],exe,"pc",db,"profile"]
                lines=subprocess.check_output(cmd,text=True,timeout=120).splitlines()
                extra = []
                if learn:
                    extra = lines.pop(0).split(",")+[hashlib.sha256(prior.read_bytes()).hexdigest()]
                    assert int(extra[0])==128
                if reserve: faults = lines.pop(5).split(",")
                if online: extra += lines.pop(5).split(",")
                if reserve: extra += faults
                warm,resident,opened,first,second,total,oom=lines
                touched,ns=map(int,warm.split(","))
                assert touched==length and int(total)>ns and oom=="0"
                for line in (first,second):
                    read,_,p99,_,io=map(int,line.split(","))
                    out.writerow([seed,side,mode,limit,band,touched,digest,ns,*resident.split(","),
                                  *opened.split(","),count,read,p99,io,total,*extra])
                stream.flush()
