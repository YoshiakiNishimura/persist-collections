"""Linux user-service cgroup cap per probe, two identical passes in one process."""
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from private_cache import evict

rust, native, output, mib, probes, cpu = sys.argv[1:]
# One cap compares engines. A list compares physical access strategies.
caps = [int(x) << 20 for x in mib.split(",")]
if len(set(caps)) != len(caps) or min(caps) <= 0:
    raise ValueError("expected distinct positive MiB caps")
page = str(os.sysconf("SC_PAGE_SIZE"))
plans = ["pread", "lmdb-random", "redb", "mapped", "sqlite", "rocksdb"]
settings = dict(PC_LEAF_BYTES=page, PC_LEAF_BOUNDARY=page, PC_PREDICT="1",
                PC_RANDOM="1", PC_PAGE_PREFIX=page, PC_BINARY="1", PC_BORROW="1")
# Keep the shell in the cgroup until after engine exit to read counters.
wrapper = """
set -eu
cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
test "$(cat "$cg/memory.max")" = "$1"
test "$(cat "$cg/memory.swap.max")" = 0
shift
"$@"
cat "$cg/memory.peak"
awk '$1=="max" || $1=="oom_kill" {print $2}' "$cg/memory.events"
awk '$1=="file" {print $2}' "$cg/memory.stat"
"""


def command(plan, directory, mode):
    engine = "pc" if plan in ("pread", "mapped") else plan
    exe = native if engine in ("lmdb-random", "rocksdb") else rust
    env = dict(PC_PROBES=probes)
    if engine == "pc":
        env.update(settings)
        if plan == "mapped":
            env["PC_MAPPING"] = "random"
    return ["/usr/bin/env", *[f"{k}={v}" for k, v in env.items()],
            exe, engine, str(directory), mode]


with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as tmp, open(output, "w") as out:
    w = csv.writer(out, lineterminator="\n")
    w.writerow("plan,round,pass,count,cap_bytes,db_bytes,resident_before,open_ns,open_io,read_ns,p50_ns,p99_ns,p999_ns,io_bytes,peak_bytes,max_events,oom_kill,file_after".split(","))
    paths = {}
    if len(caps) == 1:
        schedule = [[(p, caps[0]) for p in plans[i:] + plans[:i]] for i in range(len(plans))]
    else:
        schedule = [[(p, cap) for cap in caps[i:] + caps[:i]
                     for p in (["mapped", "pread"] if i % 2 else ["pread", "mapped"])]
                    for i in range(len(caps))]
    for i, trial in enumerate(schedule):
        for plan, limit in trial:
            name = "pread" if plan == "mapped" else plan
            if name not in paths:
                paths[name] = Path(tmp) / name
                paths[name].mkdir()
                subprocess.run(command(plan, paths[name], "load"), check=True, timeout=600)
            d = paths[name]
            size, pages, before, left = evict(d)
            if left:
                raise RuntimeError((plan, left, pages))
            print(i, plan, limit, flush=True)
            cmd = ["systemd-run", "--user", "--quiet", "--pipe", "--wait",
                   "-p", f"MemoryMax={limit}", "-p", "MemorySwapMax=0",
                   "bash", "-c", wrapper, "probe", str(limit), "taskset", "-c", cpu,
                   *command(plan, d, "profile")]
            lines = subprocess.check_output(cmd, text=True, timeout=600).splitlines()
            if len(lines) != 7 or lines[5] != "0":
                raise RuntimeError(lines)
            for phase in (1, 2):
                w.writerow([plan, i+1, phase, probes, limit, size, left,
                            *lines[0].split(","), *lines[phase].split(","), *lines[3:]])
            out.flush()
