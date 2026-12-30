"""Run under taskset with WSL-native TMPDIR. Arguments: contend Rust, C++."""
import csv
import os
import subprocess
import sys
import tempfile
from pathlib import Path

rust, native = sys.argv[1:]
root = Path(os.environ["TMPDIR"]).resolve()
if str(root).startswith("/mnt/"):
    raise ValueError("Use native storage")
layouts = ["sidecar", "bounded", "inline"]
plans = ["sidecar", "sqlite-wal", "bounded", "redb", "inline", "lmdb", "rocksdb"]


def run(plan, n, ceiling=0):
    env = {k: v for k, v in os.environ.items() if not k.startswith("PC_")}
    env.update(PC_PIN="1", PC_STREAM="1", PC_RANGE_WIDTH="64")
    adapter = plan
    if plan in layouts:
        adapter = "history"
        env.update(PC_CAPTURE="one", PC_CERTIFY_US="180", PC_ADAPT_WINDOW="1",
                   PC_DEFER_CONFLICT="1", PC_MVCC_SCAN="default", PC_ADMISSION="1",
                   PC_FEEDBACK="on", PC_LAYOUT_REPORT="1")
        if plan != "sidecar":
            env["PC_HISTORY_LIMIT"] = str(os.sysconf("SC_PAGE_SIZE"))
        if plan == "bounded":
            env["PC_HISTORY_CEILING"] = str(ceiling)
    exe = native if plan in ("lmdb", "rocksdb") else rust
    with tempfile.TemporaryDirectory(dir=root) as d:
        res = subprocess.run([exe, adapter, d, "partition", str(n)], env=env,
                             capture_output=True, text=True, timeout=180)
        if res.returncode:
            raise RuntimeError((plan, n, res.stderr))
        stats = list(map(int, res.stdout.strip().split(",")))
        assert len(stats) == 5 and 0 < stats[2] <= stats[3] <= stats[4] <= stats[0]
        if plan not in layouts:
            return stats + [""]*3
        groups, files, arena = map(int, res.stderr.split("layout,")[1].splitlines()[0].split(","))
        assert 256 // n <= groups <= 256
        assert plan != "sidecar" or files == groups
        assert plan != "inline" or files == 0
        return stats + [groups, files, arena]


out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow("round,position,clients,plan,ceiling,wall_ns,retries,p50_ns,p99_ns,max_ns,groups,sidecars,arena".split(","))
bounds = {n: run("inline", n)[-1]//2 for n in (4, 8)}
for trial in range(6):
    for n in ((4, 8) if trial % 2 == 0 else (8, 4)):
        shift = trial//2
        order = plans[shift:] + plans[:shift]
        for pos, plan in enumerate(order[::-1] if trial % 2 else order):
            out.writerow([trial, pos, n, plan, bounds[n] if plan == "bounded" else "",
                          *run(plan, n, bounds[n])])
            sys.stdout.flush()
