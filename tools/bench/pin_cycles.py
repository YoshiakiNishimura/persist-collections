"""Run under taskset on Linux with TMPDIR on a native filesystem."""
import csv
import math
import os
import subprocess
import sys
from pathlib import Path

binary, output = sys.argv[1:3]
variant = "throttle" if sys.argv[3:] == ["--throttle"] else "defer"
path = Path(output)
with path.open("w") as f, path.with_suffix(".steps.csv").open("w") as raw:
    summary = csv.writer(f, lineterminator="\n")
    trace = csv.writer(raw, lineterminator="\n")
    summary.writerow("engine,run,updates,elapsed_ns,write_ns,inline_ns,validation_ns,drain_ns,max_drain_ns,p50_ns,p99_ns,p999_ns,files,bytes,skipped".split(","))
    trace.writerow("engine,run,cycle,write_ns,step_ns,validation_ns,drain_ns,files,bytes".split(","))
    for run in range(1, 4):
        modes = ["eager", variant]
        if run % 2 == 0:
            modes.reverse()
        for mode in modes:
            env = dict(os.environ)
            env.pop("GC_DEFER", None)
            env.pop("GC_THROTTLE", None)
            if mode == "throttle":
                env["GC_THROTTLE"] = "1"
            if mode == "defer":
                env["GC_DEFER"] = "1"
            log = subprocess.check_output([binary, "--ignored", "--exact", "pin_cycles",
                                           "--nocapture"], env=env, text=True)
            times, writes, drains = [], [], []
            validation = files = size = skipped = 0
            for line in log.splitlines():
                line = line.removeprefix("test pin_cycles ... ")
                if line.startswith("skipped,"):
                    skipped += int(line.split(",")[1])
                if line.startswith("cycle,"):
                    c, v, d, n, b = map(int, line.split(",")[1:])
                    validation += v
                    drains.append(d)
                    files += n
                    size += b
                    trace.writerow([mode, run, c, "", "", v, d, n, b])
                if line.startswith("step,"):
                    c, w, t = map(int, line.split(",")[1:])
                    times.append(t)
                    writes.append(w)
                    trace.writerow([mode, run, c, w, t, "", "", "", ""])
            assert len(times) == files == 1024 and len(drains) == 8
            times.sort()
            quantiles = [times[math.ceil(len(times)*q)-1] for q in (.5, .99, .999)]
            elapsed = sum(times) + validation + sum(drains)
            summary.writerow([mode, run, len(times), elapsed, sum(writes),
                              sum(times)-sum(writes), validation, sum(drains),
                              max(drains), *quantiles, files, size, len(times) if mode == "defer" else skipped])
            f.flush()
            print(run, mode, elapsed, flush=True)
