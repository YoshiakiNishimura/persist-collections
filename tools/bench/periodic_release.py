"""Compare notified and timer-based drain after readers release, Linux release binary."""
import argparse
import csv
import os
import subprocess

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("binary")
p.add_argument("output")
p.add_argument("--interval-ms", required=True, type=int)
p.add_argument("--pairs", type=int, default=5)
args = p.parse_args()
if min(args.interval_ms, args.pairs) <= 0:
    p.error("positive interval and pair count required")
reference = None
with open(args.output, "w") as out:
    w = csv.writer(out, lineterminator="\n")
    w.writerow("engine,run,interval_ms,cycle,writes,reads_per_write,work_ns,max_step_ns,skips,first_ns,drain_ns,bytes".split(","))
    for run in range(1, args.pairs + 1):
        for mode in (["notify", "timer"] if run % 2 else ["timer", "notify"]):
            env = dict(os.environ, GC_INTERVAL_MS=str(args.interval_ms))
            env.pop("GC_NOTIFY", None)
            if mode == "notify":
                env["GC_NOTIFY"] = "1"
            log = subprocess.check_output([args.binary, "--ignored", "--exact",
                                           "periodic_release", "--nocapture"], env=env, text=True)
            rows = [list(map(int, line.split("period,", 1)[1].split(",")))
                    for line in log.splitlines() if "period," in line]
            assert len(rows) == 17
            work = [(r[0], r[1], r[2], r[-1]) for r in rows]
            if reference is None:
                reference = work
            assert work == reference
            assert sorted(r[5] for r in rows) == (list(range(17)) if mode == "timer" else [0]*17)
            for row in rows:
                w.writerow([mode, run, args.interval_ms, *row])
            out.flush()
            print(mode, run, flush=True)
