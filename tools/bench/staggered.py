"""Run under taskset with native TMPDIR. Pass release history_latency test binary."""
import itertools
import os
import subprocess
import sys

print("round,position,plan,update,step_ns,gc_ns,swept,live,debt,run_ns,drain_ns")
for trial, order in enumerate(itertools.permutations(["paced", "selective", "throttle"]), 1):
    for position, plan in enumerate(order, 1):
        output = subprocess.check_output(
            [sys.argv[1], "--ignored", "--exact", "staggered_pins", "--nocapture"],
            env=dict(os.environ, GC_PLAN=plan), text=True,
        )
        rows = [line.split("sample,")[1] for line in output.splitlines() if "sample," in line]
        assert len(rows) == 256
        for row in rows:
            print(f"{trial},{position},{plan},{row}")
