"""Run under taskset with native TMPDIR. Pass release history_latency test binary."""
import itertools
import os
import subprocess
import sys

bounded = sys.argv[2:] == ["--bounded"]
layouts = bounded or sys.argv[2:] == ["--layouts"]
print("round,position,plan,update,step_ns,gc_ns,swept,live,debt,run_ns,drain_ns" + (",arena_bytes,removed" if layouts else ""))
plans = sys.argv[2:] or ["paced", "selective", "throttle"]
if layouts:
    plans = ["sidecar", "bounded" if bounded else "alternate", "inline"]
if bounded:
    pilot = subprocess.check_output([sys.argv[1], "--ignored", "--exact", "staggered_pins", "--nocapture"], env=dict(os.environ, GC_PLAN="wake", GC_LAYOUT="inline"), text=True)
    os.environ["GC_CEILING"] = pilot.split("ceiling,")[1].splitlines()[0]
    print("inline ceiling", os.environ["GC_CEILING"], file=sys.stderr)
assert len(plans) == 3 and len(set(plans)) == 3
for trial, order in enumerate(itertools.permutations(plans), 1):
    for position, plan in enumerate(order, 1):
        output = subprocess.check_output(
            [sys.argv[1], "--ignored", "--exact", "staggered_pins", "--nocapture"],
            env=dict(os.environ, GC_PLAN="wake" if layouts else plan, GC_LAYOUT=plan if layouts else "sidecar"), text=True,
        )
        rows = [line.split("sample,")[1] for line in output.splitlines() if "sample," in line]
        assert len(rows) == 16 * int(os.getenv("GC_EPOCHS", "16"))
        extra = ""
        if layouts:
            arena, removed = output.split("arena,")[1].splitlines()[0].split(",")
            extra = f",{arena},{removed}"
        for row in rows:
            print(f"{trial},{position},{plan},{row}{extra}")
        sys.stdout.flush()
