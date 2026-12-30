"""Pass release --lib test binary. Run pinned to one CPU on native storage."""
import itertools
import os
import subprocess
import sys

def run(bound):
    env = os.environ.copy()
    env.pop("GROUP_CEILING", None)
    if bound is not None:
        env["GROUP_CEILING"] = str(bound)
    output = subprocess.check_output(
        [sys.argv[1], "--ignored", "--exact",
         "durable_bplus_tree::session::group::tests::grouped_placement", "--nocapture"],
        text=True, env=env,
    )
    return list(map(int, output.split("placement,")[1].splitlines()[0].split(",")))

maximum = 2**64-1
mid = run(maximum)[-1]
assert mid > 0
plans = {"sidecar": None, "bounded": mid, "inline": maximum}
print("trial,position,plan,ceiling,service_ns,total_ns,arena_bytes,sidecars,midpoint")
for trial, order in enumerate(itertools.permutations(plans), 1):
    for position, plan in enumerate(order, 1):
        row = run(plans[plan])
        assert row[3] == {"sidecar": 96, "bounded": 48, "inline": 0}[plan]
        print(trial, position, plan, plans[plan], *row, sep=",", flush=True)
