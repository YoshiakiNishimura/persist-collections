"""Run history_latency --ignored rolling_pins on a native Linux temporary filesystem."""
import csv
import gzip
import os
from pathlib import Path
import subprocess
import sys

binary, output = sys.argv[1:3]
release = sys.argv[3:] == ["--release-gate"]
if sys.argv[3:] and not release:
    raise ValueError("expected --release-gate")
plans = ["eager","throttle","worker","defer"]
if release:
    plans = ["throttle","full","gate","wake"]
path = Path(output)
with path.open("w") as f, gzip.open(path.with_suffix(".raw.csv.gz"), "wt") as raw:
    w = csv.writer(f, lineterminator="\n")
    w.writerow("round,mode,cycles,hold,cap,foreground_ns,joined_ns,elapsed_ns,calls,merged,removed,peak_pending,commit_p99,step_p50,step_p99,step_p999,step_max,validation_p99".split(",") + (["empty","reclaimed_bytes","max_lag"] if release else []))
    raw.write("round,mode,kind,ns,total_ns,pending\n")
    for i in range(len(plans)):
        for mode in plans[i:]+plans[:i]:
            proc = subprocess.run([binary,"--ignored","--exact","rolling_pins","--nocapture"],
                                  env=dict(os.environ, GC_MODE=mode), capture_output=True,
                                  text=True, timeout=1800)
            if proc.returncode:
                raise RuntimeError((mode,proc.stderr[-1000:]))
            lines = proc.stdout.splitlines()
            row, = [line.split(",")[1:] for line in lines if line.startswith("rolling,")]
            assert row[0] == mode
            cycles, hold = map(int,row[1:3])
            requests = []
            checks = []
            for line in lines:
                if line.startswith("request,"):
                    requests.append(tuple(map(int,line.split(",")[1:])))
                    raw.write(f"{i+1},{mode},{line}\n")
                if line.startswith("validation,"):
                    checks.append(int(line.split(",")[1]))
                    raw.write(f"{i+1},{mode},{line},,\n")
            assert len(requests) == cycles*hold and len(checks) == cycles
            commits, totals, pending = zip(*requests)

            def quantile(values, per_mille):
                return sorted(values)[(len(values)*per_mille-1)//1000]

            extra = []
            if release:
                summary, = [line.split(",")[1:] for line in lines if line.startswith("sweeps,")]
                # Number of commits after a handoff before all prior deltas are gone.
                # A run that can't catch up before the next handoff fails explicitly.
                lag = []
                for j in range(hold,cycles*hold,hold):
                    lag.append(next(k for k in range(1,hold+1) if pending[j+k-1]==k))
                extra = [*summary,max(lag,default=0)]
            w.writerow([i+1,*row,max(pending),quantile(commits,990),quantile(totals,500),
                        quantile(totals,990),quantile(totals,999),max(totals),quantile(checks,990),*extra])
            f.flush()
            raw.flush()
