"""Compare initial deadline, longer deadline and demand-triggered extension."""
import csv
import itertools
import os
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(os.environ["TMPDIR"]).resolve()
assert not str(root).startswith("/mnt/")
out = csv.writer(sys.stdout, lineterminator="\n")
scheduled = sys.argv[2:] == ["--scheduled"]
extra = ",arrivals,sequence,lag_ns,latency_ns" if scheduled else ""
out.writerow(("round,position,clients,case,plan,wall_ns,retries,p50_ns,p99_ns,max_ns,groups,full,gather_ns,blocked"+extra).split(","))
for trial, order in enumerate(itertools.permutations(["initial", "long", "burst"])):
    cases = [(8, "partition", i) for i in ((1, 8) if trial%2 else (8, 1))] if scheduled else [
        (8,"partition",0), (4,"partition",0), (8,"shared",0)]
    for clients, case, arrivals in cases:
        for pos, plan in enumerate(order):
            env = {k:v for k,v in os.environ.items() if not k.startswith("PC_")}
            env.update(PC_PIN="1", PC_STREAM="1", PC_RANGE_WIDTH="64",
                       PC_HISTORY_LIMIT=str(os.sysconf("SC_PAGE_SIZE")), PC_CAPTURE="one",
                       PC_CERTIFY_US="1000" if plan == "long" else "180",
                       PC_ADAPT_WINDOW="1", PC_DEFER_CONFLICT="1", PC_ADMISSION="1",
                       PC_FEEDBACK="on", PC_CERT_STATS="1")
            if scheduled:
                env.update(PC_PERIOD_US="20000", PC_ARRIVALS=str(arrivals))
            if plan == "burst":
                env["PC_BURST_US"] = "1000"
            with tempfile.TemporaryDirectory(dir=root) as d:
                res = subprocess.run([sys.argv[1],"history",d,case,str(clients)], env=env,
                                     capture_output=True, text=True, timeout=180)
                if res.returncode:
                    raise RuntimeError(res.stderr)
                *samples, hist, gate, elapsed = res.stderr.strip().splitlines()
                counts = list(map(int, hist.split(",")))
                assert sum(i*v for i,v in enumerate(counts,1)) == 256
                stats = list(map(int, res.stdout.strip().split(",")))
                assert len(stats)==5 and 0 < stats[2] <= stats[3] <= stats[4] <= stats[0]
                summary = [trial,pos,clients,case,plan,*stats,sum(counts),counts[clients-1],
                           int(elapsed),int(gate.split(",")[1])]
                if scheduled:
                    data = sorted(list(map(int, row.split(",")[1:])) for row in samples)
                    assert [r[0] for r in data] == list(range(256))
                    assert all(0 <= lag <= lat for _,lag,lat in data)
                    latencies = sorted(r[2] for r in data)
                    assert [latencies[i] for i in (127,253,255)] == stats[2:]
                    for row in data:
                        out.writerow([*summary,arrivals,*row])
                else:
                    out.writerow(summary)
                sys.stdout.flush()
