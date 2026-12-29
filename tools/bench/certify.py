"""Pin initial snapshot and rotate direct, drain-only and timed certification."""
import csv
import itertools
import os
import subprocess
import sys
import tempfile

binary, out = sys.argv[1:]
with open(out, "w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow("round,clients,keys,window,wall_ns,retries,p50_ns,p99_ns,max_ns,g1,g2,g3,g4,g5,g6,g7,g8".split(","))
    for i, order in enumerate(itertools.permutations(["direct", "0", "180"])):
        for n in ([1, 4, 8] if i % 2 == 0 else [8, 4, 1]):
            for keys in (["hot", "split"] if i % 3 else ["split", "hot"]):
                for window in order:
                    env = dict(os.environ, PC_CAPTURE="one", PC_CERT_STATS="1", PC_PIN="1",
                               PC_HISTORY_LIMIT=str(os.sysconf("SC_PAGE_SIZE")))
                    env.pop("PC_CERTIFY_US", None)
                    if window != "direct":
                        env["PC_CERTIFY_US"] = window
                    with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as tmp:
                        p = subprocess.run([binary, "history", tmp, keys, str(n)], env=env,
                                           text=True, capture_output=True, timeout=120)
                        if p.returncode:
                            raise RuntimeError((n, keys, window, p.stderr))
                        hist = list(map(int, p.stderr.strip().split(",")))
                        assert len(hist) == 8 and sum(j*x for j,x in enumerate(hist, 1)) == 256
                        if keys == "hot" or window == "direct":
                            assert hist[0] == 256
                        w.writerow([i+1, n, keys, window, *p.stdout.strip().split(","), *hist])
                        f.flush()
