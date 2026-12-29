"""Initial snapshot held, all keys populated. Four durable writers."""
import csv
import os
import subprocess
import sys
import tempfile

rust, native, out = sys.argv[1:4]
engines = ["history", "sqlite-wal", "lmdb", "grouped", "redb", "rocksdb"]
wide = sys.argv[4:] == ["wide"]
if wide or sys.argv[4:] == ["ordered"]:
    engines.append("ordered-range")
with open(out, "w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow("engine,keys,round,wall_ns,retries,p50_ns,p99_ns,max_ns".split(","))
    for i in range(len(engines)):
        for engine in engines[i:] + engines[:i]:
            binary = native if engine in ("lmdb", "rocksdb") else rust
            mode = "history" if engine == "grouped" else engine
            env = {k:v for k,v in os.environ.items() if not k.startswith("PC_")}
            env.update(PC_PIN="1", PC_CAPTURE="one", PC_HISTORY_LIMIT=str(os.sysconf("SC_PAGE_SIZE")))
            if wide:
                env.update(PC_RANGE_WIDTH="1024")
                if engine == "ordered-range":
                    env.update(PC_GATHER_FIRST="1", PC_PLAN="delta", PC_FOLD_AHEAD=str(4*os.sysconf("SC_PAGE_SIZE")))
            if engine == "ordered-range":
                env.update(PC_CERTIFY_US="180")
            if engine == "grouped":
                env.update(PC_CERTIFY_US="180", PC_ADAPT_WINDOW="1", PC_DEFER_CONFLICT="1")
            for keys in (["shared", "partition"] if i % 2 else ["partition", "shared"]):
                with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as tmp:
                    line = subprocess.check_output([binary, mode, tmp, keys, "4"],
                                                   text=True, env=env, timeout=120)
                    writer.writerow([engine, keys, i+1, *line.strip().split(",")])
                    f.flush()
