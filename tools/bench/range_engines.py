"""Initial snapshot held, all keys populated. Four durable writers."""
import csv
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile

rust, native, out = sys.argv[1:4]
engines = ["history", "sqlite-wal", "lmdb", "grouped", "redb", "rocksdb"]
def trace(command, env, tmp):
    # Per-thread files avoid unfinished/resumed pairs on concurrent writes.
    env["PC_AUDIT"] = "1"
    prefix = tmp + "/audit"
    calls = ["fsync","fdatasync","msync","sync_file_range","pwrite64","write"]
    result = subprocess.check_output(
        ["strace","--seccomp-bpf","-ff","-ttt","-s","24","-o",prefix,"-e","trace=openat,"+",".join(calls),*command],
        text=True, env=env, timeout=180)
    lines = [line for f in Path(tmp).glob("audit.*") for line in f.read_text().splitlines()]
    def marker(name):
        stamp, = [s.split()[0] for s in lines if 'write(2, "' + name in s]
        return stamp
    start, end = marker("PC_BEGIN"), marker("PC_END")
    assert start < end
    selected = [s for s in lines if start <= s.split()[0] < end]
    counts = []
    for call in calls[:4]:
        hits = [s for s in selected if s.split()[1].startswith(call+"(")]
        assert all(s.endswith(" = 0") for s in hits)
        counts.append(len(hits))
    flags = sum("openat(" in s and re.search(r"O_D?SYNC\b",s) is not None for s in lines)
    writes = sum(" pwrite64(" in s for s in selected)
    return [result.split(",")[1],*counts,flags,writes]

audit = sys.argv[4:] == ["audit"]
stream = sys.argv[4:] == ["stream"]
admission = sys.argv[4:] == ["admission"]
wide = admission or stream or audit or sys.argv[4:] == ["wide"]
if wide or sys.argv[4:] == ["ordered"]:
    engines.append("ordered-range")
if admission:
    engines = ["history","grouped"]
with open(out, "w") as f:
    writer = csv.writer(f, lineterminator="\n")
    fields = "retries,fsync,fdatasync,msync,sync_file_range,sync_opens,pwrite64" if audit else "wall_ns,retries,p50_ns,p99_ns,max_ns"
    writer.writerow(("engine,keys,round,"+fields).split(","))
    for i in range(3 if audit else 8 if stream or admission else len(engines)):
        j = i % len(engines)
        for engine in engines[j:] + engines[:j]:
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
                variants = [False]
                if admission or stream and engine in ("lmdb","sqlite-wal","redb"):
                    variants = [False,True] if (i//2)%2 == 0 else [True,False]
                for optimized in variants:
                    option = "PC_ADMISSION" if admission else "PC_STREAM"
                    env.pop(option,None)
                    if optimized:
                        env[option]="1"
                    label = engine+("-gate" if admission else "-stream") if optimized else engine
                    with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as tmp:
                        command = [binary, mode, tmp, keys, "4"]
                        if audit:
                            values = trace(command, env, tmp)
                        else:
                            line = subprocess.check_output(command, text=True, env=env, timeout=120)
                            values = line.strip().split(",")
                        writer.writerow([label, keys, i+1, *values])
                        f.flush()
