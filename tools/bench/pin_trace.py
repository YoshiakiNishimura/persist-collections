"""Separate syscall sample including setup and reopen, not a latency measurement."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

rust, native = sys.argv[1:3]
ranges = sys.argv[3:] == ["ranges"]
env = dict(os.environ, PC_PIN="1", PC_CAPTURE="one",
           PC_HISTORY_LIMIT=str(os.sysconf("SC_PAGE_SIZE")))
print("engine,keys,fsync,fdatasync,msync,sync_open,write_bytes")
for engine in ["history", "sqlite-wal", "lmdb", "redb", "rocksdb"] + (["grouped"] if ranges else []):
    mode = "history" if engine == "grouped" else engine
    for k in ("PC_CERTIFY_US", "PC_ADAPT_WINDOW", "PC_DEFER_CONFLICT", "PC_CERT_STATS"):
        env.pop(k, None)
    if engine == "grouped":
        env.update(PC_CERTIFY_US="180", PC_ADAPT_WINDOW="1", PC_DEFER_CONFLICT="1")
    binary = native if engine in ("lmdb", "rocksdb") else rust
    for keys in (("partition", "shared") if ranges else ("split", "hot")):
        with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as tmp:
            db = Path(tmp)/"db"
            db.mkdir()
            trace = Path(tmp)/"trace"
            subprocess.run(["strace", "-ff", "-qq", "-y", "-o", trace, "-e",
                            "trace=write,writev,pwrite64,pwritev,pwritev2,fsync,fdatasync,msync,openat",
                            binary, mode, db, keys, "4"], env=env, check=True, stdout=subprocess.DEVNULL)
            lines = [line for f in Path(tmp).glob("trace.*")
                     for line in f.read_text(errors="replace").splitlines()
                     if f"<{db}" in line or line.startswith("msync(")]
            def count(name):
                return sum(x.startswith(name+"(") and x.endswith("= 0") for x in lines)
            writes = [int(m[1]) for x in lines
                      if (m := re.match(r"(?:write|writev|pwrite64|pwritev2?)\(.*\)\s+= (\d+)$", x))]
            sync = any(re.match(r"openat\(.*\bO_D?SYNC\b.*\)\s+= \d+", x) for x in lines)
            assert count("fsync")+count("fdatasync")+count("msync") or sync
            print(engine, keys, count("fsync"), count("fdatasync"), count("msync"),
                  int(sync), sum(writes), sep=",", flush=True)
