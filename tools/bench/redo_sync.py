"""Linux syscall counts only. Exclude setup and reopen; include the final checkpoint."""
import os
import re
import subprocess
import sys
import tempfile

env = {k:v for k,v in os.environ.items() if not k.startswith("PC_")}
env.update(PC_INSERT_DETAIL="1", PC_REDO_KEYS="64")
print("engine,fsync,fdatasync,write_bytes")
for engine in ("pc", "redo"):
    with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as directory:
        cmd = ["strace","-f","--seccomp-bpf","-qq","-y","-s","32","-e",
               "trace=write,writev,pwrite64,pwritev,fsync,fdatasync",
               sys.argv[1],engine,directory,"1","insert"]
        p = subprocess.run(cmd,env=env,capture_output=True,check=True,text=True,errors="replace")
        data = p.stderr.rsplit("BEGIN-UPDATES",1)[1].split("END-UPDATES")[0]
        lines = [x for x in data.splitlines() if "<"+directory+"/" in x]
        def count(call):
            return sum(bool(re.search(r"\b"+call+r"\(.*\)\s+= 0$",x)) for x in lines)
        writes = [int(m[1]) for x in lines
                  if (m := re.search(r"\b(?:write|writev|pwrite64|pwritev)\(.*\)\s+= (\d+)$",x))]
        assert writes and count("fsync")+count("fdatasync") >= 1024
        print(engine,count("fsync"),count("fdatasync"),sum(writes),sep=",")
