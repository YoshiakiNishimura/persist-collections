"""Audit first-pass COW requested offsets separately from timed runs (Linux)."""
import csv
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

binary, output = sys.argv[1:]
page = os.sysconf("SC_PAGE_SIZE")
env = dict(os.environ, PC_LEAF_BYTES=str(page), PC_RANDOM="1")
with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as d:
    root = Path(d)
    subprocess.run([binary,"pc",d,"load"],env=env,check=True)
    log = root / "trace"
    subprocess.run(["strace","-qq","-y","-s","0","-e","trace=pread64","-o",str(log),
                    binary,"pc",d,"read"],env=env,check=True,stdout=subprocess.DEVNULL)
    pages, = [p for p in root.glob("pages.*") if p.stat().st_size]
    pattern = re.compile(r"pread64\(\d+<"+re.escape(str(pages))+r">, .*, (\d+), (\d+)\)\s+= (\d+)$")
    calls = []
    for line in log.read_text().splitlines():
        if str(pages) in line:
            match = pattern.fullmatch(line)
            assert match, line
            requested, offset, got = map(int, match.groups())
            assert requested == got
            calls.append((offset, got))
    by_type = {0:set(), 1:set()}
    leaves = 0
    i = 0
    with pages.open("rb") as f, open(output,"w") as g:
        w = csv.writer(g,lineterminator="\n")
        w.writerow(["type","offset","record_bytes","requested_bytes","page_offset","os_pages","pread_calls"])
        while leaves < 2048:
            begin = i
            offset, size = calls[i]
            i += 1
            f.seek(offset)
            length = int.from_bytes(f.read(4),"little") + 4
            assert f.read(5) == b"PCSN\x01"
            kind = f.read(1)[0]
            while size < length:
                pos, n = calls[i]
                i += 1
                assert pos == offset + size
                size += n
            blocks = range(offset//page,(offset+size-1)//page+1)
            by_type[kind].update(blocks)
            w.writerow([["leaf","branch"][kind],offset,length,size,offset%page,len(blocks),i-begin])
            leaves += kind == 0
    print(i,len(calls)-i,len(by_type[0]),len(by_type[1]),len(by_type[0] | by_type[1]))
