"""Durable single-writer synthetic registrations on five fresh databases."""
import csv
import hashlib
import os
from registration_trace import trace
import subprocess
import sys
import tempfile
import time

rust, native, dest, size, *extra = sys.argv[1:]
widths = list(map(int, extra)) or [1]
n = int(size)
assert 0 < n < 2**32
plans = ['pc','redb','lmdb','sqlite','rocksdb']

assert all(w>0 and n%w==0 for w in widths)
with open(dest,'w') as f:
    w = csv.writer(f,lineterminator='\n')
    w.writerow(['trial','position','engine','sha256','id','commit_ns','point_ns','process_ns']+(['width'] if extra else []))
    for t in range(10):
        payload = trace(473+t,n)
        digest = hashlib.sha256(payload).hexdigest()
        i = t%5
        order = plans[i:] + plans[:i]
        if t>=5:
            order.reverse()
        for j, engine in enumerate(order):
            for width in (widths if t%2==0 else widths[::-1]):
                os.environ["REGISTER_WIDTH"]=str(width)
                print(t,engine,width,flush=True)
                with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as d:
                    cmd=[native if engine in ('lmdb','rocksdb') else rust,engine,d,size]
                    start=time.perf_counter_ns()
                    lines=subprocess.check_output(cmd+['load'],input=payload,timeout=240).splitlines()
                    elapsed=time.perf_counter_ns()-start
                    assert len(lines)==n//width
                    assert subprocess.check_output(cmd+['verify'],input=payload,timeout=240)==b''
                    for k,line in enumerate(lines):
                        write,read=map(int,line.split(b','))
                        w.writerow([t,j,engine,digest,k,write,read,elapsed]+([width] if extra else []))
                    f.flush()
