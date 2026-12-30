"""Warm inclusive body scans after a clean reopen. Validate all engines' bounds."""
import csv
import hashlib
import os
import subprocess
import sys
import tempfile

from registration_trace import trace

rust,native,dest=sys.argv[1:]
plans=['pc','redb','lmdb','sqlite','rocksdb']
env=dict(os.environ,REGISTER_WIDTH='8',REGISTER_RANGE='1')
with open(dest,'x') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow(['trial','position','engine','sha256','width','start','ns'])
    for t in range(10):
        payload=trace(473+t,512)
        digest=hashlib.sha256(payload).hexdigest()
        order=plans[t%5:]+plans[:t%5]
        if t>=5:
            order.reverse()
        for j,engine in enumerate(order):
            print(t,engine,flush=True)
            with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as d:
                cmd=[native if engine in ('lmdb','rocksdb') else rust,engine,d,'512']
                subprocess.check_output(cmd+['load'],env=env,input=payload,timeout=120)
                lines=subprocess.check_output(cmd+['verify'],env=env,input=payload,timeout=120)
                rows=[tuple(map(int,line.split(b','))) for line in lines.splitlines()]
                assert [n for n,i,ns in rows]==[1,8,32,256]*256
                if not j:
                    expected=[i for n,i,ns in rows]
                assert [i for n,i,ns in rows]==expected
                w.writerows([t,j,engine,digest,*row] for row in rows)
                f.flush()
