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
drain = bool(os.getenv("REGISTER_DRAIN"))
compare = bool(os.getenv("COMPARE_CACHE"))
with open(dest,'x') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow(['trial','position','engine','sha256','width','start','ns']+(['drain_ns'] if drain else []))
    for t in range(30 if drain else 10):
        payload=trace(473+t,512)
        digest=hashlib.sha256(payload).hexdigest()
        order=plans[t%5:]+plans[:t%5]
        if t%10>=5:
            order.reverse()
        for j,engine in enumerate(order):
            print(t,engine,flush=True)
            with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as d:
                cmd=[native if engine in ('lmdb','rocksdb') else rust,engine,d,'512']
                load=subprocess.check_output(cmd+['load'],env=env,input=payload,timeout=120)
                extra=[int(load.splitlines()[0])] if drain and engine not in ("lmdb","redb") else ([""] if drain else [])
                variants=[engine]
                if compare and engine=='pc':
                    variants=['pc','cached'] if t%2==0 else ['cached','pc']
                for variant in variants:
                    read_env=env.copy()
                    if variant=='cached':
                        read_env['REGISTER_CACHE']='1'
                    else:
                        read_env.pop('REGISTER_CACHE',None)
                    lines=subprocess.check_output(cmd+['verify'],env=read_env,input=payload,timeout=120)
                    rows=[tuple(map(int,line.split(b','))) for line in lines.splitlines()]
                    assert [n for n,i,ns in rows]==[1,8,32,256]*256
                    if not j and variant==variants[0]:
                        expected=[i for n,i,ns in rows]
                    assert [i for n,i,ns in rows]==expected
                    w.writerows([t,j,variant,digest,*row,*extra] for row in rows)
                    f.flush()
