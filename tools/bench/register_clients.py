"""Closed-loop registrations. One response per client after the shared commit."""
import csv
import hashlib
import os
import subprocess
import sys
import tempfile
from registration_trace import trace

rust, dest, *native = sys.argv[1:]
plans = [(c,b) for c in (1,4,8) for b in sorted({1,c})]
with open(dest,'w') as f:
    w = csv.writer(f,lineterminator='\n')
    w.writerow(['trial','position','engine','clients','limit','sha256','groups','client_times_ns'])
    for t in range(10 if native else 6):
        data = trace(512+t,544)
        digest = hashlib.sha256(data).hexdigest()
        engines = ['primed','sqlite','append']
        if native:
            engines = ['primed','sqlite','lmdb','redb','rocksdb']
        m = len(engines)
        order = [(e,c,b) for c,b in plans for e in engines[t%m:]+engines[:t%m]]
        if t>=m:
            order.reverse()
        for j,(e,c,b) in enumerate(order):
            with tempfile.TemporaryDirectory() as d, tempfile.TemporaryFile() as src:
                cmd = [native[0] if e in ('lmdb','rocksdb') else rust,e,d,'544']
                src.write(data)
                src.seek(0)
                env = dict(os.environ,REGISTER_CLIENTS=str(c),REGISTER_WIDTH=str(b))
                with subprocess.Popen(cmd+['load'],stdin=src,stdout=subprocess.PIPE,env=env) as p:
                    try:
                        groups = list(map(int,p.stdout.readline().split()))
                        assert sum(groups)==512 and 1<=min(groups)<=max(groups)<=b
                        times = [tuple(map(int,p.stdout.readline().split())) for _ in range(512)]
                        assert p.stdout.readline()==b'ready\n'
                    finally:
                        p.kill()
                        p.wait()
                    assert p.returncode==-9
                assert all(a<z for a,z in times)
                assert subprocess.check_output(cmd+['verify'],input=data,timeout=60)==b''
                w.writerow([t,j,e,c,b,digest,''.join(map(str,groups)),
                            ' '.join(str(v) for pair in times for v in pair)])
                f.flush()
