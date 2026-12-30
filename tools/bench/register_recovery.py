"""Measure close vs kill after all acknowledged batches, then verify all values."""
import csv
import hashlib
import os
from pathlib import Path
import select
import signal
import subprocess
import sys
import tempfile
import time

from registration_trace import trace

rust, native, dest, *candidate = sys.argv[1:]
assert len(candidate) <= 1
plans = ['pc'] if candidate else ['pc','redb','lmdb','sqlite','rocksdb']
with open(dest,'x') as f:
    w = csv.writer(f,lineterminator='\n')
    w.writerow(['trial','position','engine','sha256','mode','load_ns','open34_ns','files_bytes'] + (['version','rank'] if candidate else []))
    for t in range(30):
        payload = trace(473+t,512)
        digest = hashlib.sha256(payload).hexdigest()
        i = t%len(plans)
        order = plans[i:] + plans[:i]
        if t%10>=5:
            order.reverse()
        for j, engine in enumerate(order):
            for mode in (['close','kill'] if t%2==0 else ['kill','close']):
                env = dict(os.environ, REGISTER_WIDTH=os.environ.get('REGISTER_WIDTH','8'), REGISTER_EXIT=mode)
                print(t,engine,mode,flush=True)
                with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as d:
                    cmd=[native if engine in ('lmdb','rocksdb') else rust,engine,d,'512']
                    start=time.perf_counter_ns()
                    if mode=='close':
                        subprocess.run(cmd+['load'],env=env,input=payload,check=True,timeout=120)
                    else:
                        with subprocess.Popen(cmd+['load'],env=env,stdin=subprocess.PIPE,
                                              stdout=subprocess.PIPE) as child:
                            try:
                                child.stdin.write(payload)
                                child.stdin.close()
                                if not select.select([child.stdout],[],[],120)[0] or child.stdout.readline()!=b'ready\n':
                                    raise RuntimeError('missing acknowledgement')
                            finally:
                                child.kill()
                            if child.wait()!=-signal.SIGKILL:
                                raise RuntimeError('unexpected exit')
                    elapsed=time.perf_counter_ns()-start
                    size=sum(p.stat().st_size for p in Path(d).rglob('*') if p.is_file())
                    versions = [('baseline',cmd[0])]
                    if candidate:
                        versions.append(('candidate',candidate[0]))
                        if (t + (mode=='kill'))%2:
                            versions.reverse()
                    for rank,(version,exe) in enumerate(versions):
                        verify=[exe,*cmd[1:],'verify']
                        if (version=="candidate" and os.getenv("COMPARE_OVERLAP")) or (not candidate and os.getenv("REGISTER_OVERLAP")):
                            env=dict(env,REGISTER_OVERLAP="1")
                        else:
                            env.pop("REGISTER_OVERLAP",None)
                        recovery=int(subprocess.check_output(verify,env=env,input=payload,timeout=120))
                        w.writerow([t,j,engine,digest,mode,elapsed,recovery,size]
                                   + ([version,rank] if candidate else []))
                    f.flush()
