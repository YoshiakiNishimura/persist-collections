"""Linux private-store cold point reads, fresh process per trial."""
import csv
import hashlib
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

rust, native, dest = sys.argv[1:]
plans = ['pc','sqlite','lmdb','redb','rocksdb','mapped_point_branch']
env = dict(os.environ, MIXED_LARGE='1', STARTUP_POINTS='1')

with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as root, open(dest,'x') as f:
    w = csv.writer(f,lineterminator='\n')
    w.writerow(['trial','position','engine','open_ns','first_ns','sum32_ns','sum1024_ns',
                'input_blocks','major','trace_sha256'])
    def run(engine, seed):
        path = Path(root)/('pc' if engine.startswith('mapped') else engine)
        path.mkdir(exist_ok=True)
        exe = native if engine in ('rocksdb','lmdb') else rust
        if seed:
            for p in path.rglob('*'):
                if p.is_file() and p.stat().st_size:
                    with p.open('rb') as src:
                        os.fsync(src.fileno())
                        os.posix_fadvise(src.fileno(),0,0,os.POSIX_FADV_DONTNEED)
        return subprocess.check_output([exe,engine,path,str(seed),'1'],env=env,timeout=180)
    for engine in plans[:5]:
        print('load',engine,flush=True)
        run(engine,0)
    for trial in range(12):
        i = trial%6
        order = plans[i:]+plans[:i]
        if trial>=6:
            order.reverse()
        expected = None
        for j,engine in enumerate(order):
            before = resource.getrusage(resource.RUSAGE_CHILDREN)
            header,*rows = run(engine,492+trial).splitlines()
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            assert header.startswith(b'open,')
            setup = int(header.split(b',')[1])
            keys,ns = zip(*(tuple(map(int,line.split(b','))) for line in rows))
            assert len(set(keys))==len(keys)==1024
            if expected is None:
                expected = keys
            assert keys==expected
            trace = hashlib.sha256(str(keys).encode()).hexdigest()
            w.writerow([trial,j,engine,setup,ns[0],sum(ns[:32]),sum(ns),
                        after.ru_inblock-before.ru_inblock,after.ru_majflt-before.ru_majflt,trace])
            f.flush()
            print(trial,engine,setup//1000,sum(ns)//1000,flush=True)
