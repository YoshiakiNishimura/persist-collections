"""Compare the same point probes under different leaf and physical read policies."""
import csv
import hashlib
import mmap
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time
from arena_residency import resident

exe, dest = sys.argv[1:]
env = dict(os.environ, MIXED_LARGE='1', STARTUP_POINTS='1', MIXED_RANDOM_IO='1')
env.pop('MIXED_LEAF_BYTES', None)
plans = [(limit, mode) for limit in (0,mmap.PAGESIZE)
         for mode in ('pc','point_branch','mapped_point_branch')]
with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as root, open(dest,'x') as f:
    w = csv.writer(f,lineterminator='\n')
    w.writerow(['trial','position','budget','mode','file_bytes','resident','open_ns',
                'first_ns','sum32_ns','sum1024_ns','input_blocks','major','trace_sha256'])
    for limit in (0,mmap.PAGESIZE):
        path = Path(root)/str(limit)
        path.mkdir()
        load = dict(env,MIXED_LEAF_BYTES=str(limit)) if limit else env
        subprocess.run([exe,'pc',path,'0','1'],env=load,check=True,timeout=180)
    for trial in range(12):
        i = trial%len(plans)
        order = plans[i:]+plans[:i]
        if trial>=len(plans):
            order.reverse()
        expected = None
        for j,(limit,mode) in enumerate(order):
            path = Path(root)/str(limit)
            arena = max(path.glob('pages.*'),key=lambda p:p.stat().st_size)
            for p in path.iterdir():
                if p.is_file() and p.stat().st_size:
                    with p.open('rb') as src:
                        fd = src.fileno()
                        os.fsync(fd)
                        os.posix_fadvise(fd,0,0,os.POSIX_FADV_DONTNEED)
            with arena.open('rb') as src:
                for _ in range(20):
                    remaining = resident(src.fileno())
                    if remaining==0:
                        break
                    time.sleep(.02)
                    os.posix_fadvise(src.fileno(),0,0,os.POSIX_FADV_DONTNEED)
                assert not remaining
            before = resource.getrusage(resource.RUSAGE_CHILDREN)
            output = subprocess.check_output([exe,mode,path,str(492+trial),'1'],env=env,timeout=180)
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            header,*rows = output.splitlines()
            assert header.startswith(b'open,')
            setup = int(header.split(b',')[1])
            keys,ns = zip(*(tuple(map(int,line.split(b','))) for line in rows))
            assert len(set(keys))==len(keys)==1024
            if expected is None:
                expected = keys
            assert keys==expected
            trace = hashlib.sha256(str(keys).encode()).hexdigest()
            w.writerow([trial,j,limit,mode,arena.stat().st_size,remaining,setup,ns[0],sum(ns[:32]),sum(ns),
                        after.ru_inblock-before.ru_inblock,after.ru_majflt-before.ru_majflt,trace])
            f.flush()
            print(trial,limit,mode,sum(ns)//1000000,flush=True)
