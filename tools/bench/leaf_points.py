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

exe, dest, *options = sys.argv[1:]
assert options in ([],['--placement'],['--packing'])
packing = options==['--packing']
placement = bool(options)
env = dict(os.environ, MIXED_LARGE='1', STARTUP_POINTS='1', MIXED_RANDOM_IO='1')
for key in ('MIXED_LEAF_BYTES','MIXED_PADDING','MIXED_AUDIT','MIXED_PREDICT'):
    env.pop(key,None)
layouts = ('packed','16','8','full') if placement else (0,mmap.PAGESIZE)
if packing:
    layouts = ('packed','full','predict-packed','predict-full')

def load_env(limit):
    result = dict(env,MIXED_LEAF_BYTES=str(mmap.PAGESIZE),MIXED_PADDING=limit.split('-')[-1])
    if limit.startswith('predict-'):
        result['MIXED_PREDICT']='1'
    return result

modes = ('point_branch','mapped_point_branch') if placement else ('pc','point_branch','mapped_point_branch')
audit = {}
plans = [(limit, mode) for limit in layouts for mode in modes]
with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as root, open(dest,'x') as f:
    w = csv.writer(f,lineterminator='\n')
    w.writerow(['trial','position','budget','mode','file_bytes','resident','open_ns',
                'first_ns','sum32_ns','sum1024_ns','input_blocks','major','trace_sha256']+(['leaves','crossing','minor','p50_ns','p99_ns','unit'] if placement else []))
    if packing:
        with open(dest+'.build','x') as build_file:
            builds = csv.writer(build_file,lineterminator='\n')
            builds.writerow(['trial','position','layout','ns','rss_kib','output_blocks'])
            for t in range(8):
                order = layouts[t%4:]+layouts[:t%4]
                for pos,layout in enumerate(order if t<4 else reversed(order)):
                    with tempfile.TemporaryDirectory(dir=root) as tmp:
                        start = time.perf_counter_ns()
                        pid = os.posix_spawn(exe,[exe,'pc',tmp,'0','1'],load_env(layout))
                        _,status,usage = os.wait4(pid,0)
                        elapsed = time.perf_counter_ns()-start
                        assert status==0
                        builds.writerow([t,pos,layout,elapsed,usage.ru_maxrss,usage.ru_oublock])
                print('build',t,flush=True)
    for limit in layouts:
        path = Path(root)/str(limit)
        path.mkdir()
        load = dict(env,MIXED_LEAF_BYTES=str(limit)) if limit else env
        if placement:
            load = load_env(limit)
        subprocess.run([exe,'pc',path,'0','1'],env=load,check=True,timeout=180)
        if placement:
            counts = subprocess.check_output([exe,'point_branch',path,'1','1'],
                                             env=dict(env,MIXED_AUDIT='1'),timeout=180)
            audit[limit] = list(map(int,counts.split(b',')))
            print(limit,audit[limit],flush=True)
            assert audit[limit][0]==audit[limit.replace('full','packed')][0]
            if limit.endswith('full'):
                assert audit[limit][1]==0
    for trial in range(2*len(plans)):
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
            extra = []
            if placement:
                ordered = sorted(ns)
                extra = audit[limit]+[after.ru_minflt-before.ru_minflt,ordered[511],ordered[1013],mmap.PAGESIZE]
            w.writerow([trial,j,limit,mode,arena.stat().st_size,remaining,setup,ns[0],sum(ns[:32]),sum(ns),
                        after.ru_inblock-before.ru_inblock,after.ru_majflt-before.ru_majflt,trace]+extra)
            f.flush()
            print(trial,limit,mode,sum(ns)//1000000,flush=True)
