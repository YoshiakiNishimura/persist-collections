"""Linux: evict only a private synthetic arena before each fresh reader."""
import csv
import ctypes
import hashlib
import mmap
import os
from pathlib import Path
import subprocess
import sys
import tempfile

exe,dest=sys.argv[1:]
env=dict(os.environ,MIXED_LARGE='1')
libc=ctypes.CDLL(None,use_errno=True)
libc.mincore.argtypes=(ctypes.c_void_p,ctypes.c_size_t,ctypes.c_void_p)
libc.mincore.restype=ctypes.c_int

def resident(fd):
    with mmap.mmap(fd,0,access=mmap.ACCESS_COPY) as m:
        flags=(ctypes.c_ubyte*((len(m)+mmap.PAGESIZE-1)//mmap.PAGESIZE))()
        ptr=ctypes.addressof(ctypes.c_char.from_buffer(m))
        if libc.mincore(ptr,len(m),flags):
            raise OSError(ctypes.get_errno(),'mincore')
        return sum(x&1 for x in flags)

with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as root,open(dest,'x') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow(['trial','position','pattern','resident_before','resident_after','build_ns','index_bytes',
                'query_phase_ns','build_read_bytes','build_major','build_minor','query_read_bytes',
                'query_major','query_minor','timed_ns','trace_sha256'])
    subprocess.run([exe,'pc',root,'0','1'],check=True,env=env,timeout=180)
    arena=max(Path(root).glob('pages.*'),key=lambda p:p.stat().st_size)
    with arena.open('rb') as source:
        fd=source.fileno()
        os.fsync(fd)
        print(arena.stat().st_size,mmap.PAGESIZE,flush=True)
        patterns=['random','normal','sequential']
        for trial in range(18):
            order=patterns[trial%3:]+patterns[:trial%3]
            if trial%6>=3:
                order.reverse()
            expected=None
            for j,p in enumerate(order):
                os.posix_fadvise(fd,0,0,os.POSIX_FADV_DONTNEED)
                before=resident(fd)
                lines=subprocess.check_output([exe,'mapped_leaf',root,str(485+trial),'1',p],
                                              env=env,timeout=180).splitlines()
                after=resident(fd)
                header,build,size=lines.pop(0).split(b',')
                tag,*counters=lines.pop().split(b',')
                assert header==b'index' and tag==b'profile' and len(lines)==8192
                trace=hashlib.sha256(b'\n'.join(l.rsplit(b',',1)[0] for l in lines)).hexdigest()
                if expected is None:
                    expected=trace
                assert trace==expected
                timed=sum(int(l.rsplit(b',',1)[1]) for l in lines)
                w.writerow([trial,j,p,before,after,int(build),int(size),*map(int,counters),timed,trace])
                f.flush()
                print(trial,p,before,after,int(build)//1000000,flush=True)
