"""Linux: evict only a private synthetic arena before each fresh reader."""
import csv
import ctypes
import hashlib
import mmap
import os
from pathlib import Path
import subprocess
import random
import re
import shutil
import sys
import tempfile

exe,dest,*opts=sys.argv[1:]
assert opts in ([], ["--fragmented"])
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
                'query_major','query_minor','timed_ns','trace_sha256'] + (['layout','extents','arena_sha256'] if opts else []))
    subprocess.run([exe,'pc',root,'0','1'],check=True,env=env,timeout=180)
    arena=max(Path(root).glob('pages.*'),key=lambda p:p.stat().st_size)
    arms = [(arena, p) for p in ('random','normal','sequential')]
    metadata = {}
    if opts:
        other = Path(root) / 'fragmented'
        other.mkdir()
        for path in Path(root).iterdir():
            if path not in (other, arena) and path.is_file():
                shutil.copyfile(path, other/path.name)
        copy = other/arena.name
        size = arena.stat().st_size
        chunk = 256*1024
        offsets = list(range(0,size,chunk))
        random.Random(491).shuffle(offsets)
        with copy.open('xb') as dst, arena.open('rb') as src:
            for off in offsets:
                os.posix_fallocate(dst.fileno(),off,min(chunk,size-off))
            shutil.copyfileobj(src,dst)
        for path in (arena,copy):
            with path.open('rb') as src:
                os.fsync(src.fileno())
                digest = hashlib.file_digest(src,'sha256').hexdigest()
            info = subprocess.check_output(['/usr/sbin/filefrag',str(path)],env=dict(os.environ,LC_ALL='C'))
            count = int(re.search(rb'(\d+) extents? found',info)[1])
            metadata[path] = ['original' if path==arena else 'fragmented',count,digest]
            print(metadata[path],flush=True)
        assert metadata[copy][2]==metadata[arena][2] and metadata[copy][1]>metadata[arena][1]
        arms = [(a,p) for a in (arena,copy) for p in ('normal','sequential')]
    n = len(arms)
    for trial in range(20 if opts else 18):
        order=arms[trial%n:]+arms[:trial%n]
        if trial//n%2:
            order.reverse()
        expected=None
        for j,(path,p) in enumerate(order):
            with path.open('rb') as source:
                fd=source.fileno()
                os.fsync(fd)
                os.posix_fadvise(fd,0,0,os.POSIX_FADV_DONTNEED)
                before=resident(fd)
                lines=subprocess.check_output([exe,'mapped_leaf',str(path.parent),str(485+trial),'1',p],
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
                w.writerow([trial,j,p,before,after,int(build),int(size),*map(int,counters),timed,trace]+metadata.get(path,[]))
                f.flush()
                print(trial,p,before,after,int(build)//1000000,flush=True)
