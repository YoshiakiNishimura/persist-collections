"""Discard only an isolated benchmark arena, while its reader is paused."""
from arena_residency import resident
import csv
import mmap
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import tempfile
import time


def discard(fd):
    os.fsync(fd)
    for _ in range(30):
        os.posix_fadvise(fd,0,0,os.POSIX_FADV_DONTNEED)
        if not resident(fd):
            return
        time.sleep(.02)
    raise RuntimeError('guest arena still resident')


rust,dest=sys.argv[1:]
base={k:v for k,v in os.environ.items() if not k.startswith(('MIXED_','STARTUP_','WARM_','PAIRED_','RANGE_'))}
unit=str(2*mmap.PAGESIZE)
base.update(MIXED_LARGE='1',COLD_RANGES='1',RANGE_VARIABLE='1',RANGE_SKEW='1',
            RANGE_MIX='0',RANGE_PROFILE='1',RANGE_PAUSE='1',MIXED_LEAF_BYTES=unit,
            MIXED_PADDING='full',MIXED_PREDICT='1',STARTUP_SCRATCH=unit)
plans=[(p,drop) for p in ['plain','warm','retain'] for drop in (0,1)]
with tempfile.TemporaryDirectory(dir=base['TMPDIR']) as root,open(dest,'x') as out:
    path=Path(root)/'db'
    path.mkdir()
    cmd=[rust,'borrow_branch',path]
    subprocess.run(cmd+['0','1'],env=base,check=True,timeout=180)
    w=csv.writer(out,lineterminator='\n')
    w.writerow('seed,position,plan,drop,audit,setup_ns,before_pages,ready_pages,after_pages,blocks,calls,requested,ns'.split(','))
    for i in range(30):
        audit=i>=24
        seed=527+(i%24)
        order=plans[i%6:]+plans[:i%6]
        if i%12>=6:
            order.reverse()
        expected=None
        for j,(plan,drop) in enumerate(order):
            env=base.copy()
            if plan=='warm':
                env['STARTUP_TAIL']='1'
            if plan=='retain':
                env['STARTUP_RETAIN']='1'
            args=cmd+[str(seed),'1']
            trace=Path(root)/'trace'
            if audit:
                args=['strace','-s','12','-qq','-o',trace,'-e','trace=pread64,write',*args]
            for file in path.rglob('*'):
                if file.is_file() and file.stat().st_size:
                    with file.open('rb') as f:
                        discard(f.fileno())
            usage=resource.getrusage(resource.RUSAGE_CHILDREN).ru_inblock
            with (path/'pages.0').open('rb') as f, subprocess.Popen(
                    args,env=env,stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,text=True) as p:
                try:
                    marker=p.stderr.readline()
                    assert marker.startswith('READY,'),marker
                    setup=int(marker.split(',')[1])
                    fd=f.fileno()
                    before=resident(fd)
                    if drop:
                        discard(fd)
                    ready=resident(fd)
                    assert not drop or ready==0
                    stdout,stderr=p.communicate('go\n',timeout=60)
                    assert p.returncode==0,stderr
                    after=resident(fd)
                finally:
                    if p.poll() is None:
                        p.kill()
            blocks=resource.getrusage(resource.RUSAGE_CHILDREN).ru_inblock-usage
            widths,keys,ns=zip(*(map(int,row.split(',')) for row in stdout.splitlines()))
            assert len(keys)==len(set(keys))==301 and set(widths)=={1}
            if expected is None:
                expected=keys
            assert keys==expected
            calls=requested=''
            if audit:
                log=trace.read_text(errors='replace').split('BEGIN,')[1].split('END')[0]
                sizes=re.findall(r'pread64\(.*?, (\d+), \d+\)\s+=\s+\d+',log)
                assert len(sizes)==log.count('pread64(')>0
                calls,requested=len(sizes),sum(map(int,sizes))
            w.writerow([seed,j,plan,drop,int(audit),setup,before,ready,after,blocks,calls,requested,' '.join(map(str,ns))])
            out.flush()
