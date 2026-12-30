"""Alternate pinned, positioned and paired readers on three identical passes."""
import csv
import mmap
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from arena_residency import resident

exe,dest,*opts=sys.argv[1:]
assert opts in ([],["--shift"])
shift=bool(opts)
unit=mmap.PAGESIZE
env={k:v for k,v in os.environ.items() if not k.startswith(('MIXED_', 'STARTUP_', 'WARM_', 'PAIRED_'))}
env.update(MIXED_LARGE='1',MIXED_PREDICT='1',MIXED_PADDING='full',MIXED_LEAF_BYTES=str(2*unit),
           MIXED_RANDOM_IO='1',PAIRED_BATCH='256',PAIRED_PERIOD='8',PAIRED_UNIT=str(unit))
plans=['positioned','mapped','auto']
if shift:
    plans.append('observed')
    env['PAIRED_SHIFT']='1'
n=len(plans)
with tempfile.TemporaryDirectory(dir=env['TMPDIR']) as root,open(dest,'x') as out:
    subprocess.run([exe,'pc',root,'0','1'],env=env,check=True)
    arena=max(Path(root).glob('pages.*'),key=lambda p:p.stat().st_size)
    w=csv.writer(out,lineterminator='\n')
    w.writerow(['trial','position','plan','phase','ns','mapped_batches','read_bytes','major']+(['warm_predictions'] if shift else []))
    for trial in range(2*n if shift else 12):
        order=plans[trial%n:]+plans[:trial%n]
        if trial%(2*n)>=n:
            order.reverse()
        for j,plan in enumerate(order):
            with arena.open('rb') as src:
                fd=src.fileno()
                os.fsync(fd)
                for _ in range(20):
                    os.posix_fadvise(fd,0,0,os.POSIX_FADV_DONTNEED)
                    if not resident(fd):
                        break
                    time.sleep(.02)
                assert not resident(fd)
            local=env.copy()
            if plan!='mapped':
                local['STARTUP_SCRATCH']=str(2*unit)
            if plan=='observed':
                local['PAIRED_OBSERVED']='1'
            if plan=='auto':
                local['PAIRED_AUTO']='1'
            mode='point_branch' if plan=='positioned' else 'mapped_point_branch'
            lines=subprocess.check_output([exe,mode,root,str(501+trial),'1'],env=local,timeout=180).splitlines()
            assert len(lines)==(5 if shift else 3)
            for phase,line in enumerate(lines):
                p,ns,mapped,read,major,*extra=map(int,line.split(b','))
                assert phase==p and 0<=mapped<=128
                if plan not in ('auto','observed') or (plan=='auto' and phase in (0,3)):
                    assert mapped==(128 if plan=='mapped' else 0)
                w.writerow([trial,j,plan,p,ns,mapped,read,major]+extra)
            out.flush()
            print(trial,plan,flush=True)
