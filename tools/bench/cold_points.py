"""Matched point traces, separate syscall passes, and guest-page-sized layouts."""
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

rust,native,dest,*options=sys.argv[1:]
retain=options==["--retain"]
tail=retain or options==["--tail"]
base={k:v for k,v in os.environ.items() if not k.startswith(('MIXED_','STARTUP_','WARM_','PAIRED_','RANGE_'))}
base.update(MIXED_LARGE='1',COLD_RANGES='1',RANGE_VARIABLE='1',RANGE_SKEW='1',
            RANGE_MIX='0',RANGE_PROFILE='1')
plans=['pc1','rocksdb','pc2','pc4','pc2normal']
if tail:
    plans=['pc2','pc2normal','rocksdb','pc2tail','pc2tailnormal']
if retain:
    plans=['pc2normal','pc2tailnormal','rocksdb','pc2keep','pc2keepnormal']
with tempfile.TemporaryDirectory(dir=base['TMPDIR']) as root,open(dest,'x') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow('trial,pos,plan,audit,bytes,open_ns,blocks,reads,requested,aligned,io_ns,latencies_ns'.split(',')+(['misses','hits','leaf_calls','branch_calls','branch_tail'] if tail else []))
    def run(plan,seed,audit=False):
        env=base.copy()
        path=Path(root)/plan.removesuffix('normal').removesuffix('tail').removesuffix('keep')
        path.mkdir(exist_ok=True)
        if plan=='rocksdb':
            args=[native,'rocksdb']
        else:
            unit=str(mmap.PAGESIZE*int(plan[2]))
            env.update(MIXED_LEAF_BYTES=unit,MIXED_PADDING='full',MIXED_PREDICT='1',STARTUP_SCRATCH=unit)
            if plan=='pc1':
                env.pop('STARTUP_SCRATCH')
            if not plan.endswith('normal'):
                env['MIXED_RANDOM_IO']='1'
            if 'tail' in plan:
                env['STARTUP_TAIL']='1'
            if 'keep' in plan:
                env['STARTUP_RETAIN']='1'
            if tail and audit:
                env['RANGE_SPANS']='1'
            args=[rust,'borrow_branch']
        args.extend([path,str(seed),'1'])
        if not seed:
            subprocess.run(args,env=env,check=True,timeout=180)
            return
        trace=Path(root)/'calls'
        if audit:
            args=['strace','-T','-s','12','-qq','-o',trace,'-e','trace=pread64,write',*args]
        size=0
        for p in path.rglob('*'):
            if p.is_file() and p.stat().st_size:
                size+=p.stat().st_size
                with p.open('rb') as src:
                    fd=src.fileno()
                    os.fsync(fd)
                    for _ in range(30):
                        os.posix_fadvise(fd,0,0,os.POSIX_FADV_DONTNEED)
                        if not resident(fd):
                            break
                        time.sleep(.02)
                    assert not resident(fd)
        before=resource.getrusage(resource.RUSAGE_CHILDREN).ru_inblock
        result=subprocess.run(args,env=env,capture_output=True,text=True,timeout=90)
        assert not result.returncode,result.stderr
        blocks=resource.getrusage(resource.RUSAGE_CHILDREN).ru_inblock-before
        setup=int(re.search(r'BEGIN,(\d+)',result.stderr).group(1))
        rows=[tuple(map(int,x.split(','))) for x in result.stdout.splitlines()]
        assert len(rows)==301 and all(width==1 for width,k,t in rows)
        keys=[k for width,k,t in rows]
        assert len(set(keys))==301
        perf=['']*4
        if audit:
            log=trace.read_text(errors='replace').split('BEGIN,')[1].split('END')[0]
            matches=re.findall(r'pread64\(.*?, (\d+), (\d+)\)\s+=\s+\d+ <([\d.]+)>',log)
            assert len(matches)==log.count('pread64(')>0
            perf=[len(matches),sum(int(n) for n,o,t in matches),
                  sum(int(o)%mmap.PAGESIZE==0 for n,o,t in matches),
                  round(sum(float(t) for n,o,t in matches)*1e9)]
        extra=[]
        if tail:
            extra=['']*5
            if audit and plan!='rocksdb':
                spans=[tuple(map(int,m)) for m in re.findall(r'SPAN,(\d+),(\d+)',result.stderr)]
                assert len(spans)==len(keys)
                misses,hits=map(int,re.search(r'CACHE,(\d+),(\d+)',result.stderr).groups())
                offsets=[int(o) for _,o,_ in matches]
                leaves=[o for o in offsets if any(a<=o<b for a,b in spans)]
                end=(path/'pages.0').stat().st_size
                expected={a for a,b in spans if 'keep' not in plan or a<end-2**20}
                assert expected<=set(leaves)
                branches=[o for o in offsets if o not in set(leaves)]
                end=(path/'pages.0').stat().st_size
                extra=[misses,hits,len(leaves),len(branches),sum(o>=end-2**20 for o in branches)]
        w.writerow([i,pos,plan,int(audit),size,setup,blocks,*perf,' '.join(str(t) for _,_,t in rows),*extra])
        f.flush()
        return keys
    for plan in (['pc2','rocksdb'] if tail else plans[:-1]):
        run(plan,0)
    for trial in range(25):
        i=trial%20
        order=plans[i%5:]+plans[:i%5]
        if i%10>=5:
            order.reverse()
        expected=None
        for pos,plan in enumerate(order):
            keys=run(plan,523+i,trial>=20)
            if expected is None:
                expected=keys
            assert expected==keys
