"""Same owned values and start keys across engines, one identical warmup."""
import csv
import time
import resource
from arena_residency import resident
import hashlib
import mmap
import os
from pathlib import Path
import subprocess
import sys
import tempfile

rust,native,dest,*opts=sys.argv[1:]
assert opts in ([],["--cold"],["--padding"],["--early"],["--variable"],["--learn"],["--five"],["--mix"])
mix=opts==['--mix']
five=mix or opts==['--five']
learn=five or opts==['--learn']
variable=learn or opts==['--variable']
padding=opts==["--padding"]
cold=bool(opts)
plans=['buffer','sqlite','redb','mapped','rocksdb','lmdb','prefix']
if cold:
    plans=plans[:-1]+['win32','win128','win512']
if padding:
    plans=['buffer','sqlite','win32','pad32','win128','pad128','win512','pad512']
if opts==['--early']:
    plans=['buffer','sqlite','pad32','new32','pad48','new48','pad64','new64']
unit=2*mmap.PAGESIZE
if variable:
    plans=['buffer','sqlite','new32','new48','new160','auto','low','high']
if learn:
    plans=['buffer','sqlite','new48','new160','auto','low','global','regional']
if five:
    plans=['buffer','sqlite','global','redb','regional','lmdb','half','rocksdb','double','lmdb_random']
if mix:
    plans=['buffer','sqlite','mapped','redb','regional','lmdb','rocksdb']
env={k:v for k,v in os.environ.items() if not k.startswith(('MIXED_', 'STARTUP_', 'WARM_', 'PAIRED_', 'RANGE_'))}
env.update(MIXED_LARGE='1',RANGE_SWEEP='1')
env.pop('COLD_RANGES',None)
if learn:
    env['RANGE_SKEW']='1'
if variable:
    env['RANGE_VARIABLE']='1'
if cold:
    env['COLD_RANGES']='1'
with tempfile.TemporaryDirectory(dir=env['TMPDIR']) as root,open(dest,'x') as out:
    def run(plan,seed):
        trace_plan=plan
        local=env.copy()
        if plan in ('half','double'):
            local['RANGE_SHIFT']='-1' if plan=='half' else '1'
            plan='regional'
        if plan=='lmdb_random':
            local['STARTUP_NORDAHEAD']='1'
            plan='lmdb'
        if plan in ('global','regional'):
            local['RANGE_LEARN']='1' if plan=='global' else '2'
            plan='auto'
        if variable and plan in ('auto','low','high'):
            local['RANGE_DENSITY']=str({'auto':7,'low':3,'high':14}[plan])
            plan='new160'
        mode=plan
        exe=native if plan in ('rocksdb','lmdb') else rust
        path=Path(root)/plan
        if plan in ('buffer','prefix','mapped') or plan.startswith(('win','pad','new')):
            path=Path(root)/'pc'
            mode='mapped_borrow_branch' if plan=='mapped' else 'borrow_branch'
            local.update(MIXED_LEAF_BYTES=str(unit),MIXED_PREDICT='1',MIXED_PADDING='full',
                         MIXED_RANDOM_IO='1',STARTUP_SCRATCH=str(unit))
            if plan.startswith('new'):
                local['RANGE_EARLY']='1'
            if plan.startswith(('pad','new')):
                local['RANGE_BOUNDARY']=str(unit)
            if plan.startswith(('win','pad','new')):
                local['RANGE_WINDOW']=str(int(plan[3:])*1024)
            if plan=='buffer':
                local['RANGE_ALIGNED']='1'
        elif plan=='sqlite':
            local.update(STARTUP_SQL_PAGE=str(unit),STARTUP_ROWID='1')
        path.mkdir(exist_ok=True)
        args=[exe,mode,path,str(seed),'1']
        if cold and seed:
            for p in path.rglob('*'):
                if p.is_file() and p.stat().st_size:
                    with p.open('rb') as src:
                        fd=src.fileno()
                        os.fsync(fd)
                        for _ in range(20):
                            os.posix_fadvise(fd,0,0,os.POSIX_FADV_DONTNEED)
                            if not resident(fd):
                                break
                            time.sleep(.02)
                        assert not resident(fd)
            if seed<0:
                args[3]='504'
                args=['strace','-c','-e','pread64','-o',dest+'.'+trace_plan,*args]
        return subprocess.check_output(args,env=local,timeout=180)
    for p in ('buffer','sqlite','redb','rocksdb','lmdb'):
        if p in plans:
            run(p,0)
    if mix:
        w=csv.writer(out,lineterminator='\n')
        w.writerow(['trial','position','plan','step','blocks','keys_sha256','latencies_ns'])
        for t in range(2*len(plans)):
            order=plans[t%len(plans):]+plans[:t%len(plans)]
            if t>=len(plans):
                order.reverse()
            expected=None
            steps=[0,10,1]
            steps=steps[t%3:]+steps[:t%3]
            for step in steps:
                env['RANGE_MIX']=str(step)
                for pos,plan in enumerate(order):
                    before=resource.getrusage(resource.RUSAGE_CHILDREN)
                    lines=run(plan,523+t).splitlines()
                    after=resource.getrusage(resource.RUSAGE_CHILDREN)
                    widths,keys,ns=zip(*(tuple(map(int,l.split(b','))) for l in lines))
                    assert len(keys)==len(set(keys))==301 and all(k%128==0 for k in keys)
                    assert all(widths[j]==([8,32,128][(j//step-1)%3] if j and step and j%step==0 else 1) for j in range(301))
                    if expected is None:
                        expected=keys
                    assert expected==keys
                    w.writerow([t,pos,plan,step,after.ru_inblock-before.ru_inblock,
                                hashlib.sha256(str(keys).encode()).hexdigest(),' '.join(map(str,ns))])
                    out.flush()
        sys.exit(0)
    if cold:
        w=csv.writer(out,lineterminator='\n')
        w.writerow(['trial','position','plan','first_ns','total_ns','p50_ns','p95_ns','p99_ns','input_blocks','major','trace'])
        for t in range(2*len(plans)):
            order=plans[t%len(plans):]+plans[:t%len(plans)]
            if t>=len(plans):
                order.reverse()
            expected=None
            for j,plan in enumerate(order):
                before=resource.getrusage(resource.RUSAGE_CHILDREN)
                lines=run(plan,504+t).splitlines()
                after=resource.getrusage(resource.RUSAGE_CHILDREN)
                widths,keys,ns=zip(*(tuple(map(int,l.split(b','))) for l in lines))
                if variable:
                    assert len(keys)==len(set(keys))==130 and all(k%128==0 for k in keys)
                    assert all(widths[j]==[8,32,128][j%3] for j in range(130))
                else:
                    assert set(widths)=={32} and len(keys)==len(set(keys))==129 and all(k%32==0 for k in keys)
                if expected is None:
                    expected=keys
                assert expected==keys
                samples=sorted(ns[1:])
                digest=hashlib.sha256(str(keys).encode()).hexdigest()
                w.writerow([t,j,plan,ns[0],sum(samples),samples[64 if variable else 63],samples[122 if variable else 121],samples[127 if variable else 126],
                            after.ru_inblock-before.ru_inblock,after.ru_majflt-before.ru_majflt,digest])
                out.flush()
            print(t,flush=True)
        for trace_plan in plans:
            run(trace_plan,-1)
        sys.exit(0)
    w=csv.writer(out,lineterminator='\n')
    w.writerow(['trial','position','plan','code','total_ns','p50_ns','p99_ns','trace'])
    for trial in range(14):
        order=plans[trial%7:]+plans[:trial%7]
        if trial>=7:
            order.reverse()
        expected=None
        for pos,plan in enumerate(order):
            samples=[tuple(map(int,l.split(b','))) for l in run(plan,503+trial).splitlines()]
            trace=[(code,k) for code,k,t in samples]
            if expected is None:
                expected=trace
            assert trace==expected and len(trace)==2560
            digest=hashlib.sha256(str(trace).encode()).hexdigest()
            for code in (1,8,32,128,0):
                times=sorted(t for c,k,t in samples if c==code)
                assert len(times)==512
                w.writerow([trial,pos,plan,code,sum(times),times[255],times[506],digest])
            out.flush()
        print(trial,flush=True)
