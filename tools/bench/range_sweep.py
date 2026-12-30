"""Same owned values and start keys across engines, one identical warmup."""
import csv
import hashlib
import mmap
import os
from pathlib import Path
import subprocess
import sys
import tempfile

rust,native,dest=sys.argv[1:]
plans=['buffer','sqlite','redb','mapped','rocksdb','lmdb','prefix']
unit=2*mmap.PAGESIZE
env={k:v for k,v in os.environ.items() if not k.startswith(('MIXED_', 'STARTUP_', 'WARM_', 'PAIRED_', 'RANGE_'))}
env.update(MIXED_LARGE='1',RANGE_SWEEP='1')
with tempfile.TemporaryDirectory(dir=env['TMPDIR']) as root,open(dest,'x') as out:
    def run(plan,seed):
        local=env.copy()
        mode=plan
        exe=native if plan in ('rocksdb','lmdb') else rust
        path=Path(root)/plan
        if plan in ('buffer','prefix','mapped'):
            path=Path(root)/'pc'
            mode='mapped_borrow_branch' if plan=='mapped' else 'borrow_branch'
            local.update(MIXED_LEAF_BYTES=str(unit),MIXED_PREDICT='1',MIXED_PADDING='full',
                         MIXED_RANDOM_IO='1',STARTUP_SCRATCH=str(unit))
            if plan=='buffer':
                local['RANGE_ALIGNED']='1'
        elif plan=='sqlite':
            local.update(STARTUP_SQL_PAGE=str(unit),STARTUP_ROWID='1')
        path.mkdir(exist_ok=True)
        return subprocess.check_output([exe,mode,path,str(seed),'1'],env=local,timeout=180)
    for p in ('buffer','sqlite','redb','rocksdb','lmdb'):
        run(p,0)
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
