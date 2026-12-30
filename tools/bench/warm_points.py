"""Matched 32 MiB key window, shuffled in place, one warmup pass."""
import csv
import hashlib
import mmap
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

exe,dest=sys.argv[1:]
plans=['original','positioned','buffer','mapped','sqlite']
unit=2*mmap.PAGESIZE
base={k:v for k,v in os.environ.items() if not k.startswith(('MIXED_', 'STARTUP_', 'WARM_'))}
base['MIXED_LARGE']='1'
with tempfile.TemporaryDirectory(dir=base['TMPDIR']) as root,open(dest,'x') as out:
    def run(plan,seed,shuffle):
        env=base.copy()
        store=plan if plan in ('original','sqlite') else 'aligned'
        path=Path(root)/store
        path.mkdir(exist_ok=True)
        mode='pc'
        if store=='aligned':
            mode='mapped_point_branch' if plan=='mapped' else 'point_branch'
            env.update(MIXED_LEAF_BYTES=str(unit),MIXED_PADDING='full',MIXED_PREDICT='1',MIXED_RANDOM_IO='1')
            if plan=='buffer':
                env['STARTUP_SCRATCH']=str(unit)
        elif store=='sqlite':
            mode='sqlite'
            env.update(STARTUP_SQL_PAGE=str(unit),STARTUP_ROWID='1')
        if seed:
            env['WARM_SHUFFLE']=str(shuffle)
        return subprocess.check_output([exe,mode,path,str(seed),'1'],env=env,timeout=180)
    for p in ('original','positioned','sqlite'):
        run(p,0,0)
    w=csv.writer(out,lineterminator='\n')
    w.writerow(['trial','position','shuffle','plan','ns','p50_ns','p99_ns','read_bytes','major','process_cpu_us','trace'])
    for trial in range(10):
        reference=None
        order=plans[trial%5:]+plans[:trial%5]
        if trial>=5:
            order.reverse()
        for shuffle in ([0,50,90,100] if trial%2==0 else [100,90,50,0]):
            expected=None
            for pos,plan in enumerate(order):
                a=resource.getrusage(resource.RUSAGE_CHILDREN)
                header,*lines=run(plan,500+trial,shuffle).splitlines()
                b=resource.getrusage(resource.RUSAGE_CHILDREN)
                tag,read,major=header.split(b',')
                assert tag==b'warm' and len(lines)==32768
                keys,times=zip(*(tuple(map(int,line.split(b','))) for line in lines))
                if reference is None:
                    reference=sorted(keys)
                    assert len(set(reference))==32768
                assert sorted(keys)==reference
                if expected is None:
                    expected=keys
                assert keys==expected
                digest=hashlib.sha256(str(keys).encode()).hexdigest()
                latency=sorted(times)
                cpu=round(1e6*(b.ru_utime+b.ru_stime-a.ru_utime-a.ru_stime))
                w.writerow([trial,pos,shuffle,plan,sum(times),latency[16383],latency[32440],int(read),int(major),cpu,digest])
                out.flush()
            print(trial,shuffle,flush=True)
