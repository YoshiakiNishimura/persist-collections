"""Cross ready-queue gathering with guest CPU placement on pinned increments."""
import csv
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

rust,dest,smt,separate = sys.argv[1:]
env = {k:v for k,v in os.environ.items() if not k.startswith('PC_')}
env.update(PC_PIN='1',PC_REPLIES='1',PC_HISTORY_LIMIT=str(os.sysconf('SC_PAGE_SIZE')))
allowed = os.sched_getaffinity(0)
for name,cpus in [('smt',smt),('separate',separate)]:
    ids = set(map(int,cpus.split(',')))
    assert len(ids)==2 and ids<=allowed
    cores = {(Path(f'/sys/devices/system/cpu/cpu{i}/topology/core_id')).read_text().strip()
             for i in ids}
    assert len(cores)==(1 if name=='smt' else 2)


def switches():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_nvcsw,r.ru_nivcsw


with open(dest,'w') as f:
    w = csv.writer(f,lineterminator='\n')
    w.writerow('run,cpus,clients,keys,plan,wall_ns,retries,p50_ns,p99_ns,max_ns,groups,voluntary,involuntary'.split(','))
    for t in range(-1,10):
        for n in ([4,8] if t%2 else [8,4]):
            for mode in (['split','hot'] if (t//2)%2 else ['hot','split']):
                for cpus in ([smt,separate] if t%2 else [separate,smt]):
                    for plan in (['before','during'] if t%2 else ['during','before']):
                        cfg = dict(env)
                        if plan=='before':
                            cfg['PC_GATHER_FIRST']='1'
                        with tempfile.TemporaryDirectory(dir=env['TMPDIR']) as d:
                            first = switches()
                            proc = subprocess.run(['taskset','-c',cpus,rust,'pinned-group',d,mode,str(n)],
                                                  env=cfg,text=True,capture_output=True,timeout=120)
                            cs = [x-y for x,y in zip(switches(),first)]
                            if proc.returncode:
                                raise RuntimeError(proc.stderr)
                            groups = int(proc.stderr)
                            assert 1<=groups<=256
                            if t>=0:
                                w.writerow([t,cpus,n,mode,plan,*proc.stdout.strip().split(','),groups,*cs])
                                f.flush()
