"""Independent writers. Interleave equal-work hot and split counter pairs."""
import csv
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time
import re


def probe(directory):
    with tempfile.TemporaryFile(dir=directory) as file:
        times = []
        data = bytes(4096)
        for _ in range(17):
            start = time.perf_counter_ns()
            assert os.write(file.fileno(),data)==len(data)
            os.fdatasync(file.fileno())
            times.append(time.perf_counter_ns()-start)
        return int(statistics.median(times[1:]))


rust,dest=sys.argv[1:]
plans=['external','inline','external_group','inline_group']
root = Path(os.environ['TMPDIR'])
env = {k:v for k,v in os.environ.items() if not k.startswith('PC_')}
def configuration(plan):
    cfg = dict(env,PC_ADMISSION='1')
    if plan.startswith('inline'):
        cfg['PC_HISTORY_LIMIT'] = str(os.sysconf('SC_PAGE_SIZE'))
    if plan.endswith('group'):
        cfg['PC_CERTIFY_US'] = '0'
    return cfg


def audit():
    with open(dest,'w') as f:
        w = csv.writer(f,lineterminator='\n')
        w.writerow(['plan','keys','groups','deltas','fsync','fdatasync'])
        for plan in plans:
            cfg = dict(configuration(plan),PC_AUDIT='1',PC_LAYOUT_REPORT='1')
            for mode in ['hot','split']:
                with tempfile.TemporaryDirectory(dir=root) as d:
                    trace = Path(d)/'calls'
                    result = subprocess.run(['strace','-f','-qq','-o',str(trace),
                        '-e','trace=write,fsync,fdatasync',rust,'history',d,mode,'4'],
                        env=cfg,capture_output=True,text=True,timeout=120,check=True)
                    log = trace.read_text()
                    assert log.count('PC_BEGIN')==log.count('PC_END')==1
                    interval = log.split('PC_BEGIN')[1].split('PC_END')[0]
                    groups,deltas = re.search(r'layout,(\d+),(\d+),',result.stderr).groups()
                    w.writerow([plan,mode,groups,deltas,interval.count(' fsync('),
                                interval.count(' fdatasync(')])


if os.getenv('HISTORY_AUDIT'):
    audit()
    sys.exit()

with open(dest,'w') as f:
    w = csv.writer(f,lineterminator='\n')
    w.writerow('run,position,plan,keys,wall_ns,retries,p50_ns,p99_ns,max_ns,before_ns,after_ns'.split(','))
    for t in range(8):
        for j,plan in enumerate(plans[t%4:]+plans[:t%4]):
            cfg = configuration(plan)
            before = probe(root)
            pair = []
            for mode in (['hot','split'] if t%2 else ['split','hot']):
                with tempfile.TemporaryDirectory(dir=root) as d:
                    raw = subprocess.check_output([rust,"history",d,mode,'4'],text=True,env=cfg,timeout=120)
                    stats = list(map(int,raw.strip().split(',')))
                    assert len(stats)==5 and 0<stats[2]<=stats[3]<=stats[4]
                    pair.append([t,j,plan,mode,*stats])
            after = probe(root)
            w.writerows([row+[before,after] for row in pair])
            f.flush()
