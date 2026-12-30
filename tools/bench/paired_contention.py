"""Independent writers. Interleave equal-work hot and split counter pairs."""
import csv
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time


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


rust, native, dest = sys.argv[1:]
plans = ['pc','history','admission','sqlite-wal','lmdb','rocksdb','redb']
root = Path(os.environ['TMPDIR'])
env = {k:v for k,v in os.environ.items() if not k.startswith('PC_')}
with open(dest,'w') as f:
    w = csv.writer(f,lineterminator='\n')
    w.writerow('run,position,plan,keys,wall_ns,retries,p50_ns,p99_ns,max_ns,before_ns,after_ns'.split(','))
    for t in range(len(plans)):
        for j,plan in enumerate(plans[t:]+plans[:t]):
            engine = 'history' if plan=='admission' else plan
            cfg = dict(env,PC_ADMISSION='1') if plan=='admission' else env
            exe = native if engine in ('lmdb','rocksdb') else rust
            before = probe(root)
            pair = []
            for mode in (['hot','split'] if t%2 else ['split','hot']):
                with tempfile.TemporaryDirectory(dir=root) as d:
                    raw = subprocess.check_output([exe,engine,d,mode,'4'],text=True,env=cfg,timeout=120)
                    stats = list(map(int,raw.strip().split(',')))
                    assert len(stats)==5 and 0<stats[2]<=stats[3]<=stats[4]
                    pair.append([t,j,plan,mode,*stats])
            after = probe(root)
            w.writerows([row+[before,after] for row in pair])
            f.flush()
