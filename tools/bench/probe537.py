"""Count allocation requests around verified point queries, outside timing runs."""
import csv
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

exe, dest = sys.argv[1:]
with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as d, open(dest,'x') as f:
    root = Path(d)
    trace = root/'keys'
    db = root/'db'
    db.mkdir()
    env = dict(MIXED_LARGE='1', RANGE_SKEW='1', MIXED_LEAF_BYTES=str(os.sysconf('SC_PAGE_SIZE')),
               MIXED_PADDING='full', MIXED_PREDICT='1', RANGE_PHASE='never', RANGE_FIFO='12288',
               RANGE_BOUNDARY='36864')
    subprocess.run([exe,'borrow_branch',db,'0','1'],env=env,check=True)
    env['RANGE_REPEAT']=trace
    w=csv.writer(f,lineterminator='\n')
    w.writerow('seed,engine,pass,requests,calls,requested_bytes,value_bytes'.split(','))
    weights=[(k+1)**(-0.7) for k in range(262144)]
    for seed in range(528,534):
        ids=random.Random(seed).choices(range(len(weights)),weights,k=12288)
        trace.write_text(''.join(f'{k}\n' for k in ids))
        engines=['borrow_branch','mapped_borrow_branch']
        for engine in engines[::1 if seed%2 else -1]:
            p=subprocess.run([exe,engine,db,str(seed),'1'],env=env,check=True,capture_output=True,text=True)
            assert [int(l.split(',')[0]) for l in p.stdout.splitlines()[1:]]==ids*3
            lines=p.stderr.splitlines()
            assert len(lines)==3
            for i,line in enumerate(lines,1):
                name,n,c,b,v=line.split(',')
                assert name=='alloc' and int(n)==len(ids)
                w.writerow([seed,engine,i,n,c,b,v])
