"""Paired warm reads. Keep allocation diagnostics out of release timings."""
import csv
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

exe, dest = sys.argv[1:]
probe = os.environ.get('ALLOC_ONLY') == '1'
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
    w.writerow(['seed','engine','decoder','pass','requests'] +
               (['calls','requested_bytes','value_bytes'] if probe else ['total_ns','p50_ns','p99_ns']))
    weights=[(k+1)**(-0.7) for k in range(262144)]
    for seed in range(528,536):
        ids=random.Random(seed).choices(range(len(weights)),weights,k=12288)
        trace.write_text(''.join(f'{k}\n' for k in ids))
        engines=['borrow_branch','mapped_borrow_branch']
        for engine in engines[::1 if seed%2 else -1]:
            for decoder in ['vec','scan'][::1 if seed%4 < 2 else -1]:
                opts = dict(env, RANGE_STREAM_LEAF='1') if decoder=='scan' else env
                p=subprocess.run(['taskset','-c','2',exe,engine,db,str(seed),'1'],env=opts,check=True,capture_output=True,text=True)
                rows=[tuple(map(int,l.split(','))) for l in p.stdout.splitlines()[1:]]
                assert [k for k,t in rows]==ids*3
                lines=p.stderr.splitlines()
                assert len(lines)==(3 if probe else 0)
                for i in range(3):
                    ns=sorted(t for k,t in rows[i*len(ids):(i+1)*len(ids)])
                    if probe:
                        name,n,c,b,v=lines[i].split(',')
                        assert name=='alloc' and int(n)==len(ids)
                        values=[c,b,v]
                    else:
                        values=[sum(ns),ns[len(ns)//2-1],ns[(99*len(ns)-1)//100]]
                    w.writerow([seed,engine,decoder,i+1,len(ns),*values])
                f.flush()
