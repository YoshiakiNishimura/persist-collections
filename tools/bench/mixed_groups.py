"""Balanced group reads after durable inserts, fixed key sequence."""
import csv
import os
import subprocess
import sys
import tempfile

rust,native,out=sys.argv[1:]
env={k:v for k,v in os.environ.items() if not k.startswith('PC_')}
env.update(PC_INSERT_DETAIL='1',PC_INSERT_COUNT='1024')
plans=['pc','redo','lmdb','buffered','sqlite','redb','rocksdb']
with open(out,'w') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow(['ratio','engine','run','position','elapsed_ns','drain_ns','open_ns',
                *[f'put{i}_ns' for i in range(8)],*[f'lookup{i}_ns' for i in range(8)]])
    for i in range(2*len(plans)):
        shift=i%len(plans)
        order=plans[shift:]+plans[:shift]
        if i>=len(plans):
            order.reverse()
        for ratio in ([1,9] if i%2==0 else [9,1]):
            env['PC_GROUP_READS']=str(ratio)
            for j,plan in enumerate(order):
                env.pop('PC_CHECKPOINT_BUFFER',None)
                env.pop('PC_REDO_KEYS',None)
                if plan in ('redo','buffered'):
                    env['PC_REDO_KEYS']='1024'
                if plan=='buffered':
                    env['PC_CHECKPOINT_BUFFER']='65536'
                binary=native if plan in ('lmdb','rocksdb') else rust
                with tempfile.TemporaryDirectory(dir=env['TMPDIR']) as d:
                    cmd=[binary,'redo' if plan=='buffered' else plan,d,'128','insert']
                    log=subprocess.check_output(cmd,env=env,text=True,timeout=180).splitlines()
                    wall,drain,reopen=map(int,log[0].split(','))
                    times=list(map(int,log[1:]))
                    assert len(times)==16 and min(times)>0 and wall>=sum(times)+drain
                    w.writerow([ratio,plan,i+1,j+1,wall,drain,reopen,*times])
                    f.flush()
        print('round',i+1)
