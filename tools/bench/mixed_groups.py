"""Balanced group reads after durable inserts, fixed key sequence."""
import csv
import os
import subprocess
import sys
import tempfile

rust,native,out=sys.argv[1:4]
mapped=sys.argv[4:]==["--map-base"]
retain=mapped or sys.argv[4:]==["--retain"]
if sys.argv[4:] and not retain: raise ValueError("unknown comparison")
env={k:v for k,v in os.environ.items() if not k.startswith('PC_')}
env.update(PC_INSERT_DETAIL='1',PC_INSERT_COUNT='1024')
plans=['pc','redo','lmdb','buffered','sqlite','redb','rocksdb']
if retain: plans.append("retained")
if mapped: plans.append("mapped")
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
                env.pop('PC_RETAIN',None)
                env.pop('PC_MAP_BASE',None)
                if plan=='mapped': env['PC_MAP_BASE']='1'
                if plan in ('retained','mapped'):
                    env['PC_RETAIN']='1'
                if plan in ('redo','buffered','retained','mapped'):
                    env['PC_REDO_KEYS']='1024'
                if plan in ('buffered','retained','mapped'):
                    env['PC_CHECKPOINT_BUFFER']='65536'
                binary=native if plan in ('lmdb','rocksdb') else rust
                with tempfile.TemporaryDirectory(dir=env['TMPDIR']) as d:
                    cmd=[binary,'redo' if plan in ('buffered','retained','mapped') else plan,d,'128','insert']
                    log=subprocess.check_output(cmd,env=env,text=True,timeout=180).splitlines()
                    wall,drain,reopen=map(int,log[0].split(','))
                    times=list(map(int,log[1:]))
                    assert len(times)==16 and min(times)>0 and wall>=sum(times)+drain
                    w.writerow([ratio,plan,i+1,j+1,wall,drain,reopen,*times])
                    f.flush()
        print('round',i+1)
