"""Balanced reader release gaps, paired within each seed and schedule."""
import csv
import os
import random
import subprocess
import sys

binary, dest, *args = sys.argv[1:]
plans = ['wake','miss','interval'] if args == ['--interval'] else ['wake','miss','full']
env = {k:v for k,v in os.environ.items() if not k.startswith('GC_')}
with open(dest,'w') as f:
    w = csv.writer(f,lineterminator='\n')
    w.writerow('seed,position,pattern,plan,update,release,step_ns,gc_ns,swept,live,debt,run_ns,drain_ns'.split(','))
    for seed in range(520,530):
        rng = random.Random(seed)
        jitter = [8,12,20,24]*4
        rng.shuffle(jitter)
        arms = [(pattern,plan) for pattern in ['regular','jitter'] for plan in plans]
        rng.shuffle(arms)
        for pos,(pattern,plan) in enumerate(arms):
            gaps = jitter if pattern=='jitter' else [16]*16
            releases = {sum(gaps[:i])+1 for i in range(4,len(gaps))}
            cfg = dict(env,GC_PLAN=plan,GC_GAPS=','.join(map(str,gaps)))
            out = subprocess.check_output([binary,'--ignored','--exact','staggered_pins','--nocapture'],
                                          env=cfg,text=True,timeout=180)
            samples = [s.split('sample,')[1].split(',') for s in out.splitlines() if 'sample,' in s]
            assert len(samples)==256
            for i,row in enumerate(samples,1):
                assert int(row[0])==i
                if i in releases and plan not in ('miss','interval'):
                    assert row[3]=='true'
                w.writerow([seed,pos,pattern,plan,i,int(i in releases),*row[1:]])
            f.flush()
