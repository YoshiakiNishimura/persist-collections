"""Repeated verified point passes per fresh, swap-free memory cgroup."""
import csv
import hashlib
import mmap
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time
from private_cache import evict

rust,native,dest,*options=sys.argv[1:]
access=options in (["--access-first"],["--access-last"])
compare=options in (["--compare-first"],["--compare-last"])
hint=access or compare or options in (["--hint-first"],["--hint-last"],["--late-first"],["--late-last"])
if hint:
    delay=1 if options[0].startswith("--late") else 0
    ordering=options[0].split("-")[-1]
    options=["--repeat-"+ordering]
phase=options in (["--repeat-first"],["--repeat-last"])
passes=6 if phase else 3
shadow=phase or options in (["--shadow"],["--replay-shadow"])
admission=shadow or options in (['--second'],['--replay-second'])
independent=phase or options in (['--shadow'],['--independent'],['--second'])
layout=independent or options==["--layout"]
limit=64*2**20
unit=2*mmap.PAGESIZE
count=12288
plans=['plain','rocksdb','warm','sqlite','retain','redb','lmdb']
if layout:
    plans=['plain','rocksdb','small','sqlite','fifo','smallfifo','lmdb_random']
if admission:
    plans=['small','smallfifo','smallshadow' if shadow else 'smallsecond']
if hint:
    plans=['smallnever','smallalways','smallhint']
if compare:
    plans=['smallnever','sqlite','redb','smallhint','rocksdb','lmdb_random']
if access:
    plans=['smallnever','smallrandom','smallmapped']
wrapper="""
set -eu
cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
test "$(cat "$cg/memory.max")" = "$1"
test "$(cat "$cg/memory.swap.max")" = 0
shift
python3 -c 'import subprocess,sys,resource;subprocess.run(sys.argv[1:],check=True);print(resource.getrusage(resource.RUSAGE_CHILDREN).ru_inblock*512);print(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)' "$@"
cat "$cg/memory.peak"
awk '$1=="max" || $1=="oom_kill" {print $2}' "$cg/memory.events"
awk '$1=="pgmajfault" {print $2}' "$cg/memory.stat"
"""


def command(plan,seed):
    pc=plan.startswith('small') or plan in ('plain','warm','retain','fifo')
    engine='borrow_branch' if pc else plan.removesuffix('_random')
    if plan=='smallmapped':
        engine='mapped_borrow_branch'
    exe=native if engine in ('lmdb','rocksdb') else rust
    env=dict(MIXED_LARGE=1,RANGE_SKEW=1)
    if seed:
        env['RANGE_REPEAT']=trace
        if independent:
            env['RANGE_INDEPENDENT']=1
    if pc:
        env.update(MIXED_LEAF_BYTES=unit,MIXED_PADDING='full',MIXED_PREDICT=1,STARTUP_SCRATCH=unit)
        if plan.startswith('small'):
            env.update(MIXED_LEAF_BYTES=mmap.PAGESIZE)
            env.pop('STARTUP_SCRATCH')
        if plan=='smallrandom':
            env['MIXED_RANDOM_IO']=1
        if access:
            env.update(RANGE_PHASE='never',RANGE_BOUNDARY=3*count,RANGE_FIFO=count)
        elif hint:
            env.update(RANGE_PHASE=ordering if plan=='smallhint' else plan.removeprefix('small'),
                       RANGE_BOUNDARY=(3+delay)*count,RANGE_FIFO=count)
        if plan=='smallsecond':
            env['RANGE_SECOND']=1
        if plan=='smallshadow':
            env['RANGE_SHADOW']=16
        if plan=='smallshadow' or plan.endswith('fifo') or plan=='smallsecond':
            env['RANGE_FIFO']=count
        if plan=='warm':
            env['STARTUP_TAIL']=1
        if plan=='retain':
            env['STARTUP_RETAIN']=1
    if plan=='lmdb_random':
        env['STARTUP_NORDAHEAD']=1
    if plan=='sqlite':
        env.update(STARTUP_SQL_PAGE=unit,STARTUP_ROWID=1)
    path=root/('small' if plan.startswith('small') else 'pc' if pc else engine)
    path.mkdir(exist_ok=True)
    return path,['/usr/bin/env','-i',*[f'{k}={v}' for k,v in env.items()],exe,engine,path,str(seed),'1']


with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as d,open(dest,'x') as f:
    root=Path(d)
    trace=root/'keys'
    for p in (['smallnever','sqlite','redb','lmdb_random','rocksdb'] if compare else ['small'] if admission else ['plain','sqlite','small' if layout else 'redb','lmdb','rocksdb']):
        subprocess.run(command(p,0)[1],check=True,timeout=180)
    w=csv.writer(f,lineterminator='\n')
    w.writerow('seed,position,plan,pass,unique,digest,setup_ns,peak,max_events,oom_kill,major,io_bytes,rss_kib,total_ns,p50_ns,p99_ns'.split(','))
    population=range(262144)
    weights=[(i+1)**(-0.7) for i in population]
    for i in range(6 if admission else len(plans)):
        seed=528+i
        rng=random.Random(seed)
        ids=rng.choices(population,weights,k=count*(3 if independent else 1))
        if phase:
            replay=rng.choices(population,weights,k=count)*3
            ids=replay+ids if options==["--repeat-first"] else ids+replay
        trace.write_text(''.join(f'{v}\n' for v in ids))
        digest=hashlib.sha256(trace.read_bytes()).hexdigest()
        offset=i%len(plans)
        order=plans[offset:]+plans[:offset]
        if i>=len(plans):
            order.reverse()
        for pos,p in enumerate(order):
            path,cmd=command(p,seed)
            for _ in range(20):
                if not evict(path)[-1]:
                    break
                time.sleep(.02)
            else:
                raise RuntimeError('resident pages')
            args=['systemd-run','--user','--quiet','--pipe','--wait','-p',f'MemoryMax={limit}',
                  '-p','MemorySwapMax=0','bash','-c',wrapper,'probe',str(limit),'taskset','-c','2-3',*cmd]
            lines=subprocess.check_output(args,text=True,timeout=240).splitlines()
            assert len(lines)==passes*count+7 and lines[0].startswith('open,'),lines[-7:]
            setup=int(lines[0].split(',')[1])
            counters=list(map(int,lines[-4:]+lines[-6:-4]))
            assert counters[2]==0
            for j in range(passes):
                keys,ns=zip(*(map(int,l.split(',')) for l in lines[1+j*count:1+(j+1)*count]))
                assert list(keys)==(ids[j*count:(j+1)*count] if independent else ids)
                ns=sorted(ns)
                w.writerow([seed,pos,p,j+1,len(set(keys)),digest,setup,*counters,sum(ns),ns[count//2-1],ns[(99*count-1)//100]])
            f.flush()
            print(seed,p,flush=True)
