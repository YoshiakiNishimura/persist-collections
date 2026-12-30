"""Alternate two cache budgets and rotate all engines over the same mixed trace."""
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile

rust,native,dest,*options=sys.argv[1:]
assert options in ([],["--mapped"],["--borrow"],["--index"],["--large"])
large=options==["--large"]
indexed=large or options==["--index"]
if large:
    os.environ["MIXED_LARGE"]="1"
else:
    os.environ.pop("MIXED_LARGE",None)
plans=['pc','sqlite','lmdb','redb','rocksdb']
with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as root, open(dest,'x') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow(['trial','position','engine','budget_mib','width','start','ns']+(['index_ns','index_bytes'] if indexed else []))
    def run(engine,seed,budget):
        exe=native if engine in ('rocksdb','lmdb') else rust
        path=Path(root)/(engine if engine in plans else 'pc')
        path.mkdir(exist_ok=True)
        return subprocess.check_output([exe,engine,path,str(seed),str(budget)],timeout=180)
    for engine in plans:
        run(engine,0,32)
    for t in range(10):
        order=plans[t%5:]+plans[:t%5]
        if t>=5:
            order.reverse()
        ref=None
        for j,e in enumerate(order):
            for budget in ([1,32] if t%2==0 else [32,1]):
                engines=['pc','fifo'] if e=='pc' else [e]
                if options and e=='pc':
                    engines=['pc','mapped','branch','mapped_branch']
                    if options==['--borrow']:
                        engines=['mapped_branch','mapped_point_branch','mapped_borrow_branch','branch','borrow_branch']
                    if indexed:
                        engines=['mapped_borrow_branch','mapped_leaf' if large else 'mapped_index']
                    off=0 if indexed else t%len(engines)
                    engines=engines[off:]+engines[:off]
                if (t+budget)%2:
                    engines.reverse()
                for engine in engines:
                    print(t,engine,budget,flush=True)
                    result=run(engine,485+t,budget)
                    lines=result.splitlines()
                    extra=[]
                    if indexed:
                        extra=['','']
                        if engine in ('mapped_leaf','mapped_index'):
                            header=lines.pop(0).split(b',')
                            assert header[0]==b'index'
                            extra=list(map(int,header[1:]))
                    rows=[tuple(map(int,l.split(b','))) for l in lines]
                    trace=[(n,k) for n,k,ns in rows]
                    if ref is None:
                        ref=trace
                    assert trace==ref and [n for n,k in trace]==[1,32]*4096
                    w.writerows([t,j,engine,budget,*row,*extra] for row in rows)
                    f.flush()
