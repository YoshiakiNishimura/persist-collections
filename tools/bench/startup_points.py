"""Linux private-store cold point reads, fresh process per trial."""
import csv
import hashlib
import os
import mmap
import time
from arena_residency import resident
from pathlib import Path
import resource
import subprocess
import sqlite3
import sys
import tempfile

rust, native, dest, *opts = sys.argv[1:]
assert opts in ([],["--optimized"],["--sqlite"],["--units"],["--scratch"])
scratch = opts==["--scratch"]
units_test = scratch or opts==["--units"]
schemas = opts==["--sqlite"]
optimized = bool(opts)
plans = ['pc','sqlite','lmdb','redb','rocksdb','mapped_point_branch']
if optimized:
    plans[5:] = ['point_branch','mapped_point_branch','lmdb_random']
if schemas:
    plans = ['point_branch','sql_without_1','sql_rowid_1','sql_without_2','sql_rowid_2','pc']
if units_test:
    plans = ['pc','sql_rowid_2','pos_1','pos_2','pos_4','map_1','map_2','map_4']
if scratch:
    plans = plans[:5]+['wide_2','wide_4','map_2']
n = len(plans)
env = dict(os.environ, MIXED_LARGE='1', STARTUP_POINTS='1')

for k in ('STARTUP_SCRATCH','MIXED_LEAF_BYTES','MIXED_PADDING','MIXED_PREDICT','MIXED_AUDIT','MIXED_RANDOM_IO','STARTUP_NORDAHEAD','STARTUP_SQL_PAGE','STARTUP_ROWID'):
    env.pop(k,None)
with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as root, open(dest,'x') as f:
    w = csv.writer(f,lineterminator='\n')
    w.writerow(['trial','position','engine','open_ns','first_ns','sum32_ns','sum1024_ns',
                'input_blocks','major','trace_sha256']+(['file_bytes','resident','p50_ns','p99_ns','p999_ns','rss_kib'] if optimized else []))
    def run(engine, seed):
        settings = env.copy()
        store = 'pc' if engine.startswith('mapped') else engine
        if engine.startswith('sql_'):
            _,layout,units = engine.split('_')
            settings['STARTUP_SQL_PAGE'] = str(int(units)*mmap.PAGESIZE)
            if layout=='rowid':
                settings['STARTUP_ROWID']='1'
            engine='sqlite'
        factor = 1
        if units_test and engine.startswith(('pos_','map_','wide_')):
            factor = int(engine[-1])
            if engine.startswith('wide'):
                settings['STARTUP_SCRATCH']=str(mmap.PAGESIZE*factor)
            engine = 'mapped_point_branch' if engine.startswith('map') else 'point_branch'
        if optimized and engine.endswith('branch'):
            store = 'predict'+str(factor)
            settings.update(MIXED_LEAF_BYTES=str(mmap.PAGESIZE*factor),MIXED_PREDICT='1',
                            MIXED_PADDING='full',MIXED_RANDOM_IO='1')
        if engine=='lmdb_random':
            engine = store = 'lmdb'
            settings['STARTUP_NORDAHEAD']='1'
        path = Path(root)/store
        path.mkdir(exist_ok=True)
        exe = native if engine in ('rocksdb','lmdb') else rust
        size = cached = 0
        if seed:
            for p in path.rglob('*'):
                if p.is_file() and p.stat().st_size:
                    with p.open('rb') as src:
                        os.fsync(src.fileno())
                        os.posix_fadvise(src.fileno(),0,0,os.POSIX_FADV_DONTNEED)
                        if optimized:
                            size += p.stat().st_size
                            for _ in range(20):
                                pages = resident(src.fileno())
                                if not pages:
                                    break
                                time.sleep(.02)
                                os.posix_fadvise(src.fileno(),0,0,os.POSIX_FADV_DONTNEED)
                            cached += pages
        args = [exe,engine,str(path),str(seed),'1']
        if optimized and seed:
            assert cached==0
            with tempfile.TemporaryFile(dir=root) as out:
                pid = os.posix_spawn(exe,args,settings,file_actions=[(os.POSIX_SPAWN_DUP2,out.fileno(),1)])
                _,status,usage = os.wait4(pid,0)
                assert status==0
                out.seek(0)
                return out.read(),size,cached,usage.ru_maxrss
        return subprocess.check_output(args,env=settings,timeout=180),size,cached,0
    for engine in plans[:5 if units_test else 6 if optimized else 5]:
        print('load',engine,flush=True)
        run(engine,0)
    if units_test:
        with open(dest+'.leaves','x') as out:
            stats = csv.writer(out,lineterminator='\n')
            stats.writerow(['bytes','leaves','crossing','encoded_bytes','first_cached_branches'])
            for factor in (1,2,4):
                unit = factor*mmap.PAGESIZE
                audit = dict(env,MIXED_LEAF_BYTES=str(unit),MIXED_AUDIT='1')
                line = subprocess.check_output([rust,'point_branch',Path(root)/('predict'+str(factor)),'1','1'],env=audit,timeout=180)
                counts = list(map(int,line.split(b',')))
                assert len(counts)==4 and counts[1]==0
                stats.writerow([unit,*counts])
    if schemas or units_test:
        with open(dest+'.layout','x') as out:
            stats = csv.writer(out,lineterminator='\n')
            stats.writerow(['engine','page_size','freelist','object','type','pages','payload','unused'])
            for variant in plans:
                if not variant.startswith('sql_'):
                    continue
                path = Path(root)/variant/'db'
                db = sqlite3.connect(path.as_uri()+'?mode=ro&immutable=1',uri=True)
                try:
                    page = db.execute('PRAGMA page_size').fetchone()[0]
                    free = db.execute('PRAGMA freelist_count').fetchone()[0]
                    assert page==int(variant[-1])*mmap.PAGESIZE
                    count = 0
                    for i,(key,value) in enumerate(db.execute('SELECT k,v FROM kv ORDER BY k')):
                        assert key==i.to_bytes(8,'big') and value==i.to_bytes(8,'little')*128
                        count += 1
                    assert count==262144
                    for row in db.execute('SELECT name,pagetype,count(*),sum(payload),sum(unused) FROM dbstat GROUP BY name,pagetype'):
                        stats.writerow([variant,page,free,*row])
                finally:
                    db.close()
    for trial in range(2*n):
        i = trial%n
        order = plans[i:]+plans[:i]
        if trial>=n:
            order.reverse()
        expected = None
        for j,engine in enumerate(order):
            before = resource.getrusage(resource.RUSAGE_CHILDREN)
            result,size,cached,rss = run(engine,492+trial)
            header,*rows = result.splitlines()
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            assert header.startswith(b'open,')
            setup = int(header.split(b',')[1])
            keys,ns = zip(*(tuple(map(int,line.split(b','))) for line in rows))
            assert len(set(keys))==len(keys)==1024
            if expected is None:
                expected = keys
            assert keys==expected
            trace = hashlib.sha256(str(keys).encode()).hexdigest()
            times = sorted(ns)
            extra = [size,cached,times[511],times[1013],times[1022],rss] if optimized else []
            w.writerow([trial,j,engine,setup,ns[0],sum(ns[:32]),sum(ns),
                        after.ru_inblock-before.ru_inblock,after.ru_majflt-before.ru_majflt,trace]+extra)
            f.flush()
            print(trial,engine,setup//1000,sum(ns)//1000,flush=True)

    if scratch:
        for units in (2,4):
            store = Path(root)/('predict'+str(units))
            args = [rust,'point_branch',store,'492','1']
            ref = None
            for mode in ('pos','wide'):
                local = dict(env,MIXED_RANDOM_IO='1')
                if mode=='wide':
                    local['STARTUP_SCRATCH']=str(mmap.PAGESIZE*units)
                subprocess.check_output(args,env=local,timeout=180)
                cmd = ['strace','-c','-e','pread64','-o',dest+f'.{mode}_{units}',*args]
                lines = subprocess.check_output(cmd,env=local,timeout=180).splitlines()[1:]
                keys = [line.split(b',')[0] for line in lines]
                assert len(keys)==1024 and (ref is None or ref==keys)
                ref = keys
