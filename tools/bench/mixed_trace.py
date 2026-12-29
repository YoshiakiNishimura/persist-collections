"""Separate syscall inventory for identical buffered and retained trials."""
import csv
import os
import re
import subprocess
import sys
import tempfile

env={k:v for k,v in os.environ.items() if not k.startswith("PC_")}
env.update(PC_INSERT_DETAIL='1',PC_INSERT_COUNT='1024',PC_REDO_KEYS='1024',PC_CHECKPOINT_BUFFER='65536')
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['ratio','plan','page_opens','page_preads','fsync','fdatasync'])
for ratio in ('1','9'):
    env['PC_GROUP_READS']=ratio
    for plan in ('buffered','retained','mapped'):
        env.pop('PC_RETAIN',None)
        env.pop('PC_MAP_BASE',None)
        if plan=='mapped': env['PC_MAP_BASE']='1'
        if plan in ('retained','mapped'):
            env['PC_RETAIN']='1'
        with tempfile.TemporaryDirectory(dir=env['TMPDIR']) as d:
            cmd=['strace','-f','--seccomp-bpf','-qq','-y','-s','160','-e','trace=openat,pread64,write,fsync,fdatasync',sys.argv[1],'redo',d,'128','insert']
            p=subprocess.run(cmd,env=env,text=True,errors='replace',capture_output=True,check=True)
            trace=p.stderr.rsplit('BEGIN-UPDATES',1)[1].split('END-UPDATES')[0]
            assert '<unfinished ...>' not in trace and len(p.stdout.splitlines())==17
            pages=[x for x in trace.splitlines() if d+'/base/pages.0' in x]
            counts=[sum(name+'(' in x for x in pages) for name in ['openat','pread64']]
            barriers=[len(re.findall(r'\b'+name+r'\(.*\)\s+= 0$',trace,re.M)) for name in ['fsync','fdatasync']]
            assert barriers==[3,8]
            out.writerow([ratio,plan,*counts,*barriers])
