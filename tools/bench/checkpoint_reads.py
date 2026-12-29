"""Trace Linux syscalls between benchmark markers; never use traced timing."""
import csv
import os
import re
import subprocess
import sys
import tempfile

old,new=sys.argv[1:]
env={k:v for k,v in os.environ.items() if not k.startswith('PC_')}
env.update(PC_INSERT_DETAIL='1',PC_REDO_KEYS='1024',PC_INSERT_COUNT='1024',PC_CHECKPOINT_BUFFER='65536')
calls=['fcntl','dup','dup2','dup3','close','lseek','read','pread64','write','fsync','fdatasync']
w=csv.writer(sys.stdout,lineterminator='\n')
w.writerow(['mode',*calls,'read_bytes','write_bytes'])
for label,binary in [('original',old),('positioned',new)]:
    with tempfile.TemporaryDirectory(dir=env['TMPDIR']) as d:
        cmd=['strace','-f','--seccomp-bpf','-qq','-y','-s','24','-e','trace='+','.join(calls),binary,'redo',d,'128','insert']
        p=subprocess.run(cmd,env=env,text=True,errors='replace',capture_output=True,check=True)
        trace=p.stderr.rsplit('BEGIN-UPDATES',1)[1].split('END-UPDATES')[0]
        assert '<unfinished ...>' not in trace and len(p.stdout.splitlines())==9
        counts=dict.fromkeys(calls,0)
        read=written=0
        for line in trace.splitlines():
            if '<'+d+'/' not in line:
                continue
            m=re.search(r'\b(\w+)\(.*\)\s+= (\d+)',line)
            if m and m[1] in counts:
                counts[m[1]]+=1
                if m[1] in ('read','pread64'):
                    read+=int(m[2])
                elif m[1]=='write':
                    written+=int(m[2])
        assert counts['fdatasync']==8 and counts['fsync']==3
        w.writerow([label,*counts.values(),read,written])
