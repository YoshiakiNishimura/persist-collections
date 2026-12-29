"""Single-writer syscall accounting. No traced throughput is reported."""
import argparse
import csv
import os
import re
import subprocess
import sys
import tempfile

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('rust')
p.add_argument('native')
p.add_argument('--keys',type=int,required=True)
p.add_argument('--redo-keys',type=int,required=True)
p.add_argument("--barriers", action="store_true")
p.add_argument("--checkpoint-buffer",type=int)
args = p.parse_args()
if args.checkpoint_buffer is not None and (args.barriers or args.checkpoint_buffer<1 or args.keys%128 or args.redo_keys%128):
    p.error("buffer comparison requires whole groups of 128 without --barriers")
width=128 if args.checkpoint_buffer else 1
if not 1 <= args.keys <= 1024 or not 1 <= args.redo_keys <= 1024:
    p.error('invalid trial or segment size')
env = {k:v for k,v in os.environ.items() if not k.startswith('PC_')}
env.update(PC_INSERT_DETAIL='1', PC_REDO_KEYS=str(args.redo_keys), PC_INSERT_COUNT=str(args.keys))
out = csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['engine','commits','fsync','fdatasync','writes','write_bytes','sync_open'])
for engine in (('direct','buffered') if args.checkpoint_buffer else ('data','sync') if args.barriers else ('pc','redo','lmdb')):
    if engine=="buffered":
        env["PC_CHECKPOINT_BUFFER"]=str(args.checkpoint_buffer)
    env.pop("PC_SYNC_WRITE",None)
    if engine=="sync":
        env["PC_SYNC_WRITE"]="1"
    with tempfile.TemporaryDirectory(dir=env['TMPDIR']) as directory:
        cmd = ['strace','-f','--seccomp-bpf','-qq','-y','-s','256','-e',
               'trace=openat,write,writev,pwrite64,pwritev,pwritev2,fsync,fdatasync,msync',
               args.native if engine=='lmdb' else args.rust,'redo' if args.barriers or args.checkpoint_buffer else engine,directory,str(width),'insert']
        run = subprocess.run(cmd,env=env,capture_output=True,check=True,text=True,errors='replace')
        assert len(run.stdout.splitlines())==args.keys//width+1
        setup, data = run.stderr.rsplit('BEGIN-UPDATES',1)
        data, _ = data.split('END-UPDATES',1)
        assert 'msync(' not in data and '<unfinished ...>' not in data
        calls = [x for x in data.splitlines() if '<'+directory+'/' in x or '<'+directory+'>' in x]
        def count(call):
            return sum(bool(re.search(r'\b'+call+r'\(.*\)\s+= 0$',x)) for x in calls)
        writes = [int(m[1]) for x in calls
                  if (m:=re.search(r'\b(?:write|writev|pwrite64|pwritev|pwritev2)\(.*\)\s+= (\d+)$',x))]
        sync_open = any(directory+'/' in x and 'openat(' in x and re.search(r'\bO_D?SYNC\b',x)
                        and ' = -1' not in x for x in (setup+data).splitlines())
        if engine=="sync":
            assert any('puts.redo' in line and 'O_SYNC' in line and ' = -1' not in line for line in setup.splitlines())
            assert count('fdatasync')==0
        else:
            assert writes and count('fsync')+count('fdatasync')>=args.keys//width
        out.writerow([engine,args.keys//width,count('fsync'),count('fdatasync'),len(writes),sum(writes),int(sync_open)])
