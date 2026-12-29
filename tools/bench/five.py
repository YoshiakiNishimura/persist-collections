"""Run with paths to the Rust and native executables and an ext4 TMPDIR."""
import csv, os, pathlib, subprocess, sys, tempfile
rust, native, output = sys.argv[1:4]
engines = ['pc','redb','rocksdb','sqlite','lmdb']
trace = '--trace' in sys.argv
scan = '--ranges' in sys.argv
mixed = '--mixed' in sys.argv
if sum((trace,scan,mixed))>1:
    raise ValueError('choose only one workload')
with open(output, 'w') as f:
    w = csv.writer(f, lineterminator='\n')
    w.writerow(['engine','width','run','wall_ns','view_ns','probe_ns','write_ns','p50_ns','p99_ns','bytes'] if mixed else
               ['engine','width','run','scan_ns','p50_ns','p99_ns','bytes'] if scan else
               ['engine','width','run','load_ns','get_ns','update_ns','commit50_ns','commit99_ns','bytes'] if not trace else ['engine','width','syncs','writes','renames','opens','write_bytes'])
    for i in range(1 if trace else 10 if scan else 5):
        for engine in (['pc'] if '--pc' in sys.argv else engines[i%5:] + engines[:i%5]):
            for width in [9] if mixed else [0] if scan else ([128,1] if i%2 else [1,128]):
                with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as d:
                    binary = native if engine in ('rocksdb','lmdb') else rust
                    cmd = [binary, engine, d, str(width)]
                    if trace:
                        cmd = ['strace','-f','-qq','-s','32','-e','trace=fsync,fdatasync,write,writev,pwrite64,pwritev,rename,renameat,renameat2,openat',*cmd]
                    p = subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,errors='replace')
                    if p.returncode:
                        raise RuntimeError((cmd,p.stderr[-900:]))
                    if trace:
                        import re
                        data = p.stderr.rsplit('BEGIN-UPDATES',1)[1].split('END-UPDATES')[0]
                        calls = lambda pattern: len(re.findall(r'\b(?:'+pattern+r')\(',data))
                        writes = re.findall(r'(?:\b(?:p?writev?|pwrite64)\(|<\.\.\. (?:p?writev?|pwrite64) resumed>).*?= (\d+)\s*$',data,re.M)
                        w.writerow([engine,width,calls('fsync|fdatasync'),calls('write|writev|pwrite64|pwritev'),calls('rename|renameat|renameat2'),calls('openat'),sum(map(int,writes))])
                    else:
                        size=sum(x.stat().st_size for x in pathlib.Path(d).rglob('*') if x.is_file())
                        w.writerow([engine,width,i+1,*p.stdout.strip().split(','),size])
                    f.flush()
