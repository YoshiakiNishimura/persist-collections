"""Compare general MVCC with a server-side, per-key increment under a pinned reader."""
import csv
import os
import subprocess
import sys
import tempfile

rust,dest = sys.argv[1:]
env = {k:v for k,v in os.environ.items() if not k.startswith('PC_')}
env.update(PC_PIN='1', PC_REPLIES='1',PC_HISTORY_LIMIT=str(os.sysconf('SC_PAGE_SIZE')))
with open(dest,'w') as f:
    w = csv.writer(f,lineterminator='\n')
    w.writerow('run,clients,keys,plan,wall_ns,retries,p50_ns,p99_ns,max_ns,groups'.split(','))
    for t in range(8):
        for n in ([4,8] if t%2 else [8,4]):
            for mode in (['split','hot'] if (t//2)%2 else ['hot','split']):
                for plan in (['history','pinned-group'] if t%2 else ['pinned-group','history']):
                    cfg = dict(env)
                    if plan=='history':
                        cfg.update(PC_ADMISSION='1',PC_CERTIFY_US='0',PC_LAYOUT_REPORT='1')
                    with tempfile.TemporaryDirectory(dir=env['TMPDIR']) as d:
                        proc = subprocess.run([rust,plan,d,mode,str(n)],env=cfg,text=True,
                                              capture_output=True,timeout=120)
                        if proc.returncode:
                            raise RuntimeError(proc.stderr)
                        groups = int(proc.stderr.split(',')[1] if plan=='history' else proc.stderr)
                        assert 1<=groups<=256
                        w.writerow([t,n,mode,plan,*proc.stdout.strip().split(','),groups])
                        f.flush()
