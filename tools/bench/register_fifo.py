"""One synchronous writer. Derive zero-think FIFO response from measured commit ends."""
import csv
import hashlib
import os
import subprocess
import sys
import tempfile
from registration_trace import trace

rust, native, dest = sys.argv[1:]
engines = ['pc', 'sqlite', 'lmdb', 'redb', 'rocksdb']
layout = bool(os.getenv('FIFO_LAYOUT'))
if layout:
    engines = ['append', 'fixed', 'primed', 'primed_sync', 'sqlite']
n = 544
with open(dest, 'w') as f:
    w = csv.writer(f, lineterminator='\n')
    w.writerow(['trial', 'position', 'engine', 'width', 'sha256', 'commit_ends_ns'] + (['open_ns'] if layout else []))
    for t in range(10):
        data = trace(510+t, n)
        digest = hashlib.sha256(data).hexdigest()
        i = t % 5
        order = engines[i:] + engines[:i]
        arms = [(e, width) for e in order for width in ([1,4,8] if t%2==0 else [8,4,1])]
        if t >= 5:
            arms = [(e,b) for e in reversed(order) for b in ([1,4,8] if t%2==0 else [8,4,1])]
        if layout:
            arms = [(e,b) for e,b in arms if b==1]
        for j, (e,b) in enumerate(arms):
            with tempfile.TemporaryDirectory() as d, tempfile.TemporaryFile() as src:
                cmd = [native if e in ('lmdb','rocksdb') else rust, e, d, str(n)]
                src.write(data)
                src.seek(0)
                env = dict(os.environ, REGISTER_FIFO='1', REGISTER_WIDTH=str(b))
                with subprocess.Popen(cmd+['load'], stdin=src, stdout=subprocess.PIPE, stderr=subprocess.PIPE if layout else None, env=env) as p:
                    try:
                        ends = [int(p.stdout.readline()) for _ in range(n//b)]
                        assert p.stdout.readline() == b'ready\n'
                    finally:
                        p.kill()
                        p.wait()
                    assert p.returncode == -9
                    if layout:
                        log = p.stderr.read()
                assert subprocess.check_output(cmd+['verify'], input=data, timeout=60) == b''
                assert all(x < y for x,y in zip([0]+ends, ends))
                setup = [int(log or 0)] if layout else []
                w.writerow([t,j,e,b,digest,' '.join(map(str,ends))] + setup)
                f.flush()
