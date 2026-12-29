"""Eight paired repetitions, including forced checkpoint cost and timing reopen separately."""
import csv
import os
import subprocess
import sys
import tempfile

binary, out = sys.argv[1:3]
plans = ['redo-group', 'pipeline-group'] if sys.argv[3:] == ['pipeline-group'] else ['cow-group', 'redo-group']
with open(out, 'w') as f:
    w = csv.writer(f, lineterminator='\n')
    w.writerow('plan,clients,keys,round,wall_ns,retries,p50_ns,p99_ns,max_ns,groups,drain_ns,reopen_ns'.split(','))
    for i in range(8):
        for n in ([8, 4, 1] if i % 2 else [1, 4, 8]):
            for mode in (['split', 'hot'] if (i // 2) % 2 else ['hot', 'split']):
                for plan in (plans[::-1] if i % 2 else plans):
                    with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as d:
                        r = subprocess.run([binary, plan, d, mode, str(n)], capture_output=True,
                                           text=True, timeout=120)
                        if r.returncode:
                            raise RuntimeError((n, mode, plan, r.stderr))
                        values = list(map(int, (r.stdout.strip()+','+r.stderr.strip()).split(',')))
                        assert len(values) == 8 and 1 <= values[5] <= 256
                        w.writerow([plan, n, mode, i+1, *values])
                        f.flush()
