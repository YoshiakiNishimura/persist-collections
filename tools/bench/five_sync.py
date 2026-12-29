"""Separate Linux timing of per-file syncs. Do not use traced throughput."""
import os
import re
import subprocess
import sys
import tempfile

adjacent = sys.argv[2:] == ['--adjacent']
print(('mode,' if adjacent else '') + 'width,wall_ns,sync_calls,sync_ms,page_ms,anchor_ms')
cases = [(1, 'overwrite'), (1, 'insert')] if adjacent else [(1, ''), (128, '')]
for width, mode in cases:
    with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as directory:
        cmd = ['strace', '-f', '--seccomp-bpf', '-qq', '-T', '-y',
               '-e', 'trace=write,fsync,fdatasync', sys.argv[1], 'pc', directory, str(width)]
        if mode:
            cmd.append(mode)
        p = subprocess.run(cmd, capture_output=True, check=True, text=True, errors='replace')
        data = p.stderr.rsplit('BEGIN-UPDATES', 1)[1].split('END-UPDATES')[0]
        calls = re.findall(r'fsync\(\d+<([^>]+)>\)\s+= 0 <([0-9.]+)>', data)
        assert len(calls) == 2048 // width
        ms = [float(t)*1000 for _, t in calls]
        assert all('pages.0' in path for path, _ in calls[::2])
        assert all('pages.0' not in path for path, _ in calls[1::2])
        print(*([mode] if mode else []), width, p.stdout.split(',')[2], len(ms), round(sum(ms),3),
              round(sum(ms[::2]),3), round(sum(ms[1::2]),3), sep=',')
