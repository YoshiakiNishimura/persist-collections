"""Linux only. Evict only the temporary benchmark files, never global caches."""
import os
import resource
import subprocess
import sys
import tempfile
from pathlib import Path


def bound():
    limit = 32 * 1024**2
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))


with tempfile.TemporaryDirectory() as directory:
    command = [sys.argv[1], directory]
    subprocess.run(command + ["build"], check=True)
    files = list(Path(directory).iterdir())
    size = sum(p.stat().st_size for p in files if p.is_file())
    assert size > 128 * 1024**2
    print("engine,ranges,total_ms,rows_per_second,lower_median_us,p95_us,file_bytes", flush=True)
    for i in range(10):
        for mode in (["direct", "window"] if i % 2 == 0 else ["window", "direct"]):
            for path in files:
                if path.is_file():
                    with path.open("rb") as f:
                        os.posix_fadvise(f.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
            row = subprocess.check_output(command + [mode], preexec_fn=bound, text=True)
            print(f"{row.strip()},{size}", flush=True)
