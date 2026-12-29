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
    if "--hint" in sys.argv or "--dual" in sys.argv:
        variant = "dual" if "--dual" in sys.argv else "hint"
        for regime in ("cold", "warm"):
            if regime == "warm":
                subprocess.run(command + ["width", "256", "1000000"], check=True, stdout=subprocess.DEVNULL)
            for i in range(7):
                for mode in ["width", variant][::1 if i % 2 == 0 else -1]:
                    if regime == "cold":
                        for path in files:
                            if path.is_file():
                                with path.open("rb") as f:
                                    os.posix_fadvise(f.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
                    proc = subprocess.run(
                        ["/usr/bin/time", "-f", "%M", *command, mode, "256", "1000000"],
                        preexec_fn=bound, capture_output=True, text=True, check=True)
                    print(f"{regime},{mode},{proc.stdout.strip()},{int(proc.stderr)}", flush=True)
        sys.exit()
    if "--width" in sys.argv:
        print("engine,width,ranges,total_ms,rows_per_second,median_ns,first_p99_ns,syscr,peak_kib", flush=True)
        for n in ("100", "1000000"):
            for i in range(8):
                modes = ["16", "64", "256", "1024"]
                j = i % 4
                order = modes[j:] + modes[:j]
                for mode in (order if i < 4 else order[::-1]):
                    for path in files:
                        if path.is_file():
                            with path.open("rb") as f:
                                os.posix_fadvise(f.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
                    proc = subprocess.run(
                        ["/usr/bin/time", "-f", "%M", *command, "width", mode, n],
                        preexec_fn=bound, capture_output=True, text=True, check=True)
                    print(f"{proc.stdout.strip()},{int(proc.stderr)}", flush=True)
        sys.exit()
    if "--stream" in sys.argv:
        print("engine,ranges,total_ms,rows_per_second,lower_median_us,max_us,file_bytes,peak_kib", flush=True)
        for i in range(8):
            for mode in (["large"] if i == 7 else ["collect","stream"][::1 if i%2==0 else -1]):
                for path in files:
                    if path.is_file():
                        with path.open("rb") as f:
                            os.posix_fadvise(f.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
                proc = subprocess.run(["/usr/bin/time", "-f", "%M", *command, mode],
                                      preexec_fn=bound, capture_output=True, text=True, check=True)
                print(f"{proc.stdout.strip()},{size},{int(proc.stderr)}", flush=True)
        sys.exit()
    print("engine,ranges,total_ms,rows_per_second,lower_median_us,p95_us,file_bytes", flush=True)
    for i in range(10):
        for mode in (["direct", "window"] if i % 2 == 0 else ["window", "direct"]):
            for path in files:
                if path.is_file():
                    with path.open("rb") as f:
                        os.posix_fadvise(f.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
            row = subprocess.check_output(command + [mode], preexec_fn=bound, text=True)
            print(f"{row.strip()},{size}", flush=True)
