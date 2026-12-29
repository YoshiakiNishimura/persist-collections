"""Time the private file preload and DB process in the same CPU/cgroup."""
from pathlib import Path
import subprocess
import sys
from time import monotonic_ns

directory, *command = sys.argv[1:]
start = monotonic_ns()
total = 0
if directory != "-":
    files = [p for p in Path(directory).rglob("*") if p.is_file()]
    total = sum(p.stat().st_size for p in files)
    subprocess.run(["cat", "--", *files], stdout=subprocess.DEVNULL, check=True)
launch = monotonic_ns()
subprocess.run(command, check=True)
end = monotonic_ns()
print(f"{total},{launch-start},{end-launch},{end-start}")
