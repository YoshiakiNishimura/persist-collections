"""Linux process-level checks against the release inventory example."""
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import tempfile
import time

exe = Path(os.environ.get("CARGO_TARGET_DIR", "target")) / "release/examples/inventory"
rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
if rounds < 1:
    raise ValueError("expected a positive transfer count")

with tempfile.TemporaryDirectory() as directory:
    def command(*args):
        return [exe, directory, *map(str, args)]

    def run(*args):
        return subprocess.check_output(command(*args), text=True)

    def check():
        rows = dict(tuple(map(int, line.split())) for line in run("list").splitlines())
        assert rows.keys() == {1, 2} and sum(rows.values()) == total, rows
        return rows[2]

    total = rounds + 100
    run("put", 1, total)
    run("put", 2, 0)
    move = command("move", 1, 1, 2, 1)
    # Constrain only the child's maximum file size. Allow a partial record.
    pages = Path(directory) / "pages.0"
    limit = pages.stat().st_size + 5

    def restrict_file():
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))

    failed = subprocess.run(move, preexec_fn=restrict_file, capture_output=True)
    assert failed.returncode != 0 and pages.stat().st_size == limit, failed.stderr
    assert check() == 0
    killed = 0
    visible = 0
    for i in range(100):
        move = command("move", i+1, 1, 2, 1)
        with subprocess.Popen(move) as writer:
            time.sleep((i % 25) * 0.00025)
            if writer.poll() is None:
                writer.kill()
            status = writer.wait()
        assert status in (0, -signal.SIGKILL), status
        killed += status == -signal.SIGKILL
        new = check()
        assert new == i + 1 or (status != 0 and new == i)
        visible += new == i + 1
        subprocess.run(move, check=True)
        assert check() == i + 1
    assert killed > 0
    for i in range(1, rounds + 1):
        run("move", 100+i, 1, 2, 1)
        if i % 100 == 0 or i == rounds:
            assert check() == 100 + i
    print(f"file limit recovered, {killed}/100 killed, {visible} moves visible after restart, {rounds} transfers verified")
