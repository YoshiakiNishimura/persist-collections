"""Run pinned via taskset. Arguments: release history_latency binary, strace path."""
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path


def phases(trace):
    calls = []
    for line in trace.splitlines():
        if "sync(" not in line:
            continue
        m = re.fullmatch(r".*?f(?:data)?sync\(\d+<.*/\.tmp[^/>]+([^>]*)>\) += 0 <(\d+)\.(\d{6})>", line)
        if not m:
            raise ValueError(line)
        name, seconds, micros = m.groups()
        calls.append((name, int(seconds)*1000000 + int(micros)))
    starts = [i for i, (name, _) in enumerate(calls) if name.startswith("/history/stage-")]
    assert len(starts) == 256
    for n, i in enumerate(starts):
        # First write creates the arena and replaces the anchor. Exclude it.
        if n == 0:
            yield [""] * 5
            continue
        group = calls[i:i+5]
        assert [k for k, _ in group[1:]] == ["/history", "", "/pages.0", "/anchor"]
        assert n == 255 or i+5 <= starts[n+1]
        yield [v for _, v in group]


def run(traced):
    with tempfile.TemporaryDirectory() as folder:
        trace = Path(folder) / "trace"
        command = [sys.argv[1], "--ignored", "--exact", "staggered_pins", "--nocapture"]
        if traced:
            command = [sys.argv[2], "-f", "-T", "-yy", "-e", "trace=fsync,fdatasync",
                       "-o", str(trace)] + command
        result = subprocess.check_output(command, env=dict(os.environ, GC_PLAN="wake"), text=True)
        rows = [line.split("sample,")[1] for line in result.splitlines() if "sample," in line]
        assert len(rows) == 256
        times = phases(trace.read_text()) if traced else [[""]*5]*256
        for i, (row, sync) in enumerate(zip(rows, times, strict=True), 1):
            assert int(row.split(",")[0]) == i
            print(trial, int(traced), row, *sync, sep=",")


if __name__ == "__main__":
    print("trial,traced,update,step_ns,gc_ns,swept,live,debt,run_ns,drain_ns,"
          "delta_us,history_dir_us,store_dir_us,pages_us,anchor_us")
    for trial in range(1, 7):
        for traced in (trial % 2 == 0, trial % 2 != 0):
            run(traced)
            sys.stdout.flush()
