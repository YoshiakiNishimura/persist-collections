"""Linux measurement context and opt-in leaf sizing policies."""
import os
import platform
from pathlib import Path


def leaf_bytes(policy, page, block):
    sources = {"os-page": page, "fs-block": block}
    size = sources[policy] if policy in sources else int(policy)
    if size <= 0:
        raise ValueError("leaf budget must be positive")
    return size


def profile(directory, policy):
    cpus = sorted(os.sched_getaffinity(0))
    cache = {}
    for cpu in cpus:
        path = Path(f"/sys/devices/system/cpu/cpu{cpu}/cache")
        for index in path.glob("index*"):
            try:
                line = int((index / "coherency_line_size").read_text())
            except (OSError, ValueError):
                continue
            cache.setdefault(cpu, set()).add(line)
    page = os.sysconf("SC_PAGE_SIZE")
    block = os.statvfs(directory).f_bsize
    return dict(
        os=platform.system(), kernel=platform.release(), arch=platform.machine(),
        affinity=cpus, sysfs_line_bytes={k: sorted(v) for k, v in cache.items()},
        sysconf_page_bytes=page, statvfs_block_bytes=block,
        leaf_policy=policy,
        leaf_bytes=leaf_bytes(policy, page, block) if policy is not None else None,
    )
