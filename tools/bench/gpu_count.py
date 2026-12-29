"""OpenCL experiment. Run with numpy and pyopencl on a real GPU."""
import csv
import sys
from time import perf_counter_ns

import numpy as np
import pyopencl as cl

device = next((d for p in cl.get_platforms() for d in p.get_devices()
               if d.type & cl.device_type.GPU), None)
if device is None:
    sys.exit("No OpenCL GPU detected")
print(device.name, device.driver_version, np.__version__, cl.VERSION_TEXT, file=sys.stderr)
ctx = cl.Context([device])
queue = cl.CommandQueue(ctx, properties=cl.command_queue_properties.PROFILING_ENABLE)
program = cl.Program(ctx, """
__kernel void count_range(__global const uint *xs, uint n, uint lo, uint hi,
                          __global uint *out) {
    size_t i = get_global_id(0);
    uint j = get_local_id(0);
    __local uint sums[128];
    sums[j] = i < n && xs[i] >= lo && xs[i] <= hi;
    for (uint stride = 64; stride; stride >>= 1) {
        barrier(CLK_LOCAL_MEM_FENCE);
        if (j < stride) sums[j] += sums[j + stride];
    }
    if (!j) out[get_group_id(0)] = sums[0];
}
""").build()
kernel = program.count_range
writer = csv.writer(sys.stdout, lineterminator="\n")
writer.writerow(["engine", "rows", "total_ns", "kernel_ns", "rows_per_second", "matches"])
for n in (1, 127, 128, 129, 65539, 4194307):
    xs = np.arange(n, dtype=np.uint32) * np.uint32(2654435761)
    groups = (n + 127) // 128
    result = np.empty(groups, dtype=np.uint32)
    src = cl.Buffer(ctx, cl.mem_flags.READ_ONLY, xs.nbytes)
    dst = cl.Buffer(ctx, cl.mem_flags.WRITE_ONLY, result.nbytes)
    cl.enqueue_copy(queue, src, xs, is_blocking=True)
    for lo, hi in [(0, 0), (0, 2**32-1), (8, 7), (2**30, 3*2**30)]:
        expected = int(np.count_nonzero((xs >= lo) & (xs <= hi)))
        kernel.set_args(src, np.uint32(n), np.uint32(lo), np.uint32(hi), dst)
        for iteration in range(8 if n > 65536 and lo == 2**30 else 1):
            for upload in (iteration % 2 == 0, iteration % 2 == 1):
                start = perf_counter_ns()
                if upload:
                    cl.enqueue_copy(queue, src, xs, is_blocking=False)
                event = cl.enqueue_nd_range_kernel(queue, kernel, (groups * 128,), (128,))
                cl.enqueue_copy(queue, result, dst, is_blocking=True)
                actual = int(result.sum(dtype=np.uint64))
                elapsed = perf_counter_ns() - start
                assert actual == expected
                if iteration:
                    writer.writerow(["upload" if upload else "resident", n, elapsed,
                                     event.profile.end - event.profile.start,
                                     round(n * 1e9 / elapsed), actual])
