"""Linux cache probes for private temporary databases only."""
import ctypes as ct
import os
import mmap

libc = ct.CDLL(None, use_errno=True)
libc.mincore.argtypes = (ct.c_void_p, ct.c_size_t, ct.POINTER(ct.c_ubyte))

def resident(file):
    n = os.fstat(file.fileno()).st_size
    pages = (n + mmap.PAGESIZE - 1) // mmap.PAGESIZE
    bits = (ct.c_ubyte * pages)()
    with mmap.mmap(file.fileno(), n, access=mmap.ACCESS_COPY) as region:
        addr = ct.addressof(ct.c_char.from_buffer(region))
        if libc.mincore(addr, n, bits):
            raise OSError(ct.get_errno(), "mincore")
    return sum(x & 1 for x in bits)

def evict(directory):
    size = pages = before = after = 0
    for path in directory.rglob("*"):
        if not path.is_file() or not path.stat().st_size:
            continue
        with path.open("rb") as f:
            n = os.fstat(f.fileno()).st_size
            size += n
            pages += (n + mmap.PAGESIZE - 1) // mmap.PAGESIZE
            before += resident(f)
            for _ in range(2):
                os.fsync(f.fileno())
                os.posix_fadvise(f.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
                left = resident(f)
                if not left:
                    break
            after += left
    return size, pages, before, after
