import ctypes
import mmap

libc=ctypes.CDLL(None,use_errno=True)
libc.mincore.argtypes=(ctypes.c_void_p,ctypes.c_size_t,ctypes.c_void_p)
libc.mincore.restype=ctypes.c_int

def resident(fd):
    with mmap.mmap(fd,0,access=mmap.ACCESS_COPY) as m:
        flags=(ctypes.c_ubyte*((len(m)+mmap.PAGESIZE-1)//mmap.PAGESIZE))()
        ptr=ctypes.addressof(ctypes.c_char.from_buffer(m))
        if libc.mincore(ptr,len(m),flags):
            raise OSError(ctypes.get_errno(),'mincore')
        return sum(x&1 for x in flags)
