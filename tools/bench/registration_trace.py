import random

def trace(seed, n):
    rng = random.Random(seed)
    b = bytearray()
    for k in range(n):
        ident = k.to_bytes(8,'big')
        b.extend(ident + rng.randbytes(1024))
        b.extend(((1<<40)+k).to_bytes(8,'big') + ident)
        for pair in rng.sample(range(32),2):
            for tag in rng.sample(range(8),3):
                slot = (1<<48) + ((pair*8+tag)<<32) + k
                b.extend(slot.to_bytes(8,'big') + ident)
    return bytes(b)
