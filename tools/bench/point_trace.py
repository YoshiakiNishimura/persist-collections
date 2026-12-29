import random

def mixed_keys(seed, width):
    rng = random.Random(seed)
    hot = 16384 // 10
    def draw():
        return rng.randrange(hot) if rng.randrange(10) else rng.randrange(hot,16384)
    written = []
    for _ in range(128):
        key = draw()
        yield key
        yield key
        # Always generate the same 98 remaining slots to nest all widths.
        other = [rng.choice(written) if written and i%10==0 else draw() for i in range(98)]
        yield from other[:width-1]
        written.append(key)
