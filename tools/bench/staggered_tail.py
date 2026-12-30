"""Decompose the slowest 3 of each 256 steps using the original paired samples."""
import csv
from pathlib import Path
from statistics import median

data = Path(__file__).parent / "measurements"
with (data / "staggered440.csv").open() as f:
    rows = list(csv.DictReader(f))

svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="620" height="200">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="12" y="24">Slowest 3 updates per trial, pooled mean (ms)</text>',
       '<text x="12" y="186" fill="#10586a">Outside GC</text>',
       '<text x="135" y="186" fill="#a44410">GC call</text>']
with (data / "tail441.csv").open("w", newline="") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow(["plan", "round", "update", "step_ns", "outside_gc_ns", "gc_ns", "swept"])
    for index, plan in enumerate(("throttle", "full", "wake")):
        tail = []
        residual = []
        for trial in range(1, 7):
            group = [r for r in rows if r["plan"] == plan and int(r["round"]) == trial]
            assert len(group) == 256
            residual.append(sorted(int(r["step_ns"]) - int(r["gc_ns"]) for r in group)[253])
            for row in sorted(group, key=lambda r: -int(r["step_ns"]))[:3]:
                total, gc = int(row["step_ns"]), int(row["gc_ns"])
                assert total >= gc
                writer.writerow([plan, trial, row["update"], total, total-gc, gc, row["swept"]])
                tail.append((total-gc, gc, row["swept"] == "true"))
        outside, inside, swept = map(sum, zip(*tail))
        a, b = outside / 18e6, inside / 18e6
        print(plan, swept, round(a, 2), round(b, 2), round(100*b/(a+b), 2),
              [round(fn(residual)/1e6, 2) for fn in (min, median, max)])
        y = 59 + 43*index
        svg.extend([f'<text x="12" y="{y}">{plan}</text>',
                    f'<rect x="100" y="{y-15}" width="{6*a}" height="19" fill="#10586a"/>',
                    f'<rect x="{100+6*a}" y="{y-15}" width="{6*b}" height="19" fill="#de782c"/>',
                    f'<text x="{108+6*(a+b)}" y="{y}">{a+b:.1f}</text>'])
(data / "tail441.svg").write_text("\n".join(svg + ["</svg>"]) + "\n")
