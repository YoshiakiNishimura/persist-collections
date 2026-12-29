"""Per-run medians, including one-time preparation in throughput."""
import csv
from collections import defaultdict
from pathlib import Path
from statistics import median

path = Path("measurements/extent356.csv")
groups = defaultdict(list)
for r in csv.DictReader(path.open()):
    groups[int(r["bytes"]), r["mode"], int(r["round"])].append(r)
assert len(groups) == 100
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="820" height="416">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<g font-family="sans-serif" font-size="14" fill="#16344c">',
       '<text x="16" y="24">Linux ext4 · 128 writes with fdatasync · rates including setup (writes/s, 10 runs)</text>']
for i, size in enumerate([34, 68]):
    for j, mode in enumerate(["grow", "keep", "sparse", "reserve", "zero"]):
        rates, setup, write, sync, tail = [], [], [], [], []
        for k in range(1, 11):
            rows = groups[size, mode, k]
            assert [int(r["step"]) for r in rows] == list(range(1, 129))
            prep = int(rows[0]["prep_ns"])
            w, s = [[int(r[f]) for r in rows] for f in ("write_ns", "sync_ns")]
            rates.append(128e9 / (prep + sum(w) + sum(s)))
            setup.append(prep / 1e6)
            write.append(sum(w) / 128000)
            sync.append(sum(s) / 128000)
            tail.append(sorted(a+b for a,b in zip(w,s))[126] / 1000)
        n = median(rates)
        print(f"|{size} / {mode}|{median(setup):.2f}|{median(write):.1f}|{median(sync):.1f}|"
              f"{median(tail):.1f}|{n:.0f} ({min(rates):.0f}–{max(rates):.0f})|")
        y = 44+i*185+j*34
        color = "#067565" if mode == "zero" else "#45669a"
        width = n/5
        svg.append(f'<text x="16" y="{y+15}">{size} B / {mode}</text>'
                   f'<rect x="146" y="{y}" width="{width:.1f}" height="20" fill="{color}"/>'
                   f'<text x="{154+width:.1f}" y="{y+15}">{n:.0f}</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
