"""Summarize six paired MVCC placement trials per configuration."""
import csv
from pathlib import Path
from statistics import median

folder = Path(__file__).parent / "measurements"
with (folder / "mvcc446.csv").open() as f:
    rows = list(csv.DictReader(f))
assert len(rows) == 84
plans = ["sidecar", "bounded", "inline", "sqlite-wal", "redb", "lmdb", "rocksdb"]
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="840" height="360">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="15" y="24">Pinned snapshot, disjoint 64-key ranges | median synchronous updates/s (min–max)</text>']
rate = lambda r: 256e9/int(r["wall_ns"])
scale = 252/max(map(rate, rows))
for col, n in enumerate(["4", "8"]):
    left = 117+350*col
    svg.append(f'<text x="{left}" y="57">{n} clients</text>')
    for i, p in enumerate(plans):
        group = [r for r in rows if r["clients"] == n and r["plan"] == p]
        assert [int(r["round"]) for r in group] == list(range(6))
        rates = list(map(rate, group))
        low, mid, high = min(rates), median(rates), max(rates)
        details = [median(int(r[k])/1e6 for r in group) for k in ("p50_ns", "p99_ns")]
        if i < 3:
            details.extend(median(int(r[k]) for r in group) for k in ("groups", "sidecars", "arena"))
            details.append(100*sum(int(r["sidecars"]) for r in group)/sum(int(r["groups"]) for r in group))
        print(n, p, *(round(v, 2) for v in [low, mid, high, *details]))
        y = 87+40*i
        if not col:
            svg.append(f'<text x="14" y="{y+5}">{p}</text>')
        color = "#107972" if i < 3 else "#466298"
        svg.extend([f'<rect x="{left}" y="{y-9}" width="{mid*scale}" height="18" fill="{color}"/>',
                    f'<path d="M{left+low*scale} {y-13} H{left+high*scale}" stroke="#343d50" stroke-width="2"/>',
                    f'<text x="{left+260}" y="{y+5}">{mid:.1f}</text>'])
    for a,b in [("inline","sidecar"), ("bounded","sidecar"), ("inline","rocksdb")]:
        get = lambda p: [rate(r) for r in rows if r["clients"] == n and r["plan"] == p]
        print(n,a,b,sum(x>y for x,y in zip(get(a),get(b))))
print("reported retries",sum(int(r["retries"]) for r in rows))
(folder / "mvcc446.svg").write_text("\n".join(svg+["</svg>"])+"\n")
