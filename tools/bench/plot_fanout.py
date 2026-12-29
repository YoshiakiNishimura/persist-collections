"""Compare independent fanout builds, using a separate time axis per operation."""
import csv
from pathlib import Path
from statistics import median

path = Path(__file__).parent / "measurements" / "fanout.csv"
with path.open() as f:
    rows = list(csv.DictReader(f))
assert len(rows) == 36
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="920" height="512" viewBox="0 0 920 512">',
       '<rect width="100%" height="100%" rx="12" fill="#f6f8fa"/>',
       '<g font-family="sans-serif" font-size="15" fill="#162e44">']


def text(x, y, value, size=15):
    svg.append(f'<text x="{x}" y="{y}" font-size="{size}">{value}</text>')


text(22, 33, "B+ tree fanout  /  median of 6 runs (ms)", 22)
text(22, 60, "Lower is better. Each panel has its own scale. Lines show minimum to maximum.")
for block, n in enumerate([1000000, 10000000]):
    top = 96 + 209 * block
    text(22, top, f"{n:,} rows", 18)
    for col, (field, title) in enumerate([("load_ms", "Sorted load"), ("get_10k_ms", "10K reads"),
                                            ("update_10k_ms", "10K updates")]):
        x = 82 + 280 * col
        text(x, top + 26, title)
        times = [[float(r[field]) for r in rows if r["engine"] == f"width-{w}" and int(r["rows"]) == n]
                 for w in (16, 32, 64)]
        assert all(len(series) == 6 for series in times)
        scale = 186 / max(map(max, times))
        for i, series in enumerate(times):
            y = top + 57 + i * 39
            if col == 0:
                text(22, y+5, 16 << i)
            m = median(series)
            color = ["#2854a1", "#00765b", "#a0491f"][i]
            svg.append(f'<rect x="{x}" y="{y-8}" width="{scale*m}" height="16" fill="{color}"/>')
            svg.append(f'<path d="M{x+scale*min(series)} {y+12} H{x+scale*max(series)}" stroke="{color}" stroke-width="2"/>')
            text(x+194, y+5, f"{m:.2f}")
            print(n, field, 16 << i, f"{m:.2f}", f"{(m/median(times[0])-1):+.1%}")
path.with_suffix(".svg").write_text("\n".join(svg + ["</g></svg>", ""]))
