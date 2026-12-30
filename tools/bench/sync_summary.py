"""Report traced steady-state component means and untraced controls."""
import csv
from pathlib import Path
from statistics import median

folder = Path(__file__).parent / "measurements"
with (folder / "sync442.csv").open() as f:
    data = list(csv.DictReader(f))
keys = ["delta_us", "history_dir_us", "store_dir_us", "pages_us", "anchor_us"]
colors = ["#244963", "#087e83", "#654697", "#b14d22", "#b08112", "#64748b"]
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="700" height="195">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="12" y="22">Traced update time by sync target (share of elapsed time)</text>']
for flag in ("0", "1"):
    groups = [[r for r in data if r["trial"] == str(i) and r["traced"] == flag]
              for i in range(1, 7)]
    assert all(len(g) == 256 for g in groups)
    ordered = [sorted(g[1:], key=lambda r: int(r["step_ns"])) for g in groups]
    for metric in ([256e9/int(g[0]["run_ns"]) for g in groups],
                   *[[int(g[q]["step_ns"])/1e6 for g in ordered] for q in (127, 252)]):
        print(flag, [round(fn(metric), 3) for fn in (min, median, max)])
for j, size in enumerate([255, 3]):
    rows = [r for g in ordered for r in g[-size:]]
    totals = [sum(int(r[k]) for r in rows)/1000 for k in keys]
    elapsed = sum(int(r["step_ns"]) for r in rows)/1e6
    assert all(sum(int(r[k]) for k in keys)*1000 <= int(r["step_ns"]) for r in rows)
    totals.append(elapsed-sum(totals))
    print(size, round(elapsed/len(rows), 3), [round(v/len(rows), 4) for v in totals],
          [round(100*v/elapsed, 2) for v in totals])
    x, y = 124, 41 + 44*j
    svg.append(f'<text x="12" y="{y+18}">{"All" if not j else "Slowest 3"}</text>')
    for color, v in zip(colors, totals):
        width = 550*v/elapsed
        svg.append(f'<rect x="{x}" y="{y}" width="{width}" height="26" fill="{color}"/>')
        x += width
for i, label in enumerate(["Delta", "History directory", "Store directory", "Pages", "Anchor", "Other"]):
    x, y = 14+220*(i%3), 134+28*(i//3)
    svg.append(f'<rect x="{x}" y="{y}" width="15" height="15" fill="{colors[i]}"/>'
               f'<text x="{x+22}" y="{y+14}">{label}</text>')
(folder / "sync442.svg").write_text("\n".join(svg+["</svg>"])+"\n")
