"""Render paired runs from a CSV. Each adjacent pair contains both modes."""
import csv
import sys
from html import escape
from pathlib import Path
from statistics import median

path, field, baseline, variant, title, unit = sys.argv[1:]
with Path(path).open(encoding="utf-8") as f:
    rows = list(csv.DictReader(f))
assert rows and len(rows) % 2 == 0 and baseline != variant
pairs = []
for i in range(0, len(rows), 2):
    pair = {r["engine"]: float(r[field]) for r in rows[i:i+2]}
    pairs.append((pair[baseline], pair[variant]))
a, b = map(median, zip(*pairs))
limit = max(map(max, pairs))
height = 220 + 35 * len(pairs)
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="880" height="{height}" viewBox="0 0 880 {height}">',
       '<rect width="100%" height="100%" rx="12" fill="#f6f8fa"/>',
       '<g font-family="sans-serif" font-size="16" fill="#162e44">']


def label(x, y, value, size=16, color="#162e44"):
    svg.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}">{escape(value)}</text>')


def pos(value):
    return 166 + 540 * value / limit


blue, green = "#2854a1", "#006b56"
label(24, 36, title, 23)
label(24, 63, f"Median · {unit} · lower is better")
label(710, 43, f"{(b/a-1):+.1%}", 30, green if b < a else blue)
for name, value, y, color in [(baseline, a, 96, blue), (variant, b, 132, green)]:
    label(24, y, name, 18, color)
    svg.append(f'<rect x="166" y="{y-17}" width="{pos(value)-166}" height="20" rx="3" fill="{color}"/>')
    label(pos(value)+10, y, f"{value:.3f}")
label(24, 173, "Paired runs")
for i in range(5):
    label(pos(limit*i/4)-6, 173, f"{limit*i/4:.1f}", 14)
for i, (x, y) in enumerate(pairs):
    row = 205 + 35*i
    label(24, row+5, f"Run {i+1}")
    svg.append(f'<path d="M166 {row} H706" stroke="#d6dce4"/>')
    svg.append(f'<path d="M{pos(x)} {row} H{pos(y)}" stroke="#8493a6" stroke-width="3"/>')
    svg.append(f'<circle cx="{pos(x)}" cy="{row}" r="6" fill="{blue}"/>')
    svg.append(f'<rect x="{pos(y)-5}" y="{row-5}" width="10" height="10" fill="{green}"/>')
    label(740, row+5, f"{(y/x-1):+.1%}", 16, green if y < x else blue)
Path(path).with_suffix(".svg").write_text("\n".join(svg+["</g></svg>",""]), encoding="utf-8")
