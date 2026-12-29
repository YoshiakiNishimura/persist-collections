"""Render all eight samples per read window. Run in tools/bench."""
import csv
from pathlib import Path
from statistics import median

source = Path("measurements/windows.csv")
with source.open() as file:
    rows = list(csv.DictReader(file))
svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 840 490" width="840" height="490">',
       '<rect width="840" height="490" fill="#f8fafc"/>',
       '<g font-family="sans-serif" font-size="16" fill="#142945">',
       '<text x="28" y="34" font-size="21" font-weight="bold">Read-ahead window / total scan time (ms)</text>',
       '<text x="28" y="61">Dots: 8 runs   |   Dark mark: median   |   Lower is faster</text>']
for base, width, title in [(97, "100", "256 short scans × 100 rows"),
                           (300, "1000000", "16 scans × 1 million rows")]:
    svg.append(f'<text x="28" y="{base}" font-weight="bold">{title}</text>')
    for i, size in enumerate(["16", "64", "256", "1024"]):
        samples = [float(r["total_ms"]) for r in rows
                   if r["width"] == width and r["engine"] == size]
        assert len(samples) == 8
        y = base + 32 + i * 35
        m = median(samples)
        x = 126 + 2*m
        svg.extend([f'<text x="28" y="{y+5}">{size} KiB</text>',
                    f'<rect x="126" y="{y-9}" width="{2*m}" height="18" fill="#c5e8ee"/>',
                    f'<text x="745" y="{y+5}">{m:.2f}</text>'])
        for v in samples:
            svg.append(f'<circle cx="{126+2*v}" cy="{y}" r="4" fill="#007d89" opacity=".7"/>')
        svg.append(f'<path d="M{x},{y-12}v24" stroke="#142945" stroke-width="3"/>')
source.with_suffix(".svg").write_text("\n".join(svg + ["</g></svg>"]) + "\n")
