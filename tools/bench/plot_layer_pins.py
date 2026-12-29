"""Per-view capture costs and process RSS while all views are live."""
import csv
from pathlib import Path
from statistics import median

path=Path("measurements/layers351.csv")
rows=list(csv.DictReader(path.open()))
assert len(rows)==108
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="945" height="560">',
     '<rect width="100%" height="100%" fill="white"/>',
     '<g font-family="sans-serif" font-size="14" fill="#143553">',
     '<text x="18" y="26">32 sealed keys + 2 active keys · 32 live views · median of six runs</text>']
for col,size in enumerate([128,4096,65536]):
    for n in [1,8,32]:
        values=[]
        for mode in ["copy","shared"]:
            group=[r for r in rows if (r["mode"],int(r["bytes"]),int(r["views"]))==(mode,size,n)]
            assert [int(r["round"]) for r in group]==list(range(1,7))
            times=[list(map(int,r["pins_ns"].split())) for r in group]
            pin=[sum(a)/n/1e3 for a in times]
            first=median(a[0] for a in times)/1e3
            read,drop=[median(int(r[k]) for r in group)/1e3/n for k in ["read_ns","drop_ns"]]
            held=median(int(r["held_kib"]) for r in group)/1024
            values.append([median(pin),read,held])
            print(f"|{size}|{n}|{mode}|{first:.1f}|{median(pin):.1f} ({min(pin):.1f}–{max(pin):.1f})|{read:.1f}|{drop:.1f}|{held:.1f}|")
        if n!=32:
            continue
        x=18+col*310
        svg.append(f'<text x="{x}" y="65" font-weight="bold">{size} B / value</text>')
        for j,title in enumerate(["Capture per view (µs)","Point + range per view (µs)","Process RSS (MiB)"]):
            y=106+134*j
            svg.append(f'<text x="{x}" y="{y}">{title}</text>')
            for i,arm in enumerate(["copy","shared"]):
                height=y+12+32*i
                color=["#536981","#087861"][i]
                v=values[i][j]
                w=153*v/max(a[j] for a in values)
                svg.append(f'<text x="{x}" y="{height+15}">{arm}</text>'
                           f'<rect x="{x+56}" y="{height}" width="{w}" height="20" fill="{color}"/>'
                           f'<text x="{x+63+w}" y="{height+15}">{v:.1f}</text>')
svg.append('<text x="18" y="527">Independent scales per pair. Capture includes the first cache fill. RSS includes the writer and worker.</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
