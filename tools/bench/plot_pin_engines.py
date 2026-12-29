"""Run from tools/bench to refresh the comparison."""
import csv
from pathlib import Path
from statistics import median

path = Path("measurements/pin325.csv")
rows = list(csv.DictReader(path.open()))
assert len(rows) == 120
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="840" height="574">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<g font-family="sans-serif" font-size="15" fill="#143553">',
       '<text x="20" y="25">Initial snapshot held · four writers · median of six runs</text>',
       '<text x="202" y="55">Updates/s ↑</text><text x="540" y="55">p99 ms ↓</text>']
data = []
for keys in ["split", "hot"]:
    for engine in ["history", "sqlite-wal", "lmdb", "redb", "rocksdb"]:
        pair = []
        for pin in ["0", "1"]:
            g = [r for r in rows if (r["keys"], r["engine"], r["pinned"]) == (keys, engine, pin)]
            assert [int(r["round"]) for r in g] == list(range(1, 7))
            pair.append([256e9/int(r["wall_ns"]) for r in g])
        off, on = pair
        p99 = median(int(r["p99_ns"]) for r in g)/1e6
        ratio = median(b/a for a,b in zip(off,on))
        retries = median(int(r["retries"]) for r in g)
        label = keys+" / "+("persist" if engine=="history" else engine)
        data.append((label, median(on), p99))
        print(f"|{label}|{median(off):.0f}|{median(on):.0f} ({min(on):.0f}–{max(on):.0f})|"
              f"{ratio:.2f}×|{p99:.1f}|{retries:g}|")
for i,(label,rate,tail) in enumerate(data):
    y = 76+i*48+(i//5)*14
    svg.append(f'<text x="20" y="{y+17}">{label}</text>')
    for j,(x,value,color) in enumerate([(202,rate,"#167569"),(540,tail,"#995321")]):
        width = 224*value/max(row[j+1] for row in data)
        svg.append(f'<rect x="{x}" y="{y}" width="{width}" height="22" fill="{color}"/>'
                   f'<text x="{x+width+6}" y="{y+17}">{value:.1f}</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
