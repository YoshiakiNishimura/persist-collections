"""Run from tools/bench to refresh the comparison."""
import csv
import sys
from pathlib import Path
from statistics import median

stream = sys.argv[1:] == ["stream"]
wide = stream or sys.argv[1:] == ["wide"]
ordered = wide or sys.argv[1:] == ["ordered"]
ranges = ordered or sys.argv[1:] == ["ranges"]
path = Path("measurements/range329.csv" if ranges else "measurements/pin325.csv")
if ordered:
    path = Path("measurements/range340.csv" if wide else "measurements/range330.csv")
if stream:
    path = Path("measurements/range342.csv")
rows = list(csv.DictReader(path.open()))
assert len(rows) == (160 if stream else 98 if ordered else 72 if ranges else 120)
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="840" height="574">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<g font-family="sans-serif" font-size="15" fill="#143553">',
       '<text x="20" y="25">Initial snapshot held · four writers · median of six runs</text>',
       '<text x="202" y="55">Updates/s ↑</text><text x="540" y="55">p99 ms ↓</text>']
data = []
engines = ["history", "sqlite-wal", "lmdb", "redb", "rocksdb"]
if ranges:
    engines.insert(1, "grouped")
    svg[0] = svg[0].replace("574", "674")
if ordered:
    engines.insert(2, "ordered-range")
    svg[0] = svg[0].replace("674", "774")
    svg[3] = svg[3].replace("six","seven")
if stream:
    for engine in ("sqlite-wal","lmdb","redb"):
        engines.insert(engines.index(engine)+1, engine+"-stream")
    svg[0] = svg[0].replace("774", "1060")
    svg[1] = svg[1].replace("15","13")
    svg[3] = svg[3].replace("seven","eight") + '<text x="480" y="25">* cursor, SQL aggregate or streaming fold</text>'
for keys in (["partition", "shared"] if ranges else ["split", "hot"]):
    for engine in engines:
        pair = []
        for pin in (["1"] if ranges else ["0","1"]):
            g = [r for r in rows if (r["keys"], r["engine"], r.get("pinned","1")) == (keys, engine, pin)]
            assert [int(r["round"]) for r in g] == list(range(1, 9 if stream else 8 if ordered else 7))
            pair.append([256e9/int(r["wall_ns"]) for r in g])
        off, on = pair[0], pair[-1]
        p99 = median(int(r["p99_ns"]) for r in g)/1e6
        ratio = median(b/a for a,b in zip(off,on))
        retries = median(int(r["retries"]) for r in g)
        label = keys+" / "+("persist" if engine=="history" else "ordered" if engine=="ordered-range" else engine)
        data.append((label.replace("-stream","*"), median(on), p99))
        if ranges:
            print(f"|{label}|{median(on):.0f} ({min(on):.0f}–{max(on):.0f})|{p99:.1f}|{retries:g}|")
            continue
        print(f"|{label}|{median(off):.0f}|{median(on):.0f} ({min(on):.0f}–{max(on):.0f})|"
              f"{ratio:.2f}×|{p99:.1f}|{retries:g}|")
for i,(label,rate,tail) in enumerate(data):
    y = 76+i*48+(i//len(engines))*14
    svg.append(f'<text x="20" y="{y+17}">{label}</text>')
    for j,(x,value,color) in enumerate([(202,rate,"#167569"),(540,tail,"#995321")]):
        width = 224*value/max(row[j+1] for row in data)
        svg.append(f'<rect x="{x}" y="{y}" width="{width}" height="22" fill="{color}"/>'
                   f'<text x="{x+width+6}" y="{y+17}">{value:.1f}</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
