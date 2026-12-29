"""Summarize a full --layout-matrix rotation and its independent --repack run."""
import csv
from pathlib import Path
from statistics import median
import sys

def read(path, rounds):
    with open(path) as f:
        rows = list(csv.DictReader(f))
    expected = {(mode,str(run),phase) for mode in names for run in range(1,rounds+1)
                for phase in ("cold","repeat")}
    assert len(rows) == len(expected) and all(r["after"] == "0" for r in rows)
    assert {(r["engine"],r["run"],r["pass"]) for r in rows} == expected
    return rows

names = {"packed":"Bisect", "aligned":"Bisect + align", "predict":"Predict", "both":"Predict + align"}
cold, repack = read(sys.argv[1],12), read(sys.argv[2],4)
def values(rows, mode, field, unit, phase="cold"):
    return [int(r[field])/unit for r in rows if r["engine"]==mode and r["pass"]==phase]

svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1000 620">',
       '<rect width="1000" height="620" rx="14" fill="#f2f7fb"/>',
       '<g font-family="sans-serif" fill="#142d41" font-size="15">']
def text(x,y,s,size=15):
    svg.append(f'<text x="{x}" y="{y}" font-size="{size}">{s}</text>')

text(28,39,"Leaf placement and width prediction",24)
text(28,68,"262,144 values × 1 KiB · median and full range · lower is better · independent scales")
for i,(data,field,unit,title) in enumerate([
        (cold,"total_ns",1e6,"Cold lookup time (ms)"),
        (cold,"bytes",2**20,"File length (MiB)"),
        (repack,"update_ns",1e6,"4,096 replacements (ms)"),
        (repack,"compact_ns",1e6,"Compaction (ms)")]):
    x,y = 20 + (i%2)*490, 90 + (i//2)*245
    svg.append(f'<rect x="{x}" y="{y}" width="470" height="230" fill="white" rx="12"/>')
    text(x+16,y+29,title,18)
    per = {m:values(data,m,field,unit) for m in names}
    scale = 235 / max(max(v) for v in per.values())
    for j,(mode,v) in enumerate(per.items()):
        left,cy = x+145,y+62+j*45
        color = "#138578" if mode=="both" else "#6999c6"
        text(x+15,cy+5,names[mode])
        svg.append(f'<rect x="{left}" y="{cy-10}" width="{median(v)*scale}" height="20" rx="3" fill="{color}"/>')
        svg.append(f'<path d="M{left+min(v)*scale} {cy}H{left+max(v)*scale}" stroke="#173344" stroke-width="2"/>')
        text(x+393,cy+5,f"{median(v):.2f}")
        print(field,mode,*[round(f(v),2) for f in (min,median,max)])
text(28,602,"Linux random advice · 12 read rounds · 4 rebuild rounds · values verified")
Path(sys.argv[1]).with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
for m in names:
    ns = median(values(cold,m,"total_ns",1))
    print(m,round(2048e9/ns),round(median(values(cold,m,"read_bytes",2**20)),2),
          round(median(values(cold,m,"p99_ns",1e3)),2),round(median(values(cold,m,"total_ns",1e6,"repeat")),2))
