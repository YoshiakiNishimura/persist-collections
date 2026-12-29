"""Resample mirrored round pairs together, preserving within-round matches."""
import csv
import sys
import itertools
from pathlib import Path
from statistics import median

path = Path("measurements/factorial347.csv" if sys.argv[1:] == ["public"] else "measurements/factorial346.csv")
rows = list(csv.DictReader(path.open()))
assert len(rows)==180
def sample(keys,policy,scan):
    result = [r for r in rows if (r["keys"],r["policy"],r["scan"])==(keys,policy,scan)]
    assert [int(r["round"]) for r in result] == list(range(1,11))
    return result

def interval(ratios):
    # Enumerate all 5^5 bootstrap samples of the five mirrored blocks.
    estimates = sorted(median(ratios[k] for i in indices for k in (2*i,2*i+1))
                       for indices in itertools.product(range(5),repeat=5))
    return f"{median(ratios):.2f} [{estimates[78]:.2f}, {estimates[-79]:.2f}]"

svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="780">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<g font-family="sans-serif" font-size="14" fill="#143553">',
       '<text x="16" y="24">Grouped MVCC · 4 writers · 1,024 rows per scan · medians of 10 runs</text>',
       '<text x="16" y="52">Range / admission / scan</text><text x="260" y="52">Updates/s ↑</text>',
       '<text x="510" y="52">p99 ms ↓</text><text x="760" y="52">Retries / 256 updates ↓</text>']
data=[]
for keys,policy,scan in itertools.product(["partition","shared"],["none","gate","feedback"],["vec","direct","default"]):
    group=sample(keys,policy,scan)
    base=sample(keys,"none","vec")
    rates=[256e9/int(r["wall_ns"]) for r in group]
    tail=median(int(r["p99_ns"]) for r in group)/1e6
    retries=median(int(r["retries"]) for r in group)
    throughput=interval([int(b["wall_ns"])/int(a["wall_ns"]) for a,b in zip(group,base)])
    latency=interval([int(a["p99_ns"])/int(b["p99_ns"]) for a,b in zip(group,base)])
    label=f"{keys} / {policy} / {scan}"
    data.append((label,median(rates),tail,retries))
    print(f"|{label}|{median(rates):.0f} ({min(rates):.0f}–{max(rates):.0f})|{throughput}|{tail:.1f}|{latency}|{retries:g}|")
for i,row in enumerate(data):
    y=68+36*i+10*(i//3)
    svg.append(f'<text x="16" y="{y+16}">{row[0]}</text>')
    for j in range(1,4):
        x=260+250*(j-1)
        color=["#536981","#a65c27","#087861"][(i//3)%3]
        width=174*row[j]/max(1,max(r[j] for r in data))
        svg.append(f'<rect x="{x}" y="{y}" width="{width}" height="21" fill="{color}"/>'
                   f'<text x="{x+width+5}" y="{y+16}">{row[j]:.1f}</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
