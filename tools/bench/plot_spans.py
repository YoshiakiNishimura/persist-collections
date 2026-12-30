"""Compare boundary and dense records, checking both passes per input."""
import sys
from collections import defaultdict
import csv
from pathlib import Path
from statistics import median

folder = Path(__file__).parent/"measurements"
budgeted = sys.argv[1:] == ["--gap-budget"]
stem = "ram451" if budgeted else "ram450"
plans = ("dense", "budgeted", "mapped") if budgeted else ("dense","mapped")
merged = sys.argv[1:] == ["--merged"]
hints = merged or sys.argv[1:] == ["--span-hints"]
if hints:
    stem = "ram452"
    plans = ("dense", "first", "span")
if merged:
    stem = "ram453"
    plans = ("span", "merged", "capped")
groups = defaultdict(list)
traces = defaultdict(set)
with (folder/f"{stem}.csv").open() as f:
    for r in csv.DictReader(f):
        k = (r["round"], r["layout"])
        traces[k].add(r["trace_sha256"])
        groups[r["plan"], r["order"], k].append(r)
assert len(groups)==24*len(plans) and len(traces)==12 and all(len(t)==1 for t in traces.values())
summary = []
for order in ("cold","forward"):
    results = {}
    for plan in plans:
        metrics = {}
        for k in traces:
            a,b = groups[plan,order,k]
            assert (a["pass"], b["pass"]) == ("1","2")
            assert int(a["observed"])==8192 and int(a["resident_before"])==int(a["oom_kill"])==0
            assert a["crossings"] == groups[plan,"cold",k][0]["crossings"]
            if hints:
                assert a["db_bytes"] == groups[plans[0],order,k][0]["db_bytes"]
                assert a["crossings"] == groups[plans[0],order,k][0]["crossings"]
                assert 0 <= int(a["accepted"]) <= 8192
            metrics[k] = [int(a["wall_ns"])/1e6, int(a["db_bytes"])/2**20,
                          100*int(a["crossings"])/8192, int(a["major_faults"]),
                          int(a["minor_faults"]),sum(int(r["io_bytes"]) for r in [a,b])/8192/1024,
                          8192e9/sum(int(r["read_ns"]) for r in [a,b]),
                          int(a["p99_ns"])/1e3, int(b["p99_ns"])/1e3]
        mid = [median(c) for c in zip(*metrics.values())]
        totals = [m[0] for m in metrics.values()]
        results[plan]=metrics
        print(order,plan,*[round(v,2) for v in [*mid,min(totals),max(totals)]])
        if hints:
            print("accepted",median(int(groups[plan,order,k][0]["accepted"]) for k in traces))
        summary.append((order,plan,mid))
    for plan in plans[1:]:
        print(plan,"wins",sum(results[plan][k][0]<results[plans[0]][k][0] for k in traces))
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="790" height="320">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<text x="183" y="26">Median total ms</text><text x="485" y="26">Median major faults</text>']
for i,(order,plan,metrics) in enumerate(summary):
    y = 65+43*i
    label = "boundary" if plan=="mapped" else plan
    color = {"merged":"#466396","capped":"#ac5315","first":"#ac5315","span":"#04796c","mapped":"#04796c","dense":"#466396","budgeted":"#ac5315"}[plan]
    svg.append(f'<text x="15" y="{y}">{order} / {label}</text>')
    for k,x in [(0,183),(3,485)]:
        width = 214*metrics[k]/max(m[k] for _,_,m in summary)
        svg.append(f'<rect x="{x}" y="{y-16}" width="{width}" height="20" fill="{color}"/>'
                   f'<text x="{x+width+6}" y="{y}">{metrics[k]:.1f}</text>')
(folder/f"{stem}.svg").write_text("\n".join(svg+["</svg>"])+"\n")
