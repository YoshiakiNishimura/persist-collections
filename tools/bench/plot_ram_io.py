"""Compare paired memory caps on the second, changed point-query trace."""
import csv
import sys
from pathlib import Path
from statistics import median

path = Path(sys.argv[1])
with path.open() as f:
    rows = list(csv.DictReader(f))
plans = ["pread","mapped","lmdb-random","redb","sqlite","rocksdb"]
values = "hits_both" in rows[0]
if values:
    plans = ["pread","bypass","lru8","lru16","lru32","fifo32"]
auto = any(r["plan"]=="medium" for r in rows)
if auto:
    plans = ["pread","bypass","fifo32","short","medium","long"]
handoff = "anon_kib" in rows[0]
change = "decisions" in rows[0]
if change:
    plans = ["pread","bypass","fifo32","medium","repeat16","repeat32"]
    if any(r["plan"]=="sqlite" for r in rows):
        plans = ["pread","mapped" if any(r["plan"]=="mapped" for r in rows) else "repeat32","lmdb-random","redb","sqlite","rocksdb"]
    if handoff:
        plans = ["repeat32","trim","reserve","normal","both","reserveTrim"]
    for r in rows:
        if handoff:
            assert len(r["decisions"]) == 4 and int(r["anon_kib"]) > 0
        else:
            assert len(r["decisions"]) == {"medium":2,"repeat16":8,"repeat32":4}.get(r["plan"],0)
        assert set(r["decisions"]) <= {"B","F"}
locality = "layout" in rows[0]
def arm(row):
    return row["layout"] if locality else int(row["cap_bytes"])

caps = sorted({arm(r) for r in rows})
if locality:
    assert caps == ["clustered", "scattered"]
    assert len({r["cap_bytes"] for r in rows}) == 1
assert len(caps)==2 and len(rows)==144
assert all(int(r["count"])>0 and r["resident_before"]==r["oom_kill"]=="0" for r in rows)
assert len({r["count"] for r in rows})==1
assert len({r["second_seed"] for r in rows})==6
for i in range(1,7):
    group=[r for r in rows if int(r["round"])==i]
    for c in caps:
        assert len({(r["second_seed"],r["unique_first"],r["unique_second"],r["shared_keys"])
                for r in group if not change or arm(r)==c})==1
    assert all(int(r["shared_keys"])<int(r["unique_second"]) and r["second_seed"]!="17" for r in group)
    if locality:
        assert len({(r["first_hot"], r["second_hot"]) for r in group}) == 1
        digests = [{r["trace_sha256"] for r in group if arm(r)==c} for c in caps]
        assert all(len(d)==1 for d in digests) and digests[0]!=digests[1]
    assert {(r["plan"],arm(r),r["pass"]) for r in group}=={
        (plan,cap,phase) for plan in plans for cap in caps for phase in ("1","2")}

def samples(plan,cap):
    group=sorted((r for r in rows if r["plan"]==plan and arm(r)==cap
                  and r["pass"]=="2"), key=lambda r:int(r["round"]))
    return [(int(r["count"])*1e9/int(r["read_ns"]),int(r["p99_ns"])/1000,
             int(r["io_bytes"])/1024/int(r["count"]),int(r["read_ns"])/1000/int(r["count"]))
            for r in group]

def rate(group):
    rates=[r[0] for r in group]
    return f"{median(rates):,.0f} ({min(rates):,.0f}–{max(rates):,.0f})"

data=[]
for plan in plans:
    lo,hi=[samples(plan,c) for c in caps]
    a,b=[list(map(median,zip(*g))) for g in (lo,hi)]
    io,delay=[median(x[j]-y[j] for x,y in zip(lo,hi)) for j in (2,3)]
    suffix = f"{io:+.2f}|{delay:+.1f}"
    if values:
        pair = [r for r in rows if r["plan"]==plan and r["pass"]=="2"]
        if not pair[0]["hits_both"]:
            suffix = "—|—"
        else:
            assert all(sum(int(r[k]) for k in ("hits_both","misses_both","bypasses_both"))
                       == 2*int(r["count"]) for r in pair)
            ratios = [median(100*int(r["hits_both"])/(2*int(r["count"])) for r in pair
                             if arm(r)==c) for c in caps]
            evictions = [median(int(r["evictions_both"]) for r in pair if arm(r)==c)
                         for c in caps]
            suffix = f"{ratios[0]:.1f}/{ratios[1]:.1f}|{evictions[0]:,.0f}/{evictions[1]:,.0f}"
    if auto or handoff:
        choices=[]
        totals=[]
        for c in caps:
            runs=[r for r in pair if arm(r)==c]
            choices.append(sum(int(r["hits_both"] or 0)+int(r["misses_both"] or 0)>0 for r in runs))
            if change:
                choices[-1]=sum(r["decisions"].endswith("F") or plan=="fifo32" for r in runs)
            totals.append(median(
                (int(r["read_ns"])+int(start["read_ns"]))/(2*int(r["count"])*1000)
                for r in runs for start in rows if start["pass"]=="1" and
                start["plan"]==plan and arm(start)==c and start["round"]==r["round"]))
        suffix=f"{choices[0]}/{choices[1]}|{totals[0]:.1f}/{totals[1]:.1f}"
    if handoff:
        rss = [median(int(r["anon_kib"])/1024 for r in pair if arm(r)==c) for c in caps]
        suffix = f"{rss[0]:.1f}/{rss[1]:.1f}|" + suffix.split("|")[1]
    if change and "mapped" in plans:
        suffix = "|".join(str(sum(int(r["io_bytes"])>0 for r in pair if arm(r)==c)) for c in caps)
    print(f"|{plan}|{rate(lo)}|{rate(hi)}|{a[1]:.0f} / {b[1]:.0f}|"
          f"{a[2]:.2f} / {b[2]:.2f}|{suffix}|")
    data.append((plan,a,b))

heading = "Random point reads · new keys on pass 2"
if locality:
    heading = f'90/10 hot keys · {int(rows[0]["cap_bytes"])>>20} MiB cap · pass 2'
if values:
    heading = ("Adaptive cache · " if auto else "Value cache · ") + heading
if change:
    heading = f'Locality change · {int(rows[0]["cap_bytes"])>>20} MiB cap · pass 2'
if "preloaded_bytes" in rows[0]:
    assert all(r["db_bytes"]==r["preloaded_bytes"] and int(r["max_events"])==0 for r in rows)
    heading = "Preloaded · " + heading
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="1020" height="498" viewBox="0 0 1020 498">',
     '<rect width="100%" height="100%" fill="#f8fafc"/>',
     '<g font-family="sans-serif" font-size="14" fill="#17344f">',
     f'<text x="18" y="29" font-weight="bold" font-size="18">{heading}</text>',
     '<text x="18" y="53">WSL ext4 · 256 MiB logical values · 6 paired runs · medians</text>']
colors=["#be5525","#087768"]
for j,cap in enumerate(caps):
    x=650+j*160
    caption=cap if locality else f"{cap>>20} MiB cap"
    if change:
        caption = "dense → sparse" if cap=="clustered" else "sparse → dense"
    svg.append(f'<rect x="{x}" y="18" width="15" height="15" fill="{colors[j]}"/>'
               f'<text x="{x+22}" y="31">{caption}</text>')
for j,title in enumerate(["Lookups/s ↑","p99 µs ↓","Linux KiB/lookup ↓"]):
    x=164+j*285
    svg.append(f'<text x="{x}" y="86" font-weight="bold">{title}</text>')
    scale=192/max(v[j] for _,a,b in data for v in (a,b))
    for i,(name,a,b) in enumerate(data):
        y=101+63*i
        if not j:
            svg.append(f'<text x="18" y="{y+26}">{name}</text>')
        for m,values in enumerate((a,b)):
            width=values[j]*scale
            label=f"{values[j]:.2f}" if j==2 else f"{values[j]:,.0f}"
            svg.append(f'<rect x="{x}" y="{y+m*22}" width="{width:.1f}" height="18" fill="{colors[m]}"/>'
                       f'<text x="{x+width+6:.1f}" y="{y+14+m*22}">{label}</text>')
svg.append('<text x="18" y="486">Linux read_bytes measures guest I/O. Host cache and physical SSD traffic are not measured.</text>')
path.with_suffix(".svg").write_text("\n".join(svg+["</g></svg>"])+"\n")
