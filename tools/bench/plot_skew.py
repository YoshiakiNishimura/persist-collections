"""Summarize mixed runs and compare early/late batches after automatic rotations."""
import csv
from pathlib import Path
import sys
from statistics import median as med

root=Path(sys.argv[1])
dest=Path(sys.argv[2])
series=[]
with open(str(dest)+".csv","w") as output:
    out=csv.writer(output,lineterminator="\n")
    out.writerow("payload,plan,min_rate,median_rate,max_rate,write_p50_us,write_p99_us,read_p99_us,median_blocks,wins,first62_us,next74_us".split(","))
    for mode in ("uniform","half","zero","ff","switch"):
        src=root/(mode+"435.csv")
        with src.open() as f:
            rows=list(csv.DictReader(f))
        with open(str(src)+".blocks.csv") as f:
            usage=list(csv.DictReader(f))
        rates=[]
        for plan in ("expected","predict","lmdb","redb","rocksdb","sqlite"):
            samples,reads,writes,early,late=[],[],[],[],[]
            for seed in range(12):
                run=[r for r in rows if r["plan"]==plan and int(r["seed"])==seed]
                assert [int(r["batch"]) for r in run]==list(range(136))
                rs=[int(r[f"read{i}_ns"]) for r in run for i in range(72)]
                ws=[int(r["write_ns"]) for r in run]
                reads.extend(rs)
                writes.extend(ws)
                early.extend(ws[:62])
                late.extend(ws[62:])
                samples.append(10880e9/(sum(rs)+sum(ws)+sum(int(r["prime_ns"])+int(r["close_ns"]) for r in run)))
            def p99(v):
                return round(sorted(v)[len(v)*99//100]/1000,3)
            if plan=="expected":
                base=samples
            blocks=[int(r["blocks"]) for r in usage if r["plan"]==plan]
            assert len(blocks)==12
            out.writerow([mode,plan,round(min(samples)),round(med(samples)),round(max(samples)),
                          round(med(writes)/1000,3),p99(writes),p99(reads),med(blocks),
                          sum(a>b for a,b in zip(samples,base)),round(med(early)/1000),round(med(late)/1000)])
            rates.append(round(med(samples)))
        series.append((mode,rates))
with open(str(dest)+".svg","w") as f:
    print('<svg xmlns="http://www.w3.org/2000/svg" width="750" height="420"><rect width="100%" height="100%" fill="white"/><text x="14" y="24">Mixed values/s · fixed estimate vs measured expansion</text>',file=f)
    for j,(label,color) in enumerate([("fixed","#536891"),("adaptive","#008269")]):
        print(f'<text x="{370+j*138}" y="49" fill="{color}">{label}</text>',file=f)
        for i,(mode,rates) in enumerate(series):
            y=65+i*69+j*26
            width=490*rates[j]/max(max(v[:2]) for _,v in series)
            if j==0:
                print(f'<text x="15" y="{y+26}">{mode}</text>',file=f)
            print(f'<rect x="110" y="{y}" height="22" width="{width}" fill="{color}"/><text x="{120+width}" y="{y+16}">{rates[j]:,}</text>',file=f)
    print("</svg>",file=f)
