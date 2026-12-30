"""One atomic batch then independent point probes checked against a byte image."""
import csv
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

rust,native,dest=sys.argv[1:4]
plans=["reuse","cached","redb","sqlite","rocksdb","lmdb"]
warm = sys.argv[4:] == ["warm"]
if warm:
    plans[0]="warm"
diag=sys.argv[4:]==["diag"]
if diag:
    plans=["cached","warm","fit","cached_full"]
    detail=open(dest+".detail.csv","w")
    record=csv.writer(detail,lineterminator="\n")
    record.writerow("seed,plan,batch,ns,key,hits,misses,evictions,bytes,pages,extent".split(","))
elif sys.argv[4:]==["fit"]:
    plans[:2]=["warm","fit"]
live=sys.argv[4:] in (["live"],["aged"])
aged=sys.argv[4:]==["aged"]
if live:
    plans[:2]=["fit","live"]
    if aged: plans=plans[:2]
    account=open(dest+".charges.csv","w")
    charges=csv.writer(account,lineterminator="\n")
    charges.writerow("seed,plan,extent,pages,bytes,warm_ns".split(","))
long_run=sys.argv[4:]==["rotate"]
if long_run:
    plans[:2]=["fit","inherit"]
if sys.argv[4:]==["prepared"]:
    long_run=True
    plans[:2]=["fit","prepared"]
if sys.argv[4:]==["repeat"]:
    long_run=True
    plans[:2]=["prepared","repeat"]
encoding=sys.argv[4:]==["encoding"]
storage=encoding or sys.argv[4:]==["storage"]
skew=sys.argv[5] if sys.argv[4:5]==["skew"] else None
tail=skew and sys.argv[6:]==["tail"]
if storage or skew:
    long_run=True
    plans=["full","escaped","expected","compact_sparse"] if encoding else ["full","reserve","sparse","half"]
    if skew: plans=["expected","predict","redb","sqlite","rocksdb","lmdb"]
    if tail: plans=["expected","predict","tail"]
    blocks=open(dest+".blocks.csv","w")
    usage=csv.writer(blocks,lineterminator="\n")
    usage.writerow(["seed","plan","blocks","rss_kib"])
size,width,total=4096,8,1<<20
with open(dest,"w") as f:
    out=csv.writer(f,lineterminator="\n")
    out.writerow(["seed","position","plan","batch","write_ns","prime_ns","close_ns"]+
                 [f"read{i}_ns" for i in range(72)])
    for seed in range(12):
        rng=random.Random(421+seed)
        image=bytearray(rng.randbytes(total))
        pcdata=image.copy()
        data=image.copy()
        counts=[8,32,96]*(8 if long_run else 2)
        batches=sum(counts)//width
        rng.shuffle(counts)
        probes=random.Random(seed+427)
        trace=bytearray()
        batch=0
        for count in counts:
            for k in rng.sample(range(0,256,width),count//width):
                value=rng.randbytes(size*width)
                if skew:
                    v=bytearray(value)
                    if skew=="half": v[::2]=bytes(len(v)//2)
                    elif skew in ("zero","ff") or (skew=="switch" and batch>=batches//2):
                        v[:len(v)*99//100]=bytes([255 if skew=="ff" else 0])*(len(v)*99//100)
                    elif skew not in ("uniform","switch"): raise ValueError(skew)
                    value=bytes(v)
                    batch+=1
                image[k*size:(k+width)*size]=value
                pcdata.extend(k.to_bytes(8,"little")+value)
                data.extend((k*size).to_bytes(8,"little")+value)
                for _ in range(72):
                    key=probes.randrange(total//size)
                    trace.extend(key.to_bytes(8,"little")+image[key*size:(key+1)*size])
        with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as root:
            path=Path(root)/"trace"
            path.write_bytes(trace)
            order=[0,1,5,2,4,3]
            if tail: order=[0,1,2]
            if aged: order=[0,1]
            if diag or storage: order=[0,1,3,2]
            for pos,i in enumerate(order if seed<6 else reversed(order)):
                plan=plans[(seed+i)%len(plans)]
                d=Path(root)/plan
                d.mkdir()
                env={k:v for k,v in os.environ.items() if not k.startswith("PC_MIX_")}
                env.update(PC_MIX_TRACE=str(path),PC_MIX_COUNT="72")
                if diag:
                    env["PC_MIX_DIAG"]=str(Path(root)/"stats")
                if live and plan in ("fit","live"):
                    env["PC_MIX_ACCOUNT"]=str(Path(root)/"account")
                    if aged: env["PC_MIX_AGE"]=str(len(counts))
                if plan=="repeat":
                    env.update(PC_MIX_CACHE="1",PC_MIX_EXTENT="1",PC_MIX_WARM="1",PC_MIX_REPEAT="1")
                if plan in ("inherit","prepared"):
                    env["PC_MIX_INHERIT" if plan=="inherit" else "PC_MIX_PREPARE"]="1"
                    env["PC_MIX_CACHE"]="1"
                    env["PC_MIX_EXTENT"]="1"
                    env["PC_MIX_WARM"]="1"
                if plan=="live": env["PC_MIX_LIVE"]="1"
                if plan in ("fit","cached_full","live"):
                    env["PC_MIX_EXTENT"]="1"
                if plan in ("warm","fit","live"):
                    env["PC_MIX_WARM"]="1"
                if plan in ("cached","warm","fit","cached_full","live"):
                    env["PC_MIX_CACHE"]="1"
                pc=plan in ("repeat","prepared","inherit","reuse","cached","warm","fit","cached_full","live")
                if storage:
                    pc=True
                    if encoding and plan!="full":
                        env["PC_MIX_ESCAPE"]="1"
                    env.update(PC_MIX_CACHE="1",PC_MIX_EXTENT="1",PC_MIX_WARM="1",PC_MIX_STORAGE={"escaped":"full","compact_sparse":"sparse"}.get(plan,plan))
                if skew and plan in ("predict","expected","tail"):
                    pc=True
                    env.update(PC_MIX_CACHE="1",PC_MIX_EXTENT="1",PC_MIX_WARM="1",PC_MIX_ESCAPE="1",PC_MIX_STORAGE="predict" if plan=="tail" else plan)
                    if plan=="tail": env["PC_MIX_TAIL"]="1"
                if pc:
                    cmd=[Path(rust)/"forecast","bounded",d,str(batches),"0","8"]
                else:
                    exe=native if plan in ("rocksdb","lmdb") else Path(rust)/"blob_patch"
                    cmd=[exe,plan,d,str(size),str(total),str(width*size)]
                run=["/usr/bin/time","-o",Path(root)/"usage","-f","%O %M",*cmd] if storage or skew else cmd
                p=subprocess.run(run,input=pcdata if pc else data,env=env,capture_output=True,timeout=120,check=True)
                if storage or skew:
                    usage.writerow([seed,plan,*(Path(root)/"usage").read_text().split()])
                if subprocess.check_output(cmd,input=b"",env=env)!=image:
                    raise RuntimeError((seed,plan))
                if live and pc:
                    charges.writerow([seed,plan,*Path(env["PC_MIX_ACCOUNT"]).read_text().split(",")])
                reads=list(map(int,p.stderr.split()))
                if len(reads)!=batches*72 or len(p.stdout.splitlines())!=batches:
                    raise RuntimeError("length")
                if diag:
                    with open(env["PC_MIX_DIAG"]) as stats:
                        for j,(ns,values) in enumerate(zip(reads,csv.reader(stats),strict=True)):
                            record.writerow([seed,plan,j//72,ns,*values])
                for b,line in enumerate(p.stdout.splitlines()):
                    prime,close,ns=map(int,line.split(b",")[2:]) if pc else (0,0,int(line))
                    out.writerow([seed,pos,plan,b,ns,prime if b==0 else 0,close if b==batches-1 else 0,
                                  *reads[b*72:(b+1)*72]])
                f.flush()

if diag: detail.close()

if live: account.close()

if storage or skew: blocks.close()
