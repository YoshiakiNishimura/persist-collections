"""Rotate all plans and reverse each order on a second pass."""
import csv
import os
import subprocess
import sys
import tempfile

rust,native,out = sys.argv[1:4]
plans = ["pc","lmdb","redb","inline","sqlite","rocksdb"]
if sys.argv[4:] == ["redo"]:
    plans = ["pc","redo32","redb","redo128","lmdb","replay"]
if sys.argv[4:] == ["pipeline"]:
    plans = ["pc","redo32","pipe32","prepared32","prepared64","redo128"]
if sys.argv[4:] == ["shared"]:
    plans = ["prepared32","lmdb","redb","shared32","sqlite","rocksdb"]
if sys.argv[4:] == ["barrier"]:
    plans = ["prepared32","shared32","sync64","syncPlain32","sync32","shared64"]
if sys.argv[4:] == ["fixed"]:
    plans = ["shared32","lmdb","redb","fixed32","sqlite","rocksdb"]
prime=sys.argv[4:]==["prime"]
if prime:
    plans=["fixed32","warm64","async32","fixed64","warm32","async64"]
if sys.argv[4:]==["replace"]:
    prime=True
    plans=["warm32","repeat32","refill32","swap32","twice32","wait32"]
env = {k:v for k,v in os.environ.items() if not k.startswith("PC_")}
env.update(PC_ANCHOR_DATA="1",PC_HISTORY_LIMIT=str(os.sysconf("SC_PAGE_SIZE")))
with open(out,"w") as f:
    writer=csv.writer(f,lineterminator="\n")
    writer.writerow("round,width,engine,open_ns,step,wall_ns,pin_ns,commit_ns,read_ns".split(",") + (["setup_ns"] if prime else []))
    for i in range(2*len(plans)):
        shift=i%len(plans)
        order=plans[shift:]+plans[:shift]
        if i>=len(plans):
            order.reverse()
        for width in ([16,128] if i%2==0 else [128,16]):
            for plan in order:
                binary=native if plan in ("lmdb","rocksdb") else rust
                with tempfile.TemporaryDirectory(dir=env["TMPDIR"]) as tmp:
                    log=subprocess.check_output([binary,plan,tmp,str(width),"pinned"],env=env,text=True,timeout=120).splitlines()
                    assert len(log)==129
                    opened,*setup=map(int,log[0].split(","))
                    if prime: assert len(setup)==1
                    for j,line in enumerate(log[1:]):
                        times=list(map(int,line.split(",")))
                        assert len(times)==4 and times[0]>=sum(times[1:]) and min(times)>0
                        writer.writerow([i+1,width,plan,opened,j+1,*times,*(setup if prime else [])])
                    f.flush()
