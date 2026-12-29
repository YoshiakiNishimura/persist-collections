"""Instrument only a private build, retaining the normal lookup closure."""
import csv
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from point_trace import mixed_keys

def instrument(root):
    with (root/"src/lib.rs").open("a") as f:
        f.write("""
std::thread_local! {
    pub static MISS_TIMES: std::cell::Cell<[u64;4]> = const {std::cell::Cell::new([0;4])};
}
""")
    p=root/"src/durable_bplus_tree/session.rs"
    s=p.read_text()
    start=s.index("    fn descend_decoded")
    end=s.index("levels = levels.saturating_sub",start)
    frag=s[start:end]
    assert frag.count("decode(current, bytes)")==1
    frag=frag.replace("let (decoded, size) =", """let zero=std::time::Instant::now();
                let mut loaded=0;
                let (decoded, size) =""").replace("decode(current, bytes)", "loaded=zero.elapsed().as_nanos() as u64; decode(current, bytes)").replace("if eligible {\n                    self.pool.admit", """let routed=zero.elapsed().as_nanos() as u64;
                if eligible {
                    self.pool.admit""").replace("                match step {","""                let stored=zero.elapsed().as_nanos() as u64;
                let [n,a,b,c]=crate::MISS_TIMES.get();
                crate::MISS_TIMES.set([n+1,a+loaded,b+routed-loaded,c+stored-routed]);
                match step {""")
    assert frag.count("MISS_TIMES.set")==1 and frag.count("let routed=")==1
    p.write_text(s[:start]+frag+s[end:])
    p=root/"tools/bench/examples/five/points.rs"
    s=p.read_text().replace("let mut probes =", "let mut marks=Vec::with_capacity(STEPS*width); let mut probes =").replace("let t=Instant::now();","persist_collections::MISS_TIMES.take();let t=Instant::now();").replace("answers[i*width+j]=result;", "marks.push(persist_collections::MISS_TIMES.take());answers[i*width+j]=result;").replace("    if classify {","    for [n,a,b,c] in marks {eprintln!(\"{n},{a},{b},{c}\");}\n    if classify {")
    p.write_text(s)

tmp=os.environ["TMPDIR"]
with tempfile.TemporaryDirectory(dir=tmp) as d:
    root=Path(d)
    for name in ("Cargo.toml","README.md","examples","src","proof-kernel/src","proof-kernel/Cargo.toml",
                 "tools/bench/Cargo.toml","tools/bench/Cargo.lock","tools/bench/examples"):
        src=Path("../..")/name
        dest=root/name
        dest.parent.mkdir(parents=True,exist_ok=True)
        if src.is_dir():
            shutil.copytree(src,dest)
        else:
            shutil.copy(src,dest)
    instrument(root)
    subprocess.run(["cargo","build","--locked","--release","--example","five"],cwd=root/"tools/bench",check=True)
    binary=Path(os.environ["CARGO_TARGET_DIR"])/"release/examples/five"
    env={k:v for k,v in os.environ.items() if not k.startswith("PC_")}
    env["PC_PRIME_SPARE"]="1"
    with open("measurements/cache384.csv") as source:
        expected={(r["plan"],int(r["round"]),int(r["width"]),int(r["epoch"]),int(r["age"])):int(r["misses"]) for r in csv.DictReader(source) if r["plan"]!="inherit"}
    with open(sys.argv[1],"w") as f:
        out=csv.writer(f,lineterminator="\n")
        out.writerow("round,width,plan,epoch,age,point,misses,load_ns,route_ns,admit_ns,total_ns".split(","))
        for seed in range(12):
            for width in ((19,99) if seed%2==0 else (99,19)):
                seq=list(mixed_keys(seed,width))
                for plan in (("fresh","retag") if (seed//2)%2==0 else ("retag","fresh")):
                    with tempfile.TemporaryDirectory(dir=tmp) as db:
                        run=subprocess.run([binary,"move",db,str(width),"points"],input=" ".join(map(str,seq)),
                            env=env if plan=="fresh" else env|{"PC_INHERIT":"1"},capture_output=True,text=True,timeout=120,check=True)
                    times=run.stdout.splitlines()
                    marks=iter(run.stderr.splitlines())
                    pending=set()
                    epoch=age=0
                    for step,key in enumerate(seq[::width+1],1):
                        if len(pending)==32 and key not in pending:
                            epoch+=1
                            pending.clear()
                            age=0
                        age+=1
                        pending.add(key)
                        count=0
                        for j,t in enumerate(times[step].split(",")[2:]):
                            n,a,b,c=map(int,next(marks).split(","))
                            if epoch<2 or not n:
                                continue
                            assert j and a+b+c<=int(t)
                            out.writerow([seed+1,width,plan,epoch,age,j,n,a,b,c,t])
                            count+=n
                        if epoch>=2:
                            assert count==expected.pop((plan,seed+1,width,epoch,age))
                    assert next(marks,None) is None
    assert not expected
