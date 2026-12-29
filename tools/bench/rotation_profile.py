"""Build a temporary timing-only copy. Run from tools/bench on Linux."""
import csv
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from point_trace import mixed_keys

split = sys.argv[2:]==["split"]

def inject(path):
    src = path.read_text()
    start = src.index("    fn finish(&mut self)")
    stop = src.index("    /// Sync independent puts", start)
    region = src[start:stop]
    def edit(old, new):
        nonlocal region
        assert region.count(old)==1, old
        region = region.replace(old,new)
    edit("self.active.tree.refresh()?;", """let mark=std::time::Instant::now();
                self.active.tree.refresh()?;
                REFRESH.set(mark.elapsed().as_nanos());""")
    edit("let previous = self.finish()?;", """REFRESH.set(0);
        let clock=std::time::Instant::now();
        let previous = self.finish()?;
        let finish=clock.elapsed().as_nanos();""")
    for token,name in [("let newer =","pin"),("let prepare =","open"),("self.worker = Some","clone"),("self.epoch = next;","spawn")]:
        edit(token, f"let {name}_end=clock.elapsed().as_nanos();\n        "+token)
    edit("self.epoch = next;", """MARKS.set(Some([finish-REFRESH.get(), REFRESH.get(), pin_end-finish,
            open_end-pin_end, clone_end-open_end, spawn_end-clone_end]));
        self.epoch = next;""")
    edit("self.active.append(key, value, frame)", """let mark=std::time::Instant::now();
        let result=self.active.append(key,value,frame);
        if let Some(parts)=MARKS.take() {
            let append=mark.elapsed().as_nanos();
            eprintln!("{},{},{},{},{},{},{}",parts[0],parts[1],parts[2],parts[3],parts[4],parts[5],append);
        }
        result""")
    if split:
        token = "self.log\n            .write_all(physical)"
        assert src[:start].count(token)==1
        pre = src[:start].replace(token, """let begin=std::time::Instant::now();
        let result=self.log.write_all(physical);
        let write=begin.elapsed().as_nanos();
        let barrier=std::time::Instant::now();
        result""")
        token = "self.end += bytes.len() as u64;"
        assert pre.count(token)==1
        pre = pre.replace(token, """IO_PARTS.set((write,barrier.elapsed().as_nanos()));
        """+token)
        a=region.index("if let Some(parts)=MARKS.take()")
        b=region.index("        result",a)
        region=region[:a]+"""
        let append=mark.elapsed().as_nanos();
        let (write,sync)=IO_PARTS.take();
        eprintln!("{},{},{},{}", MARKS.take().is_some() as u8,write,sync,append);
        """+region[b:]
    else:
        pre=src[:start]
    path.write_text(pre+region+src[stop:]+"""
std::thread_local! {
    static IO_PARTS: std::cell::Cell<(u128,u128)> = const {std::cell::Cell::new((0,0))};
}
std::thread_local! {
    static MARKS: std::cell::Cell<Option<[u128;6]>> = const { std::cell::Cell::new(None) };
    static REFRESH: std::cell::Cell<u128> = const { std::cell::Cell::new(0) };
}
""")

tmp = os.environ["TMPDIR"]
with tempfile.TemporaryDirectory(dir=tmp) as work:
    root=Path(work)
    for name in ("Cargo.toml","README.md","examples","src","proof-kernel/src","proof-kernel/Cargo.toml",
                 "tools/bench/Cargo.toml","tools/bench/Cargo.lock","tools/bench/examples"):
        source=Path("../..")/name
        dest=root/name
        dest.parent.mkdir(parents=True,exist_ok=True)
        if source.is_dir():
            shutil.copytree(source,dest)
        else:
            shutil.copy(source,dest)
    inject(root/"src/durable_bplus_tree/redo.rs")
    subprocess.run(["cargo","build","--locked","--release","--example","five"],cwd=root/"tools/bench",check=True)
    binary=Path(os.environ["CARGO_TARGET_DIR"])/"release/examples/five"
    with open(sys.argv[1],"w") as f:
        out=csv.writer(f,lineterminator="\n")
        out.writerow("round,width,step,rotated,write_ns,sync_ns,append_ns".split(",") if split else "round,width,step,join_ns,refresh_ns,pin_ns,open_ns,clone_ns,spawn_ns,append_ns".split(","))
        for seed in range(12):
            for width in ([1,19,99] if seed%2==0 else [99,19,1]):
                trace=list(mixed_keys(seed,width))
                with tempfile.TemporaryDirectory(dir=tmp) as d:
                    run=subprocess.run([binary,"move",d,str(width),"points"],input=" ".join(map(str,trace)),
                                       capture_output=True,text=True,check=True,timeout=120)
                marks=run.stderr.splitlines()
                pending=set()
                for step,key in enumerate(trace[::width+1],1):
                    rotate=len(pending)==32 and key not in pending
                    if split:
                        flag,w,s,a=map(int,marks.pop(0).split(","))
                        assert flag==int(rotate) and 0<w+s<=a<=int(run.stdout.splitlines()[step].split(",")[0])
                        out.writerow([seed+1,width,step,flag,w,s,a])
                        if rotate:
                            pending.clear()
                    elif rotate:
                        parts=list(map(int,marks.pop(0).split(",")))
                        assert len(parts)==7 and sum(parts)<=int(run.stdout.splitlines()[step].split(",")[0])
                        out.writerow([seed+1,width,step,*parts])
                        pending.clear()
                    pending.add(key)
                assert not marks and len(run.stdout.splitlines())==129
