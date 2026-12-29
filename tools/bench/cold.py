"""WSL/Linux file-cache experiment, only on fresh private temporary files."""
import argparse
import json
from host_layout import profile
import csv
import ctypes as ct
import mmap
import os
from pathlib import Path
import subprocess
import sys
import tempfile

libc = ct.CDLL(None, use_errno=True)
libc.mincore.argtypes = (ct.c_void_p, ct.c_size_t, ct.POINTER(ct.c_ubyte))

def resident(file):
    n = os.fstat(file.fileno()).st_size
    pages = (n + mmap.PAGESIZE - 1) // mmap.PAGESIZE
    bits = (ct.c_ubyte * pages)()
    with mmap.mmap(file.fileno(), n, access=mmap.ACCESS_COPY) as region:
        addr = ct.addressof(ct.c_char.from_buffer(region))
        if libc.mincore(addr, n, bits):
            raise OSError(ct.get_errno(), "mincore")
    return sum(x & 1 for x in bits)

def evict(directory):
    size = pages = before = after = 0
    for path in directory.rglob("*"):
        if not path.is_file() or not path.stat().st_size:
            continue
        with path.open("rb") as f:
            n = os.fstat(f.fileno()).st_size
            size += n
            pages += (n + mmap.PAGESIZE - 1) // mmap.PAGESIZE
            before += resident(f)
            for _ in range(2):
                os.fsync(f.fileno())
                os.posix_fadvise(f.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
                left = resident(f)
                if not left:
                    break
            after += left
    return size, pages, before, after

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("rust")
parser.add_argument("native")
parser.add_argument("output")
parser.add_argument("--leaf", action="store_true")
parser.add_argument("--repack", action="store_true")
parser.add_argument("--budget", help="os-page (default for --leaf/--repack), fs-block or positive bytes")
parser.add_argument("--baseline", help="compare two Rust binaries with the same --repack budget")
parser.add_argument("--fragments", action="store_true", help="compare bisection binaries without prediction")
parser.add_argument("--five-page", action="store_true", help="compare OS-page leaf target with four other engines")
parser.add_argument("--advice", action="store_true", help="compare Linux normal and random readahead")
parser.add_argument("--align", action="store_true", help="packed vs OS-page-contained leaves, both with random advice")
parser.add_argument("--layout-matrix", action="store_true", help="cross bisection/prediction with packed/page-contained placement")
parser.add_argument("--compare-layouts", action="store_true", help="balanced five-engine reads with reopen and layout variants")
parser.add_argument("--prefixes", action="store_true", help="default vs page-limited prefixes on predicted aligned leaves")
parser.add_argument("--binary-values", action="store_true", help="Postcard Vec vs bulk byte decoding on the same stored format")
parser.add_argument("--compare-binary", action="store_true", help="balanced five-engine reads including both page-prefix decoders")
parser.add_argument("--compare-mapped", action="store_true")
parser.add_argument("--adaptive-prefetch", action="store_true")
parser.add_argument("--prefetch", action="store_true")
parser.add_argument("--mapped", action="store_true")
parser.add_argument("--borrow-leaf", action="store_true", help="compare owned and borrowed leaf decoders")
args = parser.parse_args()
if args.adaptive_prefetch:
    args.prefetch = True
if args.prefetch:
    if any(v for k,v in vars(args).items() if k not in ("adaptive_prefetch","prefetch","rust","native","output")):
        parser.error("--prefetch is standalone")
    args.compare_layouts = True
if args.compare_mapped:
    if any(v for k,v in vars(args).items() if k not in ("compare_mapped","rust","native","output")):
        parser.error("--compare-mapped is standalone")
    args.compare_layouts = True
if args.mapped and any(v for k,v in vars(args).items() if k not in ("mapped","rust","native","output")):
    parser.error("--mapped is standalone")
if args.borrow_leaf and any(v for k,v in vars(args).items() if k not in ("borrow_leaf","rust","native","output")):
    parser.error("--borrow-leaf is standalone")
if args.compare_binary:
    if any(v for k,v in vars(args).items() if k not in ("compare_binary","rust","native","output")):
        parser.error("--compare-binary is standalone")
    args.compare_layouts = True
if args.binary_values and any(v for k,v in vars(args).items() if k not in ("binary_values","rust","native","output")):
    parser.error("--binary-values is standalone")
if args.prefixes and any(v for k,v in vars(args).items() if k not in ("prefixes","rust","native","output")):
    parser.error("--prefixes is standalone")
if args.compare_layouts and any(v for k,v in vars(args).items() if k not in ("compare_layouts","compare_binary","compare_mapped","adaptive_prefetch","prefetch","rust","native","output")):
    parser.error("--compare-layouts is standalone")
if args.layout_matrix and (args.align or args.advice or args.five_page or args.baseline):
    parser.error("--layout-matrix cannot be combined with another comparison")
if args.align and (args.advice or args.five_page or args.repack or args.baseline):
    parser.error("--align requires ordinary point reads")
if args.advice and (args.five_page or args.repack or args.baseline):
    parser.error("--advice requires point reads without --five-page")
if args.five_page and (args.leaf or args.budget or args.repack or args.baseline):
    parser.error("--five-page is a standalone comparison")
if args.fragments and not args.baseline:
    parser.error("--fragments requires --baseline")
rust, native, output = args.rust, args.native, args.output
repack = args.repack
leaf = args.layout_matrix or args.align or args.advice or args.leaf or repack or args.budget is not None
policy = (args.budget if args.budget is not None else "os-page") if leaf else None
engines = ["pc","budget"] if leaf else ["pc","redb","lmdb","sqlite","rocksdb"]
if args.layout_matrix:
    engines = ["packed", "aligned", "predict", "both"]
if args.align:
    engines = ["packed", "aligned"]
if args.advice:
    engines = ["normal", "random"]
if args.five_page:
    policy = "os-page"
    engines[0] = "budget"
if args.baseline:
    if not repack:
        parser.error("--baseline requires --repack")
    engines = ["bisect", "fragments" if args.fragments else "hint"]

if args.compare_layouts:
    policy = "os-page"
    engines = ["pc","lmdb","packed","redb","aligned","sqlite","both","rocksdb","lmdb-random"]

if args.compare_binary:
    engines = ["pc","lmdb","vec","redb","binary","sqlite","both","rocksdb","lmdb-random"]

if args.prefixes:
    policy = "os-page"
    engines = ["fixed", "boundary"]

if args.binary_values:
    policy = "os-page"
    engines = ["vec", "binary"]

if args.borrow_leaf:
    policy = "os-page"
    engines = ["owned", "borrowed"]

if args.mapped:
    policy = "os-page"
    engines = ["pread","mapped"]

if args.compare_mapped:
    engines = ["binary","lmdb","pread","redb","normal-map","sqlite","random-map","rocksdb","lmdb-random"]

if args.prefetch:
    engines = ["normal-map","random-map","hint4","hint16","hint64"]

if args.adaptive_prefetch:
    engines = ["never","always","paired4","paired8","phase"]

def invoke(engine, directory, mode):
    binary = native if engine in ("lmdb","rocksdb","lmdb-random") else rust
    env = dict(os.environ)
    env.pop("PC_PAGE_PREFIX", None)
    env.pop("PC_BINARY", None)
    env.pop("PC_BORROW", None)
    env.pop("PC_MAPPING", None)
    env.pop("PC_WINDOW", None)
    env.pop("PC_ADAPT_HINT", None)
    if args.adaptive_prefetch:
        env["PC_ADAPT_HINT"] = engine
    if args.prefetch and mode != "load":
        env["PC_WINDOW"] = engine[4:] if engine.startswith("hint") else "0"
        engine = "normal-map" if engine=="normal-map" else "random-map"
    elif args.prefetch:
        engine = "random-map"
    if (args.prefetch or args.compare_mapped) and engine in ("pread","normal-map","random-map"):
        env["PC_BORROW"] = "1"
        if engine != "pread":
            env["PC_MAPPING"] = "normal" if engine=="normal-map" else "1"
        engine = "binary"
    if args.mapped:
        if engine == "mapped": env["PC_MAPPING"] = "1"
        env["PC_BORROW"] = "1"
        engine = "binary"
    if args.borrow_leaf:
        if engine == "borrowed":
            env["PC_BORROW"] = "1"
        engine = "binary"
    if args.mapped or args.borrow_leaf or args.binary_values or ((args.prefetch or args.compare_mapped or args.compare_binary) and engine in ("vec", "binary")):
        if engine == "binary":
            env["PC_BINARY"] = "1"
        env["PC_PAGE_PREFIX"] = str(host["sysconf_page_bytes"])
        engine = "both"
    if args.prefixes:
        if engine == "boundary":
            env["PC_PAGE_PREFIX"] = str(host["sysconf_page_bytes"])
        engine = "both"
    env.pop("PC_LEAF_BYTES", None)
    env.pop("PC_PREDICT", None)
    env.pop("PC_RANDOM", None)
    env.pop("PC_LEAF_BOUNDARY", None)
    if engine in ("aligned", "both"):
        env["PC_LEAF_BOUNDARY"] = str(host["sysconf_page_bytes"])
    if engine in ("random", "packed", "aligned", "predict", "both"):
        env["PC_RANDOM"] = "1"
    if engine in ("hint", "predict", "both"):
        env["PC_PREDICT"] = "1"
    if engine == "bisect":
        binary = args.baseline
    if engine in ("budget", "bisect", "hint", "fragments", "normal", "random", "packed", "aligned", "predict", "both"):
        engine = "pc"
        env["PC_LEAF_BYTES"] = str(host["leaf_bytes"])
    return subprocess.check_output([binary,engine,directory,mode],text=True,timeout=300,env=env)

with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as root, open(output,"w") as f:
    host = profile(root, policy)
    Path(str(output) + ".host.json").write_text(json.dumps(host, indent=2) + "\n")
    w = csv.writer(f,lineterminator="\n")
    fields = "engine,run,pass,bytes,pages,before,after,total_ns,p50_ns,p99_ns,p999_ns,read_bytes"
    if args.prefetch:
        fields = fields.replace("_ns,p", "_ns,batch_p")
    if args.adaptive_prefetch:
        fields += ",hint_batches,minor_faults,major_faults"
    w.writerow(fields.split(",") + (["update_ns","compact_ns"] if repack else []) + (["open_ns","open_bytes"] if args.compare_layouts else []))
    for e in engines:
        d = Path(root)/e
        d.mkdir()
        print("load",e)
        if not repack:
            invoke(e,d,"load")
    rounds = 3 if repack else 7 if leaf else 5
    if args.layout_matrix:
        # Every layout occupies every position once per block.
        rounds = len(engines) * (1 if repack else 3)
    if args.compare_layouts:
        rounds = len(engines) * (4 if args.adaptive_prefetch else 2)
    if args.prefixes or args.binary_values or args.borrow_leaf or args.mapped:
        rounds = 20
    for i in range(rounds):
        order = engines[i%len(engines):]+engines[:i%len(engines)]
        if args.compare_layouts and (i // len(engines)) % 2:
            order.reverse()
        for e in order:
            d = Path(root)/e
            extra = []
            if repack:
                d = d / str(i)
                d.mkdir()
                extra = invoke(e,d,"repack").strip().split(",")
            stats = evict(d)
            print(i,e,stats)
            results = invoke(e,d,"profile" if args.compare_layouts else "updated" if repack else "read").splitlines()
            if args.compare_layouts:
                if stats[-1]:
                    raise RuntimeError("file pages still resident")
                extra = results.pop(0).split(",")
                assert len(extra) == 2
            for phase,line in zip(["cold","repeat"],results,strict=True):
                w.writerow([e,i+1,phase,*stats,*line.split(","),*extra])
            f.flush()
