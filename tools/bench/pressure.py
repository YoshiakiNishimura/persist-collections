"""Linux user-service cgroup cap per probe, two checked passes in one process."""
import csv
import hashlib
import random
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from private_cache import evict

rust, native, output, mib, probes, cpu = sys.argv[1:7]
sort_batch = sys.argv[7:8] == ["--five-sort"]
five = sort_batch or sys.argv[7:8] == ["--five-batch"]
batch = (five or sys.argv[7:8] == ["--batch"]) and len(sys.argv) == 11
capacity = sys.argv[7:] == ["--five-capacity"]
calibrated = sys.argv[7:]==["--calibrated"]
if calibrated:
    from statistics import median
    with Path(__file__).with_name("measurements").joinpath("ram376-128.csv").open() as f:
        pilot = list(csv.DictReader(f))
    def costs(plan, limit):
        group = [r for r in pilot if r["plan"]==plan]
        times = [round(median(int(r["read_ns"])/int(r["count"]) for r in group
                              if r["warmed"]==w)) for w in "01"]
        setup = round(median(int(r["prefix_ns"]) for r in group if r["warmed"]=="1"))
        return ",".join(map(str,[limit,2*int(probes),*times,setup]))
ranges = sys.argv[7:]==["--reverse-range"]
bounded = ranges or sys.argv[7:]==["--bounded-prefix"]
prefix = bounded or calibrated or sys.argv[7:]==["--prefix"]
startup = prefix or sys.argv[7:]==["--startup"]
sampled = sys.argv[7:8]==["--sampled"] and len(sys.argv)==10
placement = sampled or sys.argv[7:]==["--placement"]
gaps = sys.argv[7:8]==["--gap-budget"] and len(sys.argv)==9
merged = sys.argv[7:8]==["--merged"] and len(sys.argv)==9
span_hints = merged or sys.argv[7:8]==["--span-hints"] and len(sys.argv)==9
spans = span_hints or gaps or sys.argv[7:8]==["--spans"] and len(sys.argv)==9
packing = spans or placement or sys.argv[7:]==["--packing"]
crossed = sys.argv[7:]==["--crossed"]
coverage = sys.argv[7:8]==["--coverage"] and len(sys.argv)==9
pipeline = sys.argv[7:8]==["--pipeline-trace"]
batch_trace = (pipeline or sys.argv[7:8]==["--batch-trace"]) and len(sys.argv)==9
orders = batch_trace or spans or coverage or sys.argv[7:8]==["--orders"] and len(sys.argv)==9
advice = orders or crossed or sys.argv[7:]==["--advice"]
sweep = advice or packing or sys.argv[7:]==["--preload-sweep"]
mapped_phase = sweep or startup or sys.argv[7:] in (["--warm-map"], ["--cold-map"])
warm = sweep or sys.argv[7:] in (["--warm-phase"], ["--warm-map"])
five_phase = mapped_phase or warm or sys.argv[7:]==["--five-phase"]
handoff = sys.argv[7:]==["--handoff"]
phase_change = handoff or five_phase or sys.argv[7:]==["--phase-cache"]
auto = phase_change or sys.argv[7:]==["--auto-cache"]
values = auto or sys.argv[7:]==["--value-cache"]
locality = values or sys.argv[7:]==["--locality"]
fresh = locality or capacity or batch or sys.argv[7:] == ["--fresh"]
if batch:
    width, window, period = sys.argv[8:]
    if "," in mib:
        raise ValueError("batch comparison requires one cap")
if sys.argv[7:] and not fresh:
    raise ValueError("unknown argument")
if fresh and not batch and not locality and "," not in mib:
    raise ValueError("fresh seeds supported only for capacity sweeps")


def keys(seed):
    result = set()
    for _ in range(int(probes)):
        seed = (seed * 6364136223846793005 + 1) % (1 << 64)
        result.add(seed >> 46)
    return result

# One cap compares engines. A list compares physical access strategies.
caps = [int(x) << 20 for x in mib.split(",")]
if len(set(caps)) != len(caps) or min(caps) <= 0:
    raise ValueError("expected distinct positive MiB caps")
page = str(os.sysconf("SC_PAGE_SIZE"))
plans = ["pread", "lmdb-random", "redb", "mapped", "sqlite", "rocksdb"]
budgets = {"bypass": ("bypass",0), "lru8": ("lru",8), "lru16": ("lru",16),
           "lru32": ("lru",32), "fifo32": ("fifo",32)}
if values:
    plans = ["pread","lru16","fifo32","bypass","lru8","lru32"]
if auto:
    windows = {"short":512,"medium":2048,"long":8192}
    budgets.update({name: ("bypass",32) for name in windows})
    plans = ["pread","short","fifo32","medium","bypass","long"]
if phase_change:
    periods = {"repeat16":16384, "repeat32":32768}
    windows = dict.fromkeys(["medium",*periods],2048)
    budgets.update({name: ("bypass",32) for name in windows})
    plans = ["pread","repeat16","fifo32","medium","bypass","repeat32"]
if five_phase:
    plans = ["pread","lmdb-random","mapped" if mapped_phase else "repeat32","redb","sqlite","rocksdb"]

if advice:
    plans = ["dense","lmdb-random","normal","redb","positioned","sqlite","no-branch","rocksdb"]
if orders:
    plans = ["dense","lmdb-random","redb","sqlite","rocksdb"]
if crossed:
    plans = ["dense","file-normal","normal","map-normal"]
if packing:
    plans = ["mapped","dense","budgeted"] if gaps else ["mapped","dense"]
if span_hints:
    plans = ["span","merged","capped"] if merged else ["dense","first","span"]
if batch_trace:
    plans = ["merged","planned","pipeline"] if pipeline else ["direct","ahead","merged","adaptive","planned"]
if placement:
    plans.append("auto-placement")
    if sampled:
        count, reserve = sys.argv[8:]
        line = subprocess.check_output(["taskset", "-c", cpu, rust, "pc", "-", "estimate",
                                        count, page, reserve], text=True)
        dense, padded, ns = map(int,line.split(","))
        estimates = {"dense":dense,"mapped":padded}
        sample_info = [count,reserve,dense,padded,ns]
        observed = {}
    else:
        with Path(__file__).with_name("measurements").joinpath("ram392.csv").open() as f:
            estimates = {r["plan"]:int(r["db_bytes"]) for r in csv.DictReader(f)}

if prefix:
    plans = ["pread","mapped"]
if handoff:
    plans = ["repeat32","trim","reserve","normal","both","reserveTrim"]
    periods = dict.fromkeys(plans,32768)
    windows = dict.fromkeys(plans,2048)
    budgets.update({name: ("bypass",32) for name in plans})

def uses_pc(plan):
    return batch_trace or span_hints or plan in budgets or plan in ("budgeted","direct","ahead","adaptive","pread","mapped","dense","auto-placement","normal","positioned","no-branch","file-normal","map-normal")

settings = dict(PC_LEAF_BYTES=page, PC_LEAF_BOUNDARY=page, PC_PREDICT="1",
                PC_RANDOM="1", PC_PAGE_PREFIX=page, PC_BINARY="1", PC_BORROW="1")
# Keep the shell in the cgroup until after engine exit to read counters.
wrapper = """
set -eu
cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
test "$(cat "$cg/memory.max")" = "$1"
test "$(cat "$cg/memory.swap.max")" = 0
if test "$2" != "-"; then
    find "$2" -type f -exec cat {} + >/dev/null
fi
shift 2
"$@"
cat "$cg/memory.peak"
awk '$1=="max" || $1=="oom_kill" {print $2}' "$cg/memory.events"
awk '$1=="file" {print $2}' "$cg/memory.stat"
"""


def command(plan, directory, mode, second=17, trace=None, allowance=None):
    engine = "pc" if uses_pc(plan) else plan
    exe = native if engine in ("lmdb-random", "rocksdb") else rust
    env = dict(PC_PROBES=probes, PC_SECOND_SEED=str(second))
    if values and plan in budgets:
        policy, data_mib = budgets[plan]
        env.update(PC_VALUE_CACHE=policy,PC_VALUE_ENTRIES=str(data_mib*1024))
    if auto and plan in windows:
        env.update(PC_LOCALITY_WINDOW=str(windows[plan]),PC_PAGE_SLOTS=str(caps[0]//int(page)))
    if phase_change:
        env["PC_PHASE"]="1"
        if plan in periods:
            env["PC_REPEAT"]=str(periods[plan])
    if handoff:
        env.update(PC_HANDOFF="1",PC_LIMIT=str(caps[0]))
        if plan in ("reserve","reserveTrim"):
            env["PC_RESERVE"]=str(3*caps[0]//4)
        if plan in ("trim","both","reserveTrim"):
            env["PC_TRIM"]="1"
        if plan in ("normal","both"):
            env["PC_BYPASS_NORMAL"]="1"
    if advice: env["PC_LIVE_ANON"]="1"
    if trace:
        env["PC_POINT_TRACE"]=str(trace)
    if batch:
        env["PC_BATCH_SIZE"] = width
    if engine == "pc":
        env.update(settings)
        if batch:
            env.update(PC_BATCH_PLAN=plan, PC_BATCH_SIZE=width, PC_HINT_WINDOW=window, PC_HINT_PERIOD=period)
        if batch_trace:
            env.update(PC_BATCH_TRACE="1", PC_BATCH_PLAN=plan, PC_BATCH_SIZE="32",
                       PC_HINT_WINDOW="8", PC_HINT_PERIOD="16")
        if spans: env["PC_SPANS"]="1"
        if plan == "budgeted" and mode == "load":
            # One eighth of the encoded leaf bytes, capped at 1/8 of RAM.
            env.update(PC_GAP_DIVISOR="8",PC_GAP_CAP=str(allowance//8))
        if span_hints: env["PC_SPAN_HINT"]=plan
        if span_hints or (advice and not spans) or plan == "dense":
            del env["PC_LEAF_BOUNDARY"]
        if plan == "auto-placement" and mode == "load":
            env.update(PC_LAYOUT_BUDGET=str(allowance),
                       PC_DENSE_ESTIMATE=str(estimates["dense"]),
                       PC_BOUNDARY_ESTIMATE=str(estimates["mapped"]))
        if plan in ("mapped","dense","auto-placement"):
            env["PC_MAPPING"] = "random"
        if advice and plan != "positioned":
            env["PC_MAPPING"] = "normal" if plan=="normal" else "random"
        if plan=="map-normal":
            env["PC_MAP_NORMAL"]="1"
        if plan=="file-normal":
            env["PC_FILE_NORMAL"]="1"
        if plan=="no-branch":
            env["PC_NO_BRANCH"]="1"
    return ["/usr/bin/env", *[f"{k}={v}" for k, v in env.items()],
            exe, engine, str(directory), mode]


def hot_traces(tmp, seed, count):
    # Exactly the same ranks and reuse distances under both key permutations.
    n = 1 << 18
    hot = n // 10
    rng = random.Random(seed)
    def ranks():
        return [rng.randrange(hot) if rng.randrange(10) else rng.randrange(hot,n)
                for _ in range(count)]
    first, second = ranks(), ranks()
    a, b = set(first), set(second)
    result = {}
    permutation = list(range(n))
    for layout in ("clustered", "scattered"):
        if layout=="scattered":
            random.Random(seed+1).shuffle(permutation)
        if phase_change:
            order = list(range(n))
            random.Random(seed+1).shuffle(order)
            split = count*7//8
            actual = [order[k] if (i<split)==(layout=="scattered") else k
                      for i,k in enumerate(first+second)]
            if ranges:
                actual = [n-1-k for k in actual]
            a,b=set(actual[:count]),set(actual[count:])
        path = Path(tmp) / (layout+".txt")
        payload = " ".join(str(permutation[k]) for k in first+second).encode()
        if phase_change:
            payload = " ".join(map(str,actual)).encode()
        path.write_bytes(payload)
        result[layout] = path, [seed,len(a),len(b),len(a&b),"","","",layout,
                                hashlib.sha256(payload).hexdigest(),
                                sum(k<hot for k in first),sum(k<hot for k in second)]
    return result


with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as tmp, open(output, "w") as out:
    w = csv.writer(out, lineterminator="\n")
    w.writerow("plan,round,pass,count,cap_bytes,db_bytes,resident_before,open_ns,open_io,read_ns,p50_ns,p99_ns,p999_ns,io_bytes,peak_bytes,max_events,oom_kill,file_after,second_seed,unique_first,unique_second,shared_keys,batch_size,window,period".split(",") + (["layout","trace_sha256","first_hot","second_hot"] if locality else []) + (["hits_both","misses_both","bypasses_both","evictions_both"] if values else []) + (["decisions"] if phase_change else []) + (["anon_kib"] if handoff or advice else []) + (["preloaded_bytes"] if warm else []) + (["warmed","warmup_ns","process_ns","total_ns"] if startup else []) + (["prefix_bytes","prefix_ns"] if prefix else []) + (["calibration"] if calibrated else []) + (["sample_rows","reserve_bytes","dense_estimate","boundary_estimate","estimate_ns"] if sampled else []) + (["order","pivot","pages","missing","low_missing","prepare_ns","residency_ns","wall_ns"] if orders else []) + (["observed","crossings","minor_faults","major_faults"] if spans else []) + (["accepted"] if span_hints else []) + (["advised_batches","planned_pages","issued","accepted"] if batch_trace else []))
    paths = {}
    if locality:
        if not sweep and len(caps)!=1:
            raise ValueError("locality requires one cap")
        variants = ["clustered","scattered"]
        schedule = [[(p, caps[0], layout) for p in plans[i%len(plans):]+plans[:i%len(plans)]
                     for layout in (variants if i%2==0 else variants[::-1])]
                    for i in range(12 if crossed else 6 if orders or prefix or packing else len(plans))]
        if sweep:
            # Cycle the first cap and reverse order for each second layout.
            schedule = [[(p, limit, layout)
                         for p, _, layout in trial
                         for limit in (caps[i%len(caps):]+caps[:i%len(caps)])[::1 if layout=="clustered" else -1]]
                        for i, trial in enumerate(schedule)]
    elif capacity:
        if len(caps)!=2:
            raise ValueError("paired capacity comparison requires two caps")
        schedule = [[(p, cap) for p in plans[i:]+plans[:i]
                     for cap in (caps if i%2==0 else caps[::-1])]
                    for i in range(len(plans))]
    elif five:
        arms = ["direct", "lmdb-random", "ahead", "sqlite", "adaptive", "redb", "rocksdb"]
        schedule = [[(p, caps[0]) for p in arms[i:] + arms[:i]] for i in range(len(arms))]
    elif batch:
        from itertools import permutations
        schedule = [[(p, caps[0]) for p in order]
                    for order in permutations(["direct", "ahead", "adaptive"])]
    elif len(caps) == 1:
        schedule = [[(p, caps[0]) for p in plans[i:] + plans[:i]] for i in range(len(plans))]
    else:
        schedule = [[(p, cap) for cap in caps[i:] + caps[:i]
                     for p in (["mapped", "pread"] if i % 2 else ["pread", "mapped"])]
                    for i in range(len(caps))]
    for i, trial in enumerate(schedule):
        # Pair both access methods and every cap on the same deterministic trace.
        second = (17 + (i+1)*0x9E3779B97F4A7C15) % (1 << 64) if fresh else 17
        if phase_change: second ^= 0x368
        if orders: second ^= 0x455 if pipeline else 0x454 if batch_trace else 0x453 if merged else 0x452 if span_hints else 0x451 if gaps else 0x450 if spans else 0x449 if coverage else 0x400
        if crossed: second ^= 0x398
        if placement: second ^= 0x394 if sampled else 0x393
        if calibrated: second ^= 0x377
        first_keys, second_keys = keys(17), keys(second)
        summary = [second, len(first_keys), len(second_keys), len(first_keys & second_keys)]
        traces = hot_traces(tmp, second, int(probes)) if locality else {}
        if orders:
            modes = ("forward","rotate") if i%2==0 else ("rotate","forward")
            if spans or batch_trace:
                modes = ("cold","forward") if i%2==0 else ("forward","cold")
            if coverage:
                from itertools import permutations
                modes = list(permutations(("cold", "prefix", "forward")))[i]
            trial = [(*arm, mode) for arm in trial for mode in modes]
        if bounded:
            from itertools import permutations
            order = list(permutations((0,1,2)))[i]
            trial = [(*arm, flag) for arm in trial for flag in order]
        elif startup:
            trial = [(*arm, flag) for arm in trial for flag in ((0,1) if i%2==0 else (1,0))]
        if sort_batch:
            trial = [(p, cap, flag) for p, cap in trial for flag in ((0,1) if i%2==0 else (1,0))]
        for plan, limit, *variant in trial:
            sort_flag = variant.pop() if sort_batch else 0
            trace, details = traces[variant[0]] if variant else (None,summary+([width,window,period] if batch else ["","",""]))
            name = "dense" if span_hints else "pread" if uses_pc(plan) and not packing else plan
            if plan == "auto-placement":
                name += str(limit)
            if name not in paths:
                paths[name] = Path(tmp) / name
                paths[name].mkdir()
                subprocess.run(command(plan, paths[name], "load", allowance=limit), check=True, timeout=600)
            d = paths[name]
            size, pages, before, left = evict(d)
            if placement:
                expected = plan
                if plan == "auto-placement":
                    expected = "mapped" if estimates["mapped"] <= limit else "dense"
                if sampled:
                    if size != observed.setdefault(expected,size):
                        raise RuntimeError((plan,size,expected,observed))
                elif size != estimates[expected]:
                    raise RuntimeError((plan, size, expected, estimates))
            if left:
                raise RuntimeError((plan, left, pages))
            print(i, plan, limit, *variant, flush=True)
            cmd = ["systemd-run", "--user", "--quiet", "--pipe", "--wait",
                   "-p", f"MemoryMax={limit}", "-p", "MemorySwapMax=0",
                   "bash", "-c", wrapper, "probe", str(limit), str(d) if warm and not orders else "-", "taskset", "-c", cpu,
                   *command(plan, d, "profile", second, trace)]
            if sort_flag:
                cmd.insert(cmd.index("/usr/bin/env")+1, "PC_SORT_KEYS=1")
            if startup:
                if prefix and variant[1]:
                    if ranges and variant[1]==1:
                        cmd.insert(cmd.index(rust), "PC_WARM_TAIL=1")
                    if ranges or (bounded and variant[1]==2):
                        cmd.insert(cmd.index(rust), "PC_WARM_LIMIT="+str(limit//4))
                    if calibrated:
                        cmd.insert(cmd.index(rust), "PC_WARM_COSTS="+costs(plan,limit))
                    cmd.insert(cmd.index(rust), "PC_WARM_SCRATCH="+str(os.statvfs(d).f_bsize*32))
                start_at = cmd.index("/usr/bin/env")
                cmd[start_at:start_at] = [sys.executable, "-B", str(Path(__file__).resolve().with_name("timed_probe.py")),
                                          str(d) if variant[1] and not prefix else "-"]
            if orders:
                pos = cmd.index("/usr/bin/env")
                cmd[pos:pos] = [sys.argv[8], str(d), variant[1]]
            lines = subprocess.check_output(cmd, text=True, timeout=600).splitlines()
            if orders:
                if batch_trace:
                    counters_batch = list(map(int,lines.pop(4).split(",")))
                    if len(counters_batch)!=4 or counters_batch[3]>counters_batch[2]:
                        raise RuntimeError(counters_batch)
                    details[4:7] = [32,8,16]
                if spans:
                    observations = list(map(int,lines.pop(4).split(",")))
                    if span_hints:
                        accepted = int(lines.pop(4))
                        if not 0 <= accepted <= 2*int(probes):
                            raise RuntimeError(accepted)
                        observations.append(accepted)
                    if observations[0]!=2*int(probes) or (plan=="mapped" and observations[1]):
                        raise RuntimeError(observations)
                touched, *metrics = map(int, lines.pop(4).split(","))
                expected_bytes = {"cold": 0, "prefix": metrics[0]}.get(variant[1], size)
                if touched != expected_bytes or len(metrics)!=7 or metrics[1]!=pages:
                    raise RuntimeError((size, touched, pages, metrics))
            if startup:
                read_size, read_time = (map(int,lines.pop(0).split(",")) if prefix and variant[1] else (0,0))
                touched, warm_ns, process_ns, total_ns = map(int,lines.pop(3).split(","))
                if touched != (0 if prefix else size*variant[1]) or warm_ns+process_ns != total_ns or (not bounded and int(lines[4])):
                    raise RuntimeError("invalid timing or memory pressure")
            if values:
                counters = lines.pop(3).split(",") if plan in budgets else ["","","",""]
                if plan in budgets and sum(map(int,counters[:3])) != 2*int(probes):
                    raise RuntimeError(counters)
                details = details + counters
                if phase_change:
                    details += [lines.pop(3) if plan in budgets else ""]
            if startup: details += [variant[1],warm_ns,process_ns,total_ns]
            if prefix: details += [read_size,read_time]
            if calibrated: details += [costs(plan,limit)]
            if handoff or advice: details += [lines.pop(3)]
            if warm:
                if not sweep and (int(lines[4]) or int(lines[3]) >= limit):
                    raise RuntimeError("insufficient headroom for full-file warmup")
                details += [touched if orders else size]
            if orders: details += [variant[1], *metrics]
            if batch_trace: details += counters_batch
            if spans: details += observations
            if sampled: details += sample_info
            if len(lines) != 7 or lines[5] != "0":
                raise RuntimeError(lines)
            for phase in (1, 2):
                w.writerow([plan+"-sorted" if sort_flag else plan, i+1, phase, probes, limit, size, left,
                            *lines[0].split(","), *lines[phase].split(","), *lines[3:], *details])
            out.flush()
