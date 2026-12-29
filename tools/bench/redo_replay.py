"""Run separately from throughput. No attempt to evict host caches."""
import csv
import os
import subprocess
import sys
import tempfile

binary, output = sys.argv[1:3]
cycles = sys.argv[3:]==["--cycles"]
capacities = [128,256,512,1024]
with open(output,'w') as f:
    w=csv.writer(f,lineterminator='\n')
    if cycles:
        w.writerow(['run','position','capacity','elapsed_ns','drain_ns','index','group_ns'])
    else:
        w.writerow(['run','position','capacity','open_ns','pending_keys','pending_bytes','p50_ns','p99_ns'])
    for i in range(16):
        shift=i%len(capacities)
        order=capacities[shift:]+capacities[:shift]
        if (i//len(capacities))%2:
            order.reverse()
        for j,c in enumerate(order):
            with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as d:
                cmd=[binary,d,str(c)]
                if cycles:
                    log=subprocess.check_output(cmd+['cycles'],timeout=180,text=True).splitlines()
                    wall,drain=map(int,log[0].split(','))
                    times=list(map(int,log[1:]))
                    assert len(times)==64 and wall>=sum(times)+drain
                    for index,ns in enumerate(times):
                        w.writerow([i+1,j+1,c,wall,drain,index,ns])
                    f.flush()
                    continue
                run=subprocess.run(cmd+['exit'],timeout=180)
                if run.returncode!=42:
                    raise RuntimeError(run.returncode)
                values=subprocess.check_output(cmd+['verify'],timeout=180,text=True).strip().split(',')
                assert len(values)==5 and int(values[1])==c
                w.writerow([i+1,j+1,c,*values])
                f.flush()
