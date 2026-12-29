"""Eight paired rounds per warm range and edit density."""
import csv
import os
import subprocess
import sys
import tempfile

old,new,out = sys.argv[1:]
with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as tmp, open(out,"w") as f:
    subprocess.run([old,tmp,"build"],check=True)
    w = csv.writer(f,lineterminator="\n")
    w.writerow("round,width,stride,method,rows,total_ns,p50_ns,p99_ns".split(","))
    for i in range(8):
        for width in ([64,4096,65536] if i%2 else [65536,4096,64]):
            for stride in [0,64,1]:
                pair = [("map",old),("merge",new)]
                for label,binary in (pair if i%2 else pair[::-1]):
                    line = subprocess.check_output([binary,tmp,str(width),str(stride)],text=True)
                    w.writerow([i+1,width,stride,label,*line.strip().split(",")])
                    f.flush()
