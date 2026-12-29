"""AB/BA comparison of two checkpoint implementations at the same budget."""
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile

old,new,dest=sys.argv[1:]
env={k:v for k,v in os.environ.items() if not k.startswith('PC_')}
env.update(PC_INSERT_DETAIL='1',PC_REDO_KEYS='1024',PC_INSERT_COUNT='1024',PC_CHECKPOINT_BUFFER='65536')
with open(dest,'w') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow(['engine','run','elapsed_ns','drain_ns','open_ns','page_bytes',*[f'group_{i}_ns' for i in range(8)]])
    for i in range(32):
        plans=[('original',old),('positioned',new)]
        if i%2:
            plans.reverse()
        images=[]
        for plan,binary in plans:
            with tempfile.TemporaryDirectory(dir=env['TMPDIR']) as d:
                cmd=[binary,'redo',d,'128','insert']
                log=subprocess.check_output(cmd,env=env,text=True,timeout=180).splitlines()
                wall,drain,reopen=map(int,log[0].split(','))
                times=list(map(int,log[1:]))
                assert len(times)==8 and wall>=sum(times)+drain
                images.append((Path(d)/'base'/'pages.0').read_bytes())
                w.writerow([plan,i+1,wall,drain,reopen,len(images[-1]),*times])
                f.flush()
        assert images[0]==images[1]
