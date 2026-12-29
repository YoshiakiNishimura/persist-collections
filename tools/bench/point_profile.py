"""Export portable measured baselines from cold.py --compare-mapped runs."""
import csv
import json
import sys
from pathlib import Path
from statistics import median

src = Path(sys.argv[1])
host = json.loads(Path(str(src)+".host.json").read_text())
with src.open() as f:
    rows = list(csv.DictReader(f))
plans = sorted({r['engine'] for r in rows})
assert set(plans) == {'binary','pread','random-map','normal-map','sqlite','redb','rocksdb','lmdb','lmdb-random'}
samples = []
for phase in ['cold','repeat']:
    for plan in plans:
        runs = [r for r in rows if r['engine']==plan and r['pass']==phase]
        assert sorted(int(r['run']) for r in runs)==list(range(1,19))
        assert all(int(r['after'])==0 for r in runs)
        def mid(k):
            return median(int(r[k]) for r in runs)
        samples.append(dict(phase=phase, plan=plan, trials=len(runs),
                            lookup_ns=mid('total_ns')/2048, p99_ns=mid('p99_ns'),
                            process_read_bytes_per_lookup=mid('read_bytes')/2048,
                            open_ns=mid('open_ns'), logical_file_bytes=mid('bytes')))
out = dict(schema='persist-collections/point-profile/v1',
           workload=dict(keys=262144, key_type='u64', value_bytes=1024, clients=1,
                         generator='lcg64-high18',seed=17,multiplier=6364136223846793005,
                         increment=1, lookups_per_pass=2048, passes=['cold','repeat']),
           host=host, source=src.name, medians=samples,
           limits=['open excluded','guest file cache eviction only',
                   'process read_bytes is not physical SSD traffic',
                   'wall time is not CPU demand','no GPU or memory bandwidth measurement'])
src.with_suffix('.profile.json').write_text(json.dumps(out,indent=2)+'\n')
