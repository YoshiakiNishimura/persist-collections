"""Summarize the concurrency_contract example's CSV on stdin."""
import csv
import sys
from collections import defaultdict
from math import ceil
from statistics import median

samples = defaultdict(list)
trials = defaultdict(dict)
for run, clients, hot, mode, elapsed, conflicts, latency in csv.reader(sys.stdin):
    key = int(clients), hot, int(mode)
    samples[key].append(int(latency)/1e6)
    trials[key][int(run)] = 128/float(elapsed), int(conflicts)
print("|Clients|Keys|Contract|Ops/s (median)|p50 ms|p95 ms|p99 ms|Retries / 1,024|")
print("|---:|---|---|---:|---:|---:|---:|---:|")
for n, hot in [(1, 'false'), (4, 'false'), (4, 'true')]:
    for mode, label in enumerate(['Owner', 'External', 'Internal', 'MVCC']):
        key = n, hot, mode
        times = sorted(samples[key])
        assert len(times) == 1024 and set(trials[key]) == set(range(8))
        rates, retries = zip(*trials[key].values())
        keys = 'shared' if hot == 'true' else 'partitioned' if n == 4 else 'sequential'
        print(f'|{n}|{keys}|{label}|{median(rates):.0f}|{median(times):.2f}|'
              f'{times[ceil(len(times)*.95)-1]:.2f}|{times[ceil(len(times)*.99)-1]:.2f}|{sum(retries)}|')
