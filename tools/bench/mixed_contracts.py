"""Read mixed_contracts CSV on stdin and emit a Markdown matrix."""
from collections import defaultdict
import csv
from math import ceil
from statistics import median
import sys

mixes = {99:1600,100:16000} if "--read-heavy" in sys.argv else {0:160,50:160,90:160,100:160}
dist = defaultdict(list)
rates = defaultdict(dict)
conflicts = defaultdict(dict)
counts = defaultdict(int)
observed_reads = defaultdict(int)
for row in csv.reader(sys.stdin):
    run, clients, hot, reads, mode, seconds, retries, read, ns = row
    key = int(clients), int(hot), int(reads), int(mode)
    counts[key,int(run)] += 1
    observed_reads[key,int(run)] += read == 'true'
    rates[key][int(run)] = mixes[int(reads)] / float(seconds)
    conflicts[key][int(run)] = int(retries)
    dist[key].append(int(ns) / 1e6)
assert sum(map(len,dist.values())) == 4 * 3 * 3 * 4 * sum(mixes.values())
names = ['Owner','External','Internal','MVCC']
def pct(key,p):
    xs = sorted(dist[key])
    return xs[ceil(p*len(xs))-1]
print('|Clients|Shared %|Read %|Owner|External|Internal|MVCC|MVCC vs best other|Wins / 4|Retries|')
print('|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
detail = []
for n in [1,4,8]:
    for hot in [0,50,100]:
        for reads in mixes:
            keys = [(n,hot,reads,m) for m in range(4)]
            values = []
            for key in keys:
                v = rates[key]
                assert len(dist[key]) == 4*mixes[reads] and set(v) == set(range(4))
                for run in v:
                    assert counts[key,run] == mixes[reads]
                    assert observed_reads[key,run] * 100 == mixes[reads] * reads
                values.append(median(v.values()))
                detail.append(f'|{n}|{hot}|{reads}|{names[key[3]]}|{min(v.values()):.0f}–{max(v.values()):.0f}|'
                              f'{pct(key,.50):.3f}|{pct(key,.95):.3f}|{pct(key,.99):.3f}|')
            win = sum(rates[keys[3]][i] > max(rates[k][i] for k in keys[:3]) for i in range(4))
            ratio = values[3]/max(values[:3])
            line = '|'.join(f'{x:,.0f}' for x in values)
            print(f'|{n}|{hot}|{reads}|{line}|{ratio:.2f}×|{win}|{sum(conflicts[keys[3]].values())}|')
print('\n<details><summary>Throughput range and end-to-end latency</summary>\n')
print('|Clients|Shared %|Read %|Contract|Ops/s min–max|p50 ms|p95 ms|p99 ms|')
print('|---:|---:|---:|---|---:|---:|---:|---:|')
print(*detail,sep='\n')
print('\n</details>')
