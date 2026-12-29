"""Plot observed syscall counts separately from untraced timing measurements."""
import csv
from pathlib import Path
from statistics import median

path = Path("measurements/sync341.csv")
rows = list(csv.DictReader(path.open()))
assert len(rows) == 42
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="900" height="590">',
       '<rect width="100%" height="100%" fill="white"/>',
       '<g font-family="sans-serif" font-size="15" fill="#143553">',
       '<text x="18" y="27">Explicit sync calls per 256 updates · three traced runs · medians</text>',
       '<text x="18" y="55">Engine</text><text x="230" y="55">■ fsync</text>',
       '<text x="330" y="55" fill="#008875">■ fdatasync</text>']
y = 66
for keys in ("partition", "shared"):
    for engine in ("history", "grouped", "ordered-range", "sqlite-wal", "lmdb", "redb", "rocksdb"):
        group = [r for r in rows if r["keys"] == keys and r["engine"] == engine]
        assert [int(r["round"]) for r in group] == [1,2,3]
        assert all(int(r["msync"]) == int(r["sync_file_range"]) == 0 for r in group)
        fs, fd = ([int(r[k]) for r in group] for k in ("fsync", "fdatasync"))
        totals = [a+b for a,b in zip(fs,fd)]
        a,b = median(fs),median(fd)
        label = f"{keys} / {engine}"
        print(f"|{label}|{a}|{b}|{median(totals)} ({min(totals)}–{max(totals)})|")
        svg.extend([f'<text x="18" y="{y+16}">{label}</text>',
                    f'<rect x="230" y="{y}" width="{a}" height="20" fill="#143553"/>',
                    f'<rect x="{230+a}" y="{y}" width="{b}" height="20" fill="#008875"/>',
                    f'<text x="{240+a+b}" y="{y+16}">{median(totals)}</text>'])
        y += 32
    y += 10
svg.append('<text x="18" y="567">Excludes synchronous writes such as O_DSYNC. Calls do not measure device flushes.</text>')
path.with_suffix(".svg").write_text("\n".join(svg + ["</g></svg>"])+"\n")
