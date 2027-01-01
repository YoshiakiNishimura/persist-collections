# 性能改善の記録

この記録が挙げる計測・作図スクリプトは Python で書かれていましたが、すべて Rust に移しました。数値、CSV、図はそのまま残しています。現在の計測と作図は `lab` コマンド（`cargo run --release --bin lab -- runs` と `-- charts` で一覧、使い方は [README](README.md)）で行います。本文に出てくる `.py` のファイル名は当時の手順の記録で、ファイルはコミット `d0c77d9` に残っており、本文のリンクはその時点のファイルを指します。手元では `git show d0c77d9:tools/bench/<ファイル名>` で取り出せます。

RocksDB と LMDB を呼ぶ計測プログラムも C++ から Rust に移しました（`src/bin/*_native`、使い方は [README](README.md#rocksdb-and-lmdb)）。この記録の RocksDB・LMDB の数値はすべて C++ 版で測ったものです。本文に出てくる `.cc`・`.hpp`・`queue_native.rs` と g++ のコマンドは当時の手順の記録で、ファイルはコミット `12b3f3d` に残っています（`git show 12b3f3d:tools/bench/<ファイル名>`）。移行前後の差は README の「Differences from the earlier C++ programs」にまとめています。

同じデータと操作で設定を一つずつ変え、効果とばらつきを記録します。負荷の違う試験の改善率は合算しません。

| 対象 | 変更 | 比較の基準 | 変更後 | 時間の短縮 |
|---|---|---:|---:|---:|
| B+木の1万件検索 | キャッシュ対象を上位4階層に限定 | 23.348 ms | 18.662 ms | 20.1% |
| WALの256件挿入 | 16件ずつローカル同期を共有 | 2,467.332 ms | 142.471 ms | 94.2% |
| MVCC・異なるキー | 確定時の読み取りを再利用 | 173.218 ms | 132.822 ms | 23.3% |
| MVCC・同じキー | 同上 | 78.775 ms | 45.579 ms | 42.1% |
| 1,600万件の範囲検索 | 16 KiBの先読み | 138.55 ms | 128.75 ms | 7.1% |

## 1,000万件のB+木でキャッシュする階層を変える

![7組中6組で上位4階層が高速。6組目は逆に30.8%遅い](measurements/cache-depth.svg)

上段は所要時間の中央値、下段は同じ軸で並べた各組の実測です。青の丸は全分岐階層、緑の四角は上位4階層です。右端は各組の時間の変化率です。7組中6組で短縮しました。6組目は遅くなり、測定範囲には重なりがあります。

| 1セッション | 全分岐階層 | 上位4階層 |
|---|---:|---:|
| 1万件検索の最小〜最大 | 19.393〜28.710 ms | 16.090〜27.589 ms |
| ヒット / 全6万ページ参照 | 34,486 | 37,395 |
| FIFOからの追い出し | 11,419 | 0 |
| 終了時の保持ページ数 | 4,096 | 2,606 |
| 保持ページの符号化サイズ | 556,100 B | 353,198 B |

この木では根から葉まで6階層をたどります。上位4階層だけなら今回の上限に収まり、再利用する分岐ページを保持できました。符号化サイズにはRustの管理領域やOSキャッシュを含みません。階層数やアクセス分布で結果は変わります。既定の `get` は従来通りです。

### 測定条件と再現

[実装 0f525db](https://github.com/YoshiakiNishimura/persist-collections/commit/0f525db) · [生データ](measurements/cache-depth.csv) · [比較試験の詳細](README.md)

WSLのLinux領域、Releaseビルド。各回別プロセスで昇順の整数キーと整数値を一括登録し、7,919刻みで1万件を検索。セッション作成を含み、登録と更新の時間は除外しました。分岐キャッシュの上限は両方4,096ページ、4 MiB。実行順を交互に変えました。単一マシンでの試験です。

```sh
cd tools/bench
cargo build --release --locked
for i in 1 2 3 4 5 6 7; do
  if [ $((i % 2)) = 1 ]; then set -- pc-fast pc-top4; else set -- pc-top4 pc-fast; fi
  for mode do "${CARGO_TARGET_DIR:-target}/release/persist-bench" "$mode" 10000000; done
done
python3 plot_pairs.py measurements/cache-depth.csv get_10k_ms pc-fast pc-top4 '10M rows / 10K point reads' ms
```

計測は標準出力に時間、標準エラーにキャッシュ統計を出します。最後のコマンドは保存済みCSVから図を再生成します。

## WALの同期を16件で共有する

![256件の総所要時間は7組すべてで短縮](measurements/wal-group.svg)

[実装 8f0f923](https://github.com/YoshiakiNishimura/persist-collections/commit/8f0f923) · [生データ](measurements/wal-group.csv)

WSLのLinux領域で `IndexedWal<Json>` と `Rebuild` を使用。1件書いて初期化後、同じ7バイトの値を256件追加し、再オープン後に採番を確認しました。初期化と再オープンは時間に含めていません。7組の実行順は交互です。

| 指標 | 1件ずつ | 16件ずつ |
|---|---:|---:|
| 総時間の最小〜最大（ms） | 2,033〜2,689 | 125〜256 |
| 中央処理量（件/秒） | 103.8 | 1,796.9 |
| 呼び出し時間の中央値の中央値（ms） | 8.735 | 9.056 |

**まとめて渡せる場合の処理量**が約17倍になりました。1件だけ届いたときの応答短縮は示していません。呼び出し側が要求を集める待ち時間も測定外です。

`db.insert_group(["red".to_owned(), "blue".to_owned()])?` は入力順にIDを返します。ヘッダー込み16 MiBまでの独立したフレームを一緒に同期します。グループ全体の原子性や他ノードの確定は保証しません。書き込み中に失敗したら再オープンして結果を照合し、重複挿入を避けてください。

リポジトリのルートで以下を実行します。

```sh
for i in 1 2 3 4 5 6 7; do
  if [ $((i % 2)) = 1 ]; then set -- 1 16; else set -- 16 1; fi
  for width do
    GROUP_SIZE=$width cargo test --release --locked --all-features --test index_recovery local_group_latency -- --ignored --nocapture
  done
done
cd tools/bench
python3 plot_pairs.py measurements/wal-group.csv total_ms wal-1 wal-16 '256 WAL inserts / local durability' ms
```

## 4スレッドが同じ世代から更新を試みる場合

[変更 32c4e7a](https://github.com/YoshiakiNishimura/persist-collections/commit/32c4e7a) では、KeyRange の検証で最新世代のファイルをキーごとに開く処理を省きました。排他ロックを保持したまま、最新世代専用の読み取りセッションを使います。開始時のキャッシュとは分離し、検証中は最大でもう1セッション分のキャッシュを使います。

| 48回の試行 | 確定 / 競合 | 確定件数/秒の中央値（最小〜最大） | commit時間の下側中央値の中央値 |
|---|---:|---:|---:|
| 異なるキー・従来 | 48 / 0 | 277 (173〜291) | 8.54 ms |
| 異なるキー・変更後 | 48 / 0 | 361 (285〜414) | 5.86 ms |
| 同じキー・従来 | 12 / 36 | 152 (114〜173) | 4.30 ms |
| 同じキー・変更後 | 12 / 36 | 263 (250〜289) | 2.81 ms |

![異なるキーでの総時間を23.3%短縮](measurements/mvcc-disjoint.svg)
![同じキーでの総時間を42.1%短縮](measurements/mvcc-shared.svg)

[異なるキーの実測](measurements/mvcc-disjoint.csv) · [同じキーの実測](measurements/mvcc-shared.csv)

WSLのLinux領域、Postcard、8,192件。4つの独立したハンドルを同期し、各スレッドが256キーを読み、別の1キーを読み取って1加算します。全員が読み終えてから確定を試み、12周後に最終値を検査します。分岐キャッシュは各128ページ・64 KiBまで。総時間にはスレッド起動、読み取り、同期待ち、競合終了も含めました。再試行はありません。競合側は書き込み回数が少ないため、同じ負荷の変更前後だけを比較してください。公開は引き続き直列です。

再現時は 6b869a6 と 32c4e7a のそれぞれに 32c4e7a の `tests/history_latency.rs` を置き、下記を実行します。ビルド後に実行順を交互に入れ替えて7組測定しました。

```sh
cargo test --release --locked --test history_latency contended_key_range -- --ignored --nocapture
```

## 32 MiBのアドレス空間で146 MiBのデータを範囲検索

![64区間の合計時間は10組中7組で先読みが短縮](measurements/range-io.svg)

[実装 1fa4b04](https://github.com/YoshiakiNishimura/persist-collections/commit/1fa4b04) · [生データ](measurements/range-io.csv)

`ReadSession::range_with_read_ahead` は連続した葉ページを検出すると16 KiBずつ読みます。離れた分岐ページは個別に読み、各ページを使用時に検証します。既定の `range` は変更していません。

| 64区間の集計 | 通常 | 先読み |
|---|---:|---:|
| 合計時間の中央値（最小〜最大、ms） | 138.55（115〜160） | 128.75（111〜205） |
| 処理量の中央値（万件/秒） | 757 | 815 |
| 各回の区間別p95の中央値（ms） | 2.94 | 2.74 |
| 最も遅い回の区間別p95（ms） | 4.35 | 6.97 |

先読みが速かったのは10組中7組です。最も遅い回は悪化しているため、断片化したデータや応答時間の上限を重視する用途では個別に比較してください。返却する行はメモリに載るため、広い範囲は分割してください。

WSL上のLinux領域に整数キーと値を1,600万件昇順で登録し、各プロセスで64か所から16,384件ずつ読みました。合計時間は全行の検算を含み、区間時間は検索だけです。各組で実行順を交互に変え、読み取りプロセスの仮想アドレス空間を32 MiBに制限しました。作成時には制限していません。試験ファイルに限り毎回OSにキャッシュ破棄を依頼しました。OSやホストのキャッシュ容量は制限しておらず、物理ディスクから毎回読み込んだ保証はありません。

```sh
cd tools/bench
cargo build --locked --release --example range_io
python3 range_io.py "${CARGO_TARGET_DIR:-target}/release/examples/range_io" > measurements/range-io.csv
python3 plot_pairs.py measurements/range-io.csv total_ms direct window '16M rows / 64 range scans / 32 MiB address limit' ms
```

## GCの削除数を抑えても待ち時間は改善しなかった

[実装 f4c535c](https://github.com/YoshiakiNishimura/persist-collections/commit/f4c535c) の `collect_history_paced` は回収対象の4分の1を切り上げ、指定上限まで削除します。次回以降の再走査と同期が必要です。**今回の負荷で遅延を優先するなら従来の一括回収を推奨します。** 既定動作は変更していません。

| 1回の流入と方式 | GC時間のp95 | 最大時間 | GC累計 | 直後の最大残数 |
|---|---:|---:|---:|---:|
| 96・一括 | 1.73 ms | 3.80 ms | 49.7 ms | 0 |
| 96・上限16の比例回収 | 3.18 ms | 7.16 ms | 306.3 ms | 80 |
| 512・一括 | 1.51 ms | 5.39 ms | 72.4 ms | 0 |
| 512・上限64の比例回収 | 2.22 ms | 8.00 ms | 384.5 ms | 448 |
| 512・一括（別試行） | 1.87 ms | 7.25 ms | 76.5 ms | 0 |
| 512・固定上限128 | 2.61 ms | 7.19 ms | 148.3 ms | 384 |

![96ファイルの最大時間は比例回収で悪化](measurements/gc-96.svg)
![512ファイルの最大時間は比例回収で悪化](measurements/gc-512.svg)
![固定上限でも最大時間には大きなばらつきがある](measurements/gc-fixed.svg)

生データ [96件](measurements/gc-96.csv)・[512件](measurements/gc-512.csv)・[固定上限](measurements/gc-fixed.csv)。図は各プロセスの最大GC時間（µs）です。表は各指標の7組の中央値です。

WSLのLinux領域で実読者を保持し、512バイトの放棄された一時ファイルを12回に分けて投入しました。各投入後に96件では16回、512件では24回、世代境界方式でGCを実行し、次の投入までの全件回収と最後の読者の競合を確認しました。書き込みと同時の長時間運用を再現する試験ではありません。下記の設定で実行順を交互に変えて比較しました。固定上限の比較では512件で `GC_MODE=fixed` を使います。

```sh
GC_BURST=96 GC_MODE=eager cargo test --release --locked --all-features --test durable_sessions burst_gc_latency -- --ignored --nocapture
GC_BURST=96 GC_MODE=paced cargo test --release --locked --all-features --test durable_sessions burst_gc_latency -- --ignored --nocapture
```

## 書き込みと競合したGCを見送る場合

[変更 30eb397](https://github.com/YoshiakiNishimura/persist-collections/commit/30eb397) の `try_collect_history_with` は手動GCでもアンカー取得を待たず、競合時に `Ok(None)` を返します。自動GCは以前から競合時に待機時間を延ばしています。

![3回見送り後に待つ方式の書き込みp95は0.4%増加](measurements/gc-bounded.svg)

| 方式 | 確定件数/秒 | 書き込みp50 | p95 | p99 | 最大 | 終了時に回収した件数 |
|---|---:|---:|---:|---:|---:|---:|
| 毎回待つ | 214.4 | 4.43 ms | 6.23 ms | 8.13 ms | 9.15 ms | 2 |
| 3回連続で見送ったら次回は待つ | 222.0 | 4.33 ms | 6.25 ms | 9.03 ms | 9.73 ms | 3 |

[7組の生データ](measurements/gc-bounded.csv)。各列は7回の中央値です。処理量は最後の一括回収込みで3.5%増えましたが、p95はほぼ同じでp99は悪化しました。前者のp95は5.61〜6.85 ms、後者は5.56〜7.03 msです。

[見送り回数に上限を設けない別試験](measurements/gc-try.csv)では、毎回待つ場合・競合時は常に見送る場合・並行GCなしの場合の処理量はそれぞれ217.8、210.9、215.4件/秒でした。常に見送ると全7回で32回のGC要求すべてが競合し、128件が終了時まで残りました。3回の上限は試験側で設定しています。ロック取得までの時間は保証できません。

WSLのLinux領域で1スレッドがVersionHistoryで128回書き込みます。4回に1回、確定直前に別スレッドへ通知し、200 µs待って回収を試みます。各回で合計128件の履歴回収を検査します。前後の実行順を入れ替えて測りました。これは競合を意図した短期試験です。

```sh
for mode in blocking bounded try off; do
  GC_MODE=$mode cargo test --release --locked --all-features --test durable_sessions foreground_gc_latency -- --ignored --nocapture
done
```

## B+木の分岐数を16・32・64で比較

![分岐数32の検索時間が100万件と1,000万件で最短。初期登録は64が最短](measurements/fanout.svg)

各パネルは別の時間軸です。棒は6回の中央値、細線は最小〜最大を示します。単位はミリ秒です。

| 行数 | 分岐数 | 昇順一括登録 | 1万件検索 | 1万件一括更新 |
|---|---:|---:|---:|---:|
| 100万 | 16 | 98.78 | 11.34 | 35.19 |
| 100万 | 32 | 69.62 | 10.01 | 32.36 |
| 100万 | 64 | 58.67 | 10.70 | 37.79 |
| 1,000万 | 16 | 918.46 | 21.79 | 60.83 |
| 1,000万 | 32 | 652.99 | 19.94 | 59.30 |
| 1,000万 | 64 | 522.16 | 22.27 | 53.57 |

**検索は32分岐が最短**で、16分岐から100万件で11.8%、1,000万件で8.5%短縮しました。1,000万件の検索時間は16分岐で19.17〜31.21 ms、32分岐で18.63〜21.26 msと重なります。64分岐では1件あたりの参照が6ページから4ページに減りましたが、検索時間は2.2%増えました。ページあたりの読み込み量やデコード費用は個別に測定していないため、原因は未確定です。

[計測元 5465b40](https://github.com/YoshiakiNishimura/persist-collections/commit/5465b40) · [全36試行](measurements/fanout.csv) · [同じ順のキャッシュ統計](measurements/fanout-cache.txt) · [再現スクリプト](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/fanout.sh)

WSLのLinux領域で3通りのReleaseビルドを用意し、実行順の全6通りを各行数で試しました。各回は新規ストアです。整数キーと整数値、Postcard、7,919刻みの検索、全分岐階層で最大4,096ページ・4 MiBという条件です。内部ノードの最大子数と葉の最大行数を一緒に変えました。再オープン後に更新内容を検査します。

**実験用ビルド限定**です。32・64のファイルは16の読み取り制約を超え得るため既存ストアに使えません。製品版は16のままです。Leanでは分割後の順序保存と容量を一般の正の幅で証明し、抽出した製品版の分割位置と接続しました。実験版全体の検証は含みません。

```sh
bash tools/bench/fanout.sh > tools/bench/measurements/fanout.csv 2> /tmp/fanout-build.log
grep '^pc-fast ' /tmp/fanout-build.log > tools/bench/measurements/fanout-cache.txt
python3 tools/bench/plot_fanout.py
```

## 8クライアントによる単件WAL挿入

![128件の合計時間はMutex経由の1,101 msからキュー経由の232 msに短縮](measurements/wal-queue.svg)

[実装 23015d6](https://github.com/YoshiakiNishimura/persist-collections/commit/23015d6) · [7組の生データ](measurements/wal-queue.csv)

8スレッドがそれぞれ16回、前の応答を待ってから1件ずつ挿入しました。比較対象は同じ `IndexedWal<Json>` をMutexで共有する方法です。新方式では専用スレッドがキューに届いている要求を受信順にまとめ、ローカル同期後に個別に応答します。全試行で再オープン後に128件のIDと値を応答と照合しました。

| 7回の中央値 | Mutex | キュー |
|---|---:|---:|
| 確定件数/秒（最小〜最大） | 116（113〜122） | 551（491〜599） |
| 1要求のp50 | 8.49 ms | 14.79 ms |
| 1要求のp95 | 264.09 ms | 21.33 ms |
| 最大応答時間 | 886.17 ms | 22.95 ms |

処理量は4.7倍になり、長い待ち時間が減りました。一方、**中央値の要求は遅くなりました**。競合のない単独クライアントに同じ効果は期待できません。キュー容量8、索引はRebuild、WSLのLinux領域で実行順を交互に変更しました。合計時間にはスレッド起動と終了を含め、初期化と再オープンは除外しました。

```sh
for mode in mutex queued; do
  WAL_MODE=$mode cargo test --release --locked --all-features --test wal_queue concurrent_wal_latency -- --ignored --nocapture
done
```

### 162　MVCC の範囲と点の重複検証

[変更 24f7c4b](https://github.com/YoshiakiNishimura/persist-collections/commit/24f7c4b)。KeyRange で完全な両端込み範囲が一つある場合、その範囲内の点は範囲比較で検証する。複数範囲は従来通り。Lean の covered_valid は読み取り成功時に対象キー集合が範囲と点の和であるという条件で Valid との同値を示す。Rust の I/O エラー順序は証明対象外。範囲の読み取り失敗は範囲外の点の競合より優先する。

WSL ローカル release、MVCC_OVERLAP=1 で history_latency の contended_key_range を新旧交互に各7回。8192件、4スレッド×12回、0〜255 の範囲と同じ256点を読み範囲外の1点を更新。総時間は読み取りと待機込み。以下は中央値（最小〜最大）、確定数/秒、commit 呼び出しの下側中央値の7回の中央値。

|負荷|変更前 ms|変更後 ms|確定/秒|commit µs|
|---|---|---|---|---|
|同一キー 12確定36競合|44.22 (39.44〜55.77)|40.47 (32.77〜45.46)|271→296|2684→2564|
|別キー 48確定|121.17 (117.29〜152.38)|131.57 (106.91〜139.22)|396→365|5716→6141|

同一キーは8.5%短縮、別キーは8.6%悪化。別キーの最悪値も13.39→24.18 ms。区間は重なり、一般的な高速化は確認できない。再試行やネットワーク複製は含まない。

![同一キー](measurements/overlap-shared.svg)
![別キー](measurements/overlap-disjoint.svg)

[同一キー CSV](measurements/overlap-shared.csv) · [別キー CSV](measurements/overlap-disjoint.csv)

### 163　B+木の範囲検索を1行ずつ処理

[変更 14a635d](https://github.com/YoshiakiNishimura/persist-collections/commit/14a635d)。同一 release バイナリで従来の range_with_read_ahead と新しい try_visit_range を比較。両方とも同じ版を固定し、16 KiB 先読み、ページキャッシュ無効。WSL の Linux 領域で1,600万件（153,266,948 bytes）から524,288件×8区間を読み、全キーと値を検算。7組で順序を交互に変更。各読取プロセスは仮想アドレス空間32 MiB。試験ファイルのキャッシュ破棄を毎回OSに依頼したが、物理ディスクからの読み込みは保証しない。

|指標（中央値）|Vec に収集|逐次処理|
|---|---:|---:|
|ピーク RSS KiB（最小〜最大）|10,672（10,664〜10,816）|2,480（2,188〜2,536）|
|検算込み総時間 ms（最小〜最大）|102.49（91.25〜121.90）|86.55（76.73〜108.79）|
|百万行/秒|40.92|48.46|
|区間の下側中央値 ms|12.04|10.27|

ピークRSSは76.8%減、総時間は15.6%短縮。追加の単発試験では400万件（キーと値だけで64 MB）×8区間を逐次処理できた。区間が重なるため速度比較から除外した。

```csv
engine,ranges,total_ms,rows_per_second,lower_median_us,max_us,file_bytes,peak_kib
large,8,386.008,82899934.8,47197,53000,153266948,2480
```

再現は156節のビルド後に python3 range_io.py に同じ実行ファイルを渡し、末尾に --stream を追加する。Linux の /usr/bin/time を使用。

![ピークRSS](measurements/visitor-peak_kib.svg)
![総時間](measurements/visitor-total_ms.svg)
[7組の生データ](measurements/visitor.csv)

コールバック自身が保持するメモリは利用側次第。エラーまでに処理した行の副作用は残るので、再試行時の重複に注意。Lean の RangeVisit で順序・範囲・エラー伝播の既存証明を再検証した。Rust の任意のクロージャや先読み実装全体を抽出した証明は含まない。

### 164　GCで不要になった履歴保護ファイルの分割削除

[変更 5b03f8d](https://github.com/YoshiakiNishimura/persist-collections/commit/5b03f8d)。collect_history_paced は履歴と作業ファイルの枠に加え、未使用の pin にも独立した max_files 枠を設けた。合計は最大2倍。どちらかが他方の予算を使い切らない。毎回全件をロック検査し、保留した pin も次回再判定する。Lean の paced_cleanup は同一世代のロック状態が走査中に矛盾しない条件で、選んだ件数の上限、使用中の世代の除外、保護境界の一致を確認した。

WSL Linux 領域の release で abandoned_pins を実行。未使用の合成 pin 1,024個のみ、履歴なし、競合なし。従来と同じ全削除（KeepRecent 0）と128個ずつの分割削除を同じバイナリで7組、順番を交互に比較。準備・残数検算は時間外。

|中央値（最小〜最大）|一括1回|分割8回|
|---|---:|---:|
|最長の1回 ms|7.30（6.29〜23.39）|3.82（3.51〜5.49）|
|全回合計 ms|7.30（6.29〜23.39）|22.84（21.10〜27.60）|
|削除数/秒|140,293|44,841|

最長の1回は中央値で47.7%短縮。再走査で総時間は3.13倍になった。削除を小分けにしたい場合向けで、長期運用時のp99や書き手の待ち時間は未測定。通常の一括回収は維持した。

![最長の1回](measurements/stale-pins-max_us.svg)
![合計](measurements/stale-pins-total_us.svg)
[生データ](measurements/stale-pins.csv)

### 165　キャッシュヒット時のキー複製を省く

[変更 105ab65](https://github.com/YoshiakiNishimura/persist-collections/commit/105ab65)。固定版のルートとキャッシュ上の子リンクは参照でたどり、ミス時はページを登録する前に次のリンクを所有する。境界キー検査とFIFO退避は維持。Lean の hit_or_miss と cachedFile_eq はキャッシュとファイルの一致を確認する。Rust の借用処理自体は証明対象外。

WSL、release の tools/bench/examples/cached_keys.rs を変更前（948e539 に同じ測定コードを追加）と変更後で各7回、順番を交互に実行。16,384件を予熱し、順序を変えて32周。各524,288検索の全結果を検算し、全2,097,152ページ参照でミスなし。時間は7回の中央値（最小〜最大）。1件あたりは各周の平均の下側中央値を取り、さらに7回の中央値を示す。

|キー|変更前 ms|変更後 ms|百万検索/秒|1件あたり ns|
|---|---:|---:|---:|---:|
|64バイト文字列|193.07（184.98〜206.00）|157.25（150.48〜183.03）|2.72→3.33|353.52→280.40|
|u64|50.96（49.18〜52.01）|50.39（49.59〜52.72）|10.29→10.40|95.76→93.96|

文字列で18.6%短縮。整数は1.1%短縮だがばらつきの範囲内。キャッシュに収まらない負荷やディスク読み取りの改善は測っていない。

![文字列](measurements/borrow-string.svg)
![整数](measurements/borrow-u64.svg)
[文字列 CSV](measurements/borrow-string.csv) · [整数 CSV](measurements/borrow-u64.csv)

### 166　WALのキューで文字列の複製を削減

[変更 a98a1a0](https://github.com/YoshiakiNishimura/persist-collections/commit/a98a1a0)。事前検査とエンコードでは要求の文字列を借用し、ローカルの永続化に成功した後で所有権を移す。検査失敗時は入力を残して分割できる。書き込み結果が不明なときは再試行しない。Lean の queued_prefix は検査時と移動後の操作が一致する前提で、完全な連番フレームと途切れた末尾から元の操作列が戻ることを示す。キューの並行動作やOSの同期は証明範囲外。

WSL Linux 領域で release、wal_queue の concurrent_wal_latency、WAL_MODE=queued。ea8ab87 に同じ計測コードを加えた版と新実装を7組交互に実行。8クライアント×16件、JSON、索引再構築、毎回再起動後に全IDと値を照合。照合は時間外。WAL_BENCH_BYTES で5文字の識別子に0または131,072バイトを追加した。

|負荷|総時間中央値（最小〜最大）変更前 ms|変更後 ms|確定件数/秒|p50 / p95 の中央値 ms|
|---|---:|---:|---:|---:|
|短文|222.72（203.09〜323.51）|228.75（199.39〜412.57）|575→560|10.02 / 19.23 → 15.87 / 17.70|
|128 KiB追加|343.99（291.65〜349.41）|342.92（308.36〜377.55）|372→373|21.04 / 26.20 → 20.84 / 25.59|

総時間は短文で2.7%悪化、大きな値で0.3%短縮。複製は減ったが速度向上は確認できない。最大遅延は短文で40.52→63.44 ms、大きな値で36.63→50.77 ms。メモリ使用量や複製先への送信は未測定。

![短文](measurements/wal-transfer-short.svg)
![128 KiB追加](measurements/wal-transfer-128k.svg)
[短文 CSV](measurements/wal-transfer-short.csv) · [128 KiB CSV](measurements/wal-transfer-128k.csv)

### 167　範囲を読んだ後のMVCC点読み取り

[変更 3c06ac4](https://github.com/YoshiakiNishimura/persist-collections/commit/3c06ac4)。Transaction::get_after_range は直近の記録済み区間に含まれるキーだけ点の登録を省く。範囲検証と書き込み検証は維持し、区間外なら通常通り記録する。KeyRange と VersionHistory に対応。Lean の tracked_valid は読み取り時の区間が確定時にも検証される条件で Valid との同値を示す。ファイル読み取り失敗時のエラー順序は対象外。

初回に get 自体を変更した試作（a0ddf58 と比較）では256点で別キー8.2%、同一キー0.6%の総時間悪化があり、既定の get は維持した。[試作の別キーCSV](measurements/tracking-disjoint.csv)・[図](measurements/tracking-disjoint.svg)・[同一キーCSV](measurements/tracking-shared.csv)・[図](measurements/tracking-shared.svg)

最終版は同一 release バイナリで get と get_after_range を比較。WSL Linux 領域で history_latency の contended_key_range、MVCC_OVERLAP=1、TRACK_WIDTH=256 または4096、TRACK_MODE=old または new。8,192件中、先頭から指定件数を走査後に同じ各点を読み、範囲外を更新。KeyRange、4スレッド×12回、各7組交互。別キー48確定、同一キー12確定36競合、再試行なし。総時間は中央値（最小〜最大）。

|点数・更新先|通常 ms|範囲利用 ms|確定数/秒|commit中央値 µs|
|---|---:|---:|---:|---:|
|256 別キー|120.91（113.36〜139.23）|124.81（111.31〜142.69）|397→385|5801→6059|
|256 同一キー|37.51（33.73〜60.78）|36.82（34.12〜45.45）|320→326|2425→2360|
|4096 別キー|180.66（166.16〜193.71）|164.79（162.35〜177.38）|266→291|7240→6014|
|4096 同一キー|90.50（84.32〜93.20）|82.73（81.01〜101.86）|133→145|3116→2965|

4096点では別キー8.8%、同一キー8.6%短縮。ただし同一キーの最悪commitは6.97→13.60 ms。256点の別キーは3.2%悪化した。VersionHistory の性能は未測定。

![4096 disjoint](measurements/tracking-4096-disjoint.svg)
[4096 disjoint CSV](measurements/tracking-4096-disjoint.csv)

![4096 shared](measurements/tracking-4096-shared.svg)
[4096 shared CSV](measurements/tracking-4096-shared.csv)

![256 disjoint](measurements/tracking-256-disjoint.svg)
[256 disjoint CSV](measurements/tracking-256-disjoint.csv)

![256 shared](measurements/tracking-256-shared.svg)
[256 shared CSV](measurements/tracking-256-shared.csv)

### 168　大容量走査の先読み幅

[変更 c7fb3e0](https://github.com/YoshiakiNishimura/persist-collections/commit/c7fb3e0)。ReadSession::try_visit_range_with_window でバイト数を指定可能にした。0 は先読みなし、既存APIは16 KiBを維持。Lean の anyWindow と anyOffsetWindow で、固定版の正しいバイト列を前提に、任意幅の部分読み取りと直接読み取りで同じレコードが得られることを確認。16 MiBのレコード長上限もモデルに反映した。

WSL Linux 領域、release、整数1,600万件、読み取りプロセスの仮想アドレス空間32 MiB、ページキャッシュ無効。各幅8回、順序を回転・反転。全行のキーと値を検算し、各実行前に試験ファイルのみキャッシュ破棄をOSに依頼。ホストのRAMや物理ディスク読み取り量は制御していない。156節の range_io.py に --width を渡し、plot_windows.py で作図。

|区間×件数|幅 KiB|総時間中央値 ms（最小〜最大）|行/秒|先頭行p99 ms|読み取り呼出数|ピークRSS KiB|
|---|---:|---:|---:|---:|---:|---:|
|256×100|16|142.04（121〜171）|180,288|0.74|1,898|2,492|
|同上|64|166.03（157〜246）|154,224|0.71|1,898|2,492|
|同上|256|215.72（190〜243）|118,755|0.89|1,898|2,762|
|同上|1024|220.20（209〜288）|116,263|2.00|1,898|3,534|
|16×100万|16|243.26（230〜263）|65,773,479|0.85|75,626|2,492|
|同上|64|240.89（232〜293）|66,441,913|0.99|68,974|2,492|
|同上|256|244.91（234〜286）|65,363,219|1.07|67,318|2,760|
|同上|1024|253.45（243〜268）|63,131,279|2.22|66,910|3,526|

各指標は8回の中央値。先頭行p99は区間ごとの初回通知から算出し、16区間では最大値に相当する。呼出数は /proc/self/io の syscr 差分で計測用読み取りも含む。全件で64 KiBは16 KiBより呼出数が8.8%減ったが、時間差は1.0%でばらつきが大きい。短い検索は16.9%遅くなった。

![先読み幅ごとの8回の分布](measurements/windows.svg)
[生データ](measurements/windows.csv)

### 169　分割GCの予算が確定した時点で候補の計数を終了

[変更 174f827](https://github.com/YoshiakiNishimura/persist-collections/commit/174f827)。回収量は候補数の4分の1を切り上げて上限を適用するため、候補が上限の4倍に達すれば、それ以上数える必要がない。作業ファイルを先に計上する。全ファイルの列挙、重複検査、削除時の保護判定は維持。Lean の countPrefix で、候補と作業ファイルの総数がアドレス空間に収まる条件で既存の抽出済み paced_budget と同じ値になることを確認した。

WSL Linux 領域、release の history_latency / orphan_delta_budget。2c9ad73 に同じ測定コードを追加した版と7組交互に比較。読み手なし、世代0、空の孤立 delta 8,192個、Watermark、上限16。前半32回は保持数0、続く32回は保持数8。全回で16個ずつ古い順に削除したことを最終残存集合と件数で確認。どちらも全候補が回収対象で、保持数による差の検証には使えない。各区間の中央値を示す。

|区間|総時間 ms（最小〜最大）変更前→後|1回の中央値 ms|p95 ms|削除数/秒|
|---|---|---|---|---|
|前半|114.33（104〜123）→112.32（104〜139）|3.37→3.17|4.71→4.25|4,478→4,558|
|後半|104.96（96〜113）→107.69（98〜131）|3.17→3.12|3.81→4.08|4,878→4,754|

予算算出用の判定は各回64件で終了。p95は前半9.8%短縮、後半7.0%悪化。全測定の最悪値は9.65→14.33 msで、長時間運用時の遅延が安定するとは言えない。

![前半p95](measurements/count-prefix-0.svg)
![後半p95](measurements/count-prefix-8.svg)
[前半CSV](measurements/count-prefix-0.csv) · [後半CSV](measurements/count-prefix-8.csv)

### 170　B+木のページ先頭を再利用して不足分だけ読む

[変更 b967bcb](https://github.com/YoshiakiNishimura/persist-collections/commit/b967bcb)。Unix の固定版検索で、最初の512バイトにヘッダーが収まれば、長さと公開済み領域の境界を確認したうえで残りだけを位置指定で読み込む。ヘッダー未満の短い読み取りでは従来処理を維持。Lean の suffixRead は同じ版から読み取った先頭と残りの連結が全体の直接読み取りに一致することを示す。OS側の読み取り成功は仮定で、途中のEOFと公開範囲外へのアクセスはRustで拒否を確認した。

WSL Linux 領域の release、tools/bench の page_tail を e2d3380 に同じ計測コードを加えた版と7組交互に実行。Postcard、65,536件、分岐キャッシュを予熱、葉はキャッシュしない。512件×32組でキーを飛ばして合計16,384件を検索し値を照合。各指標は7回の中央値。p95は512件単位の平均時間の分布で、個別検索のp95とは異なる。

|値の長さ|総時間 ms 変更前（最小〜最大）|変更後 ms（最小〜最大）|検索件数/秒|p95 ns/件|読み取り呼出数|
|---|---:|---:|---:|---:|---:|
|空文字|7.46（7.32〜7.81）|7.74（7.24〜10.40）|2,196,155→2,117,446|495→650|16,388→16,388|
|32 B|22.79（21.74〜30.08）|17.72（16.70〜18.38）|718,933→924,430|1,714→1,210|49,156→32,772|
|256 B|38.54（35.98〜40.57）|32.20（29.37〜37.86）|425,084→508,880|2,783→2,435|49,156→32,772|

32 Bで22.2%、256 Bで16.5%短縮。空文字は3.7%悪化。呼出数は /proc/self/io の syscr 差分で計測自体の読み取りも含む。OSキャッシュを温めた結果であり、物理ディスクの読み取り速度や非Unix環境には外挿できない。

![空文字](measurements/page-tail-0.svg)
![32 B](measurements/page-tail-32.svg)
![256 B](measurements/page-tail-256.svg)
[空文字 CSV](measurements/page-tail-0.csv) · [32 B CSV](measurements/page-tail-32.csv) · [256 B CSV](measurements/page-tail-256.csv)

### 171　WAL書き込みバッファ

[変更 f8d5489](https://github.com/YoshiakiNishimura/persist-collections/commit/f8d5489)。チェックサム付きデータをヘッダーの直後へ直接エンコードし、まとめて書く。成功後は容量512 KiB以下のバッファだけ再利用。同期、ローカル確定、失敗時の結果不明の扱いは維持。Lean の ByteWrite.groupWrite はフレーム連結が正しい前提で、書き込み途中の出力が接頭辞に限られることを示す。新しいエンコーダーとの対応はRustで検査した。

WSL release、index_recovery の frame_io_latency。ecdbedf に同じテストを追加して各7回交互に測定。JSON、16 KiB値、64回同期、再起動後の全IDと値を検査。syscw はプロセス全体の書き込み呼び出し。表示は中央値。

|1回の件数|総時間 ms（最小〜最大）変更前→後|件/秒|p50 / p95 ms|syscw|
|---|---|---|---|---|
|1|586（542〜852）→612（529〜864）|109→105|8.86 / 11.63 → 9.07 / 10.98|320→256|
|16|685（571〜914）→657（580〜680）|1495→1559|9.92 / 15.46 → 9.86 / 12.90|256→256|

単件総時間は4.5%悪化、16件は4.1%短縮。ばらつきが大きく同期時間を分離していない。

![単件](measurements/frames-1.svg)
![16件](measurements/frames-16.svg)
[単件 CSV](measurements/frames-1.csv) · [16件 CSV](measurements/frames-16.csv)

### 172　CPUのSIMDとGPUによる範囲集計の実験

[測定コードと証明 1398532](https://github.com/YoshiakiNishimura/persist-collections/commit/1398532)。連続した u32 列の範囲条件を満たす件数を求める。範囲は両端を含む。通常のRustとAVX2で同じ比較と加算を使用し、restrict と count の合成に照合。通常版も自動ベクトル化を許す。WSLのCore i7-1355Uで[実行時検出](https://doc.rust-lang.org/std/macro.is_x86_feature_detected.html)後にAVX2版を呼び、生成コードのYMM命令を確認した。AVX-512とRISC-V Vは未測定。

WindowsのIntel Iris Xe（32.0.101.7088）ではOpenCLで128要素ずつ並列に比較して部分和を計算。末尾の無効レーンは0にし、CPUで部分和をu64に集約してNumPyと照合した。常駐時も起動・部分和の読み戻し・最終集計を含む。転送込みは入力コピーも毎回実行。統合GPUのため専用GPUのPCIe転送コストは測っていない。

|行数|通常Rust µs|AVX2 µs|GPU常駐 µs|GPU入力転送込み µs|
|---|---:|---:|---:|---:|
|65,539|19.14（17.48〜19.69）|10.79（10.56〜11.21）|81（69〜116）|234（186〜262）|
|4,194,307|1904（1789〜2025）|1519（1388〜1621）|635（589〜1072）|2476（2101〜2611）|

7組交互の1走査あたり中央値（最小〜最大）。CPUは小規模512回・大規模8回の平均、GPUは予熱後に各1回。大規模の中央値は通常CPU 22.0億行/秒、AVX2 27.6億、GPU常駐66.1億、転送込み16.9億。GPUカーネル単体は常駐時428 µs。実行環境・言語・計測方法に差があるため、固定の切り替え閾値には使わない。DBファイル読み取り、デコード、初回コンパイルは含まない。

Lean の Folding.partitionCount は行列を任意のグループに分割したときの合計件数と抽出済み count の一致を示す。命令やGPUの同期そのものは未証明。実験はベンチ内に限定し、本体にGPU依存を追加していない。将来の選択では列の配置、データ量、転送と再利用回数を考慮する。RISC-V Vでは固定幅を前提にせず、実際の処理レーン数に従って進める。

再現は tools/bench で CPU は cargo run --release --locked --example simd_count、GPU は OpenCL GPU と NumPy 2.6.0、PyOpenCL 2026.1.5 のある環境で python gpu_count.py を実行する。

![CPU小規模](measurements/simd-65539.svg)
![CPU大規模](measurements/simd-4194307.svg)
![GPU小規模](measurements/gpu-65539.svg)
![GPU大規模](measurements/gpu-4194307.svg)

[CPU小規模 CSV](measurements/simd-65539.csv) · [CPU大規模 CSV](measurements/simd-4194307.csv) · [GPU CSV](measurements/gpu-count.csv)

### 173　MVCC変更履歴の索引を指定長で読み取る

[変更 d971657](https://github.com/YoshiakiNishimura/persist-collections/commit/d971657)。VersionHistory の検証で64 KiB以下の索引は長さを確認して必要分だけを読み、末尾確認の追加呼び出しを省いた。Unixは位置指定。大きい索引は従来通り。チェックサムと世代、履歴の接続、ブロック検査を維持した。Lean の indexSuffix は排他ロック下で内容が固定されたファイルから正常に読み取った場合に、指定長の読み取りと末尾までの読み取りが同じバイト列を返すことを示す。

WSL Linux 領域の release。7647fa9 に同じ history_latency / delta_index_io を加えた版と7組交互に比較。読み手64件を開始してから同一キーを64世代更新し、4スレッドで各16件の読取専用トランザクションを検証。別キーは全件成功、同一キーは全件競合。再試行・準備の更新を含まない。各値は7回の中央値。

|対象|総時間 ms（最小〜最大）変更前→後|検証数/秒|p50 / p95 µs|syscr|
|---|---|---|---|---|
|別キー|15.24（12.61〜26.55）→11.67（10.17〜15.72）|4201→5484|521 / 1029 → 411 / 780|12548→8452|
|同一キー|17.23（15.01〜23.89）→14.39（11.90〜15.13）|3716→4449|612 / 1157 → 496 / 985|16644→12548|

総時間は別キーで23.4%、同一キーで16.5%短縮した。別キーの最悪値は2.21→4.48 msに悪化。syscr は計測用読み取りも含むプロセス全体の呼び出し数。書き手の確定速度や分散環境での性能は未測定。

![別キー](measurements/index-read-disjoint.svg)
![同一キー](measurements/index-read-conflict.svg)
[別キー CSV](measurements/index-read-disjoint.csv) · [同一キー CSV](measurements/index-read-conflict.csv)

### 174　先読みするまでバッファの初期化を遅らせる

[変更 03ace74](https://github.com/YoshiakiNishimura/persist-collections/commit/03ace74)。最初の行を返す前にメモリの予約を済ませ、隣接ページへの先読みが実際に必要になった時点で読み取り先を初期化する。短い読み取り後も有効長の範囲だけを使う。Lean の SessionRead.anyOffsetWindow はこの有効範囲からのレコード取得を対象とし、メモリ確保の挙動は含まない。

WSL Linux 領域の release で short_scan を使用。816685d 相当の実装に測定コードを追加した版と新実装で同じ一時ディレクトリを指定。build で1,600万件を作り、read で各版1回ずつ予熱してから順番を交互に7組実行した。読み手の仮想アドレス空間は32 MiB、アプリのページキャッシュ無効、OSキャッシュは温かい状態。開始キーは4,096の倍数で、4件なら単一の葉に収まる。各値は中央値。

|先読み幅・件数×回数|総時間 ms（最小〜最大）変更前→後|走査数/秒|p50 / p95 µs|
|---|---|---|---|
|16 KiB・4×4096|13.26（13.14〜13.98）→12.99（12.53〜15.87）|308984→315441|3.05 / 3.88 → 2.98 / 3.76|
|256 KiB・4×4096|28.77（27.68〜31.04）→12.67（12.33〜15.80）|142374→323370|6.58 / 7.55 → 2.95 / 3.74|
|256 KiB・4096×256|22.38（21.48〜24.98）→23.13（22.85〜26.95）|11441→11066|85.01 / 104.03 → 88.50 / 123.36|

4件の走査は大きな窓で56.0%短縮、既定幅では2.0%短縮。4,096件では3.4%悪化した。物理ディスクが律速の負荷については未測定。

![既定幅](measurements/lazy-16-4.svg)
![256 KiB 短区間](measurements/lazy-256-4.svg)
![256 KiB 長区間](measurements/lazy-256-4096.svg)
[既定幅 CSV](measurements/lazy-16-4.csv) · [短区間 CSV](measurements/lazy-256-4.csv) · [長区間 CSV](measurements/lazy-256-4096.csv)

### 175　不要な履歴保護ファイルのパスを再利用

[変更 3ef8209](https://github.com/YoshiakiNishimura/persist-collections/commit/3ef8209)。GCが削除候補ごとに保持する情報をディレクトリエントリから世代番号に変更。パス用の領域は使い回す。Lean の cleanupNames は正規表記として受理した名前を世代番号から同じ順番で復元できることを示す。Rustでは先頭ゼロ、符号付き、上限超過などの名前が削除されないことも確認した。

WSL Linux 領域、release、history_latency の abandoned_pins に PIN_PAIR=1 を指定。b0e3356 に同じ測定コードを加えた版と新実装を7組交互に実行。未使用の合成 pin 1,024個、同時読み手なし。各指標は7回の中央値。総時間はGC呼び出しの合計で、準備と残数検査は除外。

|方式|総時間 ms（最小〜最大）変更前→後|最長の1回 ms|削除数/秒|
|---|---|---|---|
|一括|7.00（6.47〜7.51）→6.92（6.27〜7.11）|7.00→6.92|146328→147956|
|128個ずつ8回|22.70（21.42〜28.44）→22.79（21.65〜25.16）|4.26→4.20|45118→44940|

一括の総時間は1.1%短縮し、分割は0.4%悪化。どちらもばらつきが大きく、安定した高速化は確認できない。ピークメモリと長期運用時の遅延は未測定。

![一括](measurements/pin-path-all.svg)
![分割](measurements/pin-path-paced.svg)
[一括 CSV](measurements/pin-path-all.csv) · [分割 CSV](measurements/pin-path-paced.csv)

### 176　B+木のルートを専用のキャッシュ枠から取得

[変更 1ff1e53](https://github.com/YoshiakiNishimura/persist-collections/commit/1ff1e53)。固定版のルートのアドレスは既知なので、キャッシュ内のルートを直接参照する。ほかのページと同じFIFO・ページ数・バイト数の制限を適用し、ルートも退避対象とした。Lean の splitLookup_eq は同一のFIFOをルートと残りのページに分けて検索しても結果が同じことを示す。Rustでの退避と占有量はモデルとの比較テストで確認した。

WSL Linux 領域の release で cached_keys を4d5b7a9と変更後で7組交互に実行。16,384件の木を予熱し、順序を変えて32周、合計524,288検索を検算。各試行2,097,152ページすべてヒット。各指標は7回の中央値。p50とp95は1周の時間を検索数で割った値の分布。

|キー|総時間 ms（最小〜最大）変更前→後|百万検索/秒|p50 / p95 ns|
|---|---|---|---|
|u64|52.53（50.62〜53.77）→42.07（41.44〜45.99）|9.98→12.46|96.32 / 119.23 → 79.33 / 88.89|
|64バイト文字列|157.35（148.41〜165.26）→147.49（144.61〜168.12）|3.33→3.55|281.13 / 374.49 → 270.17 / 361.97|

整数キーで19.9%、文字列で6.3%短縮。文字列の試行時間には重なりがある。各セッションに専用枠の固定領域が増える。キャッシュミスやディスクI/Oを伴う場合の速度差は未測定。

![整数キー](measurements/root-slot-u64.svg)
![文字列キー](measurements/root-slot-string.svg)
[整数 CSV](measurements/root-slot-u64.csv) · [文字列 CSV](measurements/root-slot-string.csv)

### 177　WAL一括確定の件数上限を選択

[変更 cbd2130](https://github.com/YoshiakiNishimura/persist-collections/commit/cbd2130)。WalInbox::serve_with_limit で待ち行列の容量とは独立に1回の受信件数を制限する。serve は従来通り16件。先頭の1件を受け取った後は待たずに受信可能な分だけをまとめる。16 MiBの上限による事前検査時の分割、ローカル同期後の応答、書き込み失敗時に自動再試行しない動作は維持。上限を増やすと障害時に結果不明となる要求も増え得る。複製先からの応答は待たない。

Lean の boundedDrain は正の上限のもとで、受信する先頭部分の長さと残りの順序を検証した。orderedReplies と allSynced は成功した同期を前提に応答順と同期済みの範囲を確認する。OSの同期やスレッド実装は証明対象外。

WSL Linux 領域、release の wal_queue / wide_wal_latency。48クライアントが各8件ずつ短い文字列を同期挿入、待ち行列容量48、JSON、再起動時に索引再構築。WAL_LIMIT を16と64で交互に7組比較。両設定とも作業用Vecを再利用し、上限の差だけを測定した。再起動後に全IDと値を照合。準備・再起動は時間外。

|件数上限|総時間 ms 中央値（最小〜最大）|確定数/秒|p50 / p95 ms|最悪 ms|
|---|---|---|---|---|
|16|231.85（207.30〜254.24）|1656|26.81 / 30.45|55.75|
|64|104.29（100.87〜118.26）|3682|10.37 / 18.97|23.52|

総時間は55.0%短縮、確定数/秒は2.22倍。上限64でも同時に未応答の要求は最大48件。低負荷や大きな値の場合に同様の効果が出るとは限らない。

![WALの一括件数上限](measurements/wal-limit.svg)
[生データ](measurements/wal-limit.csv)

### 178　MVCCの単一キー検証で候補ブロックを二分探索

[変更 2f87ca9](https://github.com/YoshiakiNishimura/persist-collections/commit/2f87ca9)。VersionHistory で検証対象が1キーだけで範囲がないとき、上端がキー以上の最初のブロックを探す。下端も確認して隙間を除外する。索引全体のデコード、チェックサムと境界の検証は維持しており、二分探索になるのは候補選択部分のみ。Lean の singletonBlocks は検証済みの非重複区間と partition_point の分割条件から、候補を1個に絞っても全件検査と同じブロック列を選ぶことを示す。

WSL Linux 領域の release、history_latency / delta_index_io に WIDE_DELTA=1。0b15322 に同じ測定コードを追加した版と7組交互に比較。読取専用トランザクション64件を開始後、偶数キー131,072件を一世代で挿入し、4スレッドで各16件を検証。キー131072は全件競合、131073はブロック内に存在しないため全件成功。準備・挿入・再試行は時間外。各値は中央値。

|キー|総時間 ms（最小〜最大）変更前→後|検証数/秒|p50 / p95 µs|
|---|---|---|---|
|存在しない|21.06（20.34〜21.89）→17.35（16.72〜18.84）|3039→3689|805 / 1229 → 665 / 1086|
|競合|20.48（19.93〜21.19）→16.98（15.21〜17.52）|3125→3768|739 / 1227 → 605 / 1047|

総時間はそれぞれ17.6%、17.1%短縮。どちらも読み取り呼び出しは計測を含め452回のままで、差はI/O回数の削減によるものではない。小さな履歴や複数キーについては未測定。

![存在しないキー](measurements/index-point-gap.svg)
![競合キー](measurements/index-point-hit.svg)
[存在しないキー CSV](measurements/index-point-gap.csv) · [競合キー CSV](measurements/index-point-hit.csv)

### 179　連続読み取りで先読み幅を段階的に増やす

[変更 dd45efc](https://github.com/YoshiakiNishimura/persist-collections/commit/dd45efc)。try_visit_range_adaptive は指定上限までメモリを予約し、初回の先読みを最大4 KiBとする。連続して窓の末尾に達すると前回の読み取り量を倍増し、上限で止める。既存APIは固定幅を維持。Lean の adaptiveWindow は飽和演算の影響が上限内で消えることと、短い読み取りを含め同一版から取得するレコードが固定幅と一致することを確認した。OSのI/O成功と読み取ったバイト列の正しさは前提。

WSL Linux 領域の release で grow_scan を使用。空の一時ディレクトリと build を引数に1,600万件を作成。続いて同じディレクトリ、fixed または grow、上限KiBの順に指定。読み手を仮想アドレス空間32 MiBに制限し各方式を1回予熱後、交互に7組比較した。アプリのページキャッシュは無効。4,096の倍数を始点に全キーと値を照合。4〜64件の区間は4,096回、4,096件の区間は256回走査。表は固定→適応の中央値。読み取り量は /proc/self/io の rchar 差分で計測処理を含み、物理ディスクの転送量ではない。

|上限 KiB・件数|総時間 ms（最小〜最大）|走査数/秒|p95 µs|読取 MB|比較図|
|---|---|---|---|---|---|
|[16・4](measurements/grow-default-4.csv)|12.68（12.4〜16.4）→12.96（12.3〜13.3）|322927→316123|3.72→3.77|11.0→11.0|[図](measurements/grow-default-4.svg)|
|[16・32](measurements/grow-default-32.csv)|25.97（24.9〜27.0）→17.22（16.7〜18.7）|157695→237859|7.28→4.87|78.2→27.8|[図](measurements/grow-default-32.svg)|
|[16・64](measurements/grow-default-64.csv)|27.64（26.1〜28.2）→18.43（17.8〜19.7）|148176→222215|7.68→5.18|78.2→27.8|[図](measurements/grow-default-64.svg)|
|[16・4096](measurements/grow-default-4096.csv)|13.50（12.9〜14.5）→13.39（12.7〜13.7）|18962→19116|63.00→62.64|14.7→14.2|[図](measurements/grow-default-4096.svg)|
|[256・4](measurements/grow-4.csv)|15.85（13.1〜18.2）→14.33（13.1〜15.1）|258422→285875|4.30→3.85|11.0→11.0|[図](measurements/grow-4.svg)|
|[256・32](measurements/grow-32.csv)|228.70（207.4〜313.1）→18.75（17.4〜22.2）|17910→218470|74.55→5.01|1084.8→27.8|[図](measurements/grow-32.svg)|
|[256・64](measurements/grow-64.csv)|246.34（210.6〜285.1）→20.16（18.7〜22.0）|16628→203222|93.02→5.31|1084.8→27.8|[図](measurements/grow-64.svg)|
|[256・4096](measurements/grow-4096.csv)|25.63（23.2〜31.0）→14.83（13.7〜19.5）|9988→17259|130.08→67.08|69.8→18.4|[図](measurements/grow-4096.svg)|

16 KiB上限で32件は33.7%、64件は33.3%短縮。4件では先読みが発生せず、総時間は2.2%悪化した。4,096件では時間差が1%未満で、読み取り呼び出しは6,116→6,403回へ増加。256 KiB固定幅は短い走査で余分な読み取りが大きい。OSキャッシュが冷たい場合や高遅延ストレージでは別途検証が必要。

![32件・16 KiB](measurements/grow-default-32.svg)
![4096件・16 KiB](measurements/grow-default-4096.svg)

### 180　回収量がゼロのときの再判定を省略

[変更 7958385](https://github.com/YoshiakiNishimura/persist-collections/commit/7958385)。分割GCで回収量がゼロに決まった後、世代番号の重複を検査し、密な世代では候補の再判定と並べ替えを省く。疎な世代やビットマップ確保失敗時は従来のソート検査を行う。pin の検査、削除直前の保護判定、ディレクトリ同期は維持。Lean の zeroBudget で削除履歴と回収数・バイト数が空のままであることを確認した。

WSL Linux 領域の release、history_latency の retained_gc_latency。ee672d8 に同じ測定コードを追加した版と7組交互に比較。世代0の読者を保持し、空の合成 delta を全件保護。Watermark、上限16、予熱1回後の32回を測定。毎回削除ゼロと保護境界を確認し、最後に残存件数と読者の確定を検査。各指標は中央値。

|ファイル数|総時間 ms（最小〜最大）変更前→後|走査数/秒|p50 / p95 µs|各試行の最大値の中央値 µs|
|---|---|---|---|---|
|2,048|17.41（16.43〜19.42）→16.35（15.23〜20.42）|1838→1958|511 / 641 → 471 / 603|754→763|
|8,192|63.29（60.09〜69.75）→61.37（59.67〜70.76）|506→521|1922 / 2382 → 1851 / 2263|2413→2447|

総時間は6.1%と3.0%短縮したが、試行範囲は重なり最大遅延の中央値はわずかに増加した。実データを伴う長期運用や同時書き込みは未測定。

![2048件](measurements/retained-2048.svg)
![8192件](measurements/retained-8192.svg)
[2048件 CSV](measurements/retained-2048.csv) · [8192件 CSV](measurements/retained-8192.csv)

### 181　B+木の点検索で最初に読むバイト数を選択

[変更 0bc21e9](https://github.com/YoshiakiNishimura/persist-collections/commit/0bc21e9)。Unix の固定版で `view.get_with_read_prefix::<2048>(&key, levels)?` のように4〜4,096バイトをコンパイル時に選択できる。既定は512バイト。キャッシュを使う階層数は levels で指定する。非Unixでは従来の経路を使用。Lean の prefixCharge は固定されたバイト列に対するデコード結果とキャッシュに計上するサイズが読み取り幅に依存しないことを示す。実際の退避とカウンタはRustで比較した。

WSL Linux 領域、release の page_prefix を引数512と2048で各7回交互に実行。Postcard、65,536件、分岐を予熱し、葉をキャッシュせず16,384検索。全条件で49,152ヒット、16,384ミス。表は512→2048の順で7回の中央値。p50とp99は128検索ずつの平均の分布。読み取り量と回数は /proc/self/io の rchar、syscr の差分で計測処理も含む。

|値の長さ|総時間 ms（最小〜最大）|百万検索/秒|p50 / p99 ns|読み取り回数|読取 MB|図|
|---|---|---|---|---|---|---|
|[0 B](measurements/prefix-0.csv)|7.60（7.27〜8.33）→8.34（8.26〜10.82）|2.16→1.97|435 / 811 → 488 / 967|16388→16388|8.39→33.55|[比較](measurements/prefix-0.svg)|
|[32 B](measurements/prefix-32.csv)|15.76（15.24〜23.59）→16.05（13.38〜21.30）|1.04→1.02|924 / 1392 → 884 / 1926|32772→16388|9.55→33.55|[比較](measurements/prefix-32.svg)|
|[96 B](measurements/prefix-96.csv)|20.91（19.84〜29.35）→18.03（15.82〜19.26）|0.78→0.91|1233 / 1754 → 1053 / 1914|32772→16388|26.33→33.55|[比較](measurements/prefix-96.svg)|
|[256 B](measurements/prefix-256.csv)|32.69（27.50〜40.44）→33.28（28.68〜38.70）|0.50→0.49|1843 / 3445 → 1918 / 3958|32772→32772|68.53→68.53|[比較](measurements/prefix-256.svg)|

96 Bの値では総時間が13.8%短縮したが、p99は悪化した。空文字は9.7%、32 Bと256 Bはともに約1.8%遅くなった。OSキャッシュが温かい条件であり、物理ディスクからの読み込みは未測定。

![96 Bの値](measurements/prefix-96.svg)

### 182　WAL一括確定の追加待機時間を選択

[変更 62634b6](https://github.com/YoshiakiNishimura/persist-collections/commit/62634b6)。WalInbox::serve_with_window で件数上限と追加の待機時間を指定できる。最初の要求受信からグループ全体で待ち時間を共有し、上限到達や切断で待機を終える。既存の serve と serve_with_limit は追加待機ゼロ。OSのスケジューリング、キューの滞留、永続化の時間はこの設定で制限されない。ローカル同期後の応答、結果不明時に自動再試行しない扱いを維持した。

Lean の timedDrain は任意の途中終了位置でグループのサイズと受信順を確認する。実時間やスケジューラはモデル外。Rustではタイムアウト、満杯、切断、失敗、再起動後の行を検査した。

WSL Linux 領域、release の wal_queue / window_wal_latency で WAL_WAIT_US を0と200にして7組交互に比較。JSON、各クライアント16件の短文を同期挿入、キュー容量はクライアント数、グループ上限16。準備と再起動後の照合は時間外。各値は中央値。

|同時クライアント|総時間 ms（最小〜最大）待機なし→200 µs|確定数/秒|p50 / p95 / p99 ms|
|---|---|---|---|
|1|148.61（126.75〜202.83）→156.45（132.98〜229.51）|108→102|9.28 / 10.60 / 10.60 → 9.62 / 11.28 / 11.28|
|8|261.49（239.84〜280.87）→170.28（134.59〜259.77）|490→752|17.85 / 21.72 / 23.99 → 10.33 / 18.49 / 18.53|

8クライアントで総時間は34.9%短縮。単独時は5.3%悪化し、16件しかないためp95・p99は各試行の最大値。負荷分布や同期時間に依存するため、200 µsが常に最適とは限らない。

![単独](measurements/wal-wait-16.svg)
![8クライアント](measurements/wal-wait-128.svg)
[単独 CSV](measurements/wal-wait-16.csv) · [8クライアント CSV](measurements/wal-wait-128.csv)

### 183　MVCC で離れた16キーを検証する

[変更 a0f5439](https://github.com/YoshiakiNishimura/persist-collections/commit/a0f543962da2e988c085889982aaa0fab768f5e9) と cefc4c6 を同じ計測コードで比較。Claude の提案を受け、範囲条件がなく点が疎な場合は履歴ブロックの上限を二分探索し、一度選んだブロックは再訪しない。密な条件は従来通り走査する。

WSL ネイティブ領域、release、WIDE_DELTA=1 SPARSE_DELTA=1、VersionHistory キャッシュ無効。履歴1世代に偶数キー131,072件、4,096ブロック。4スレッド各16件の読み取り専用取引を7組交互に測定。離れた奇数15個と、最後に131073（競合なし）または131072（競合あり）を検証した。表は各回の統計の中央値、括弧内は最小〜最大。

|条件|64件の時間 ms 旧→新|短縮率|検証件数/秒|p50 µs|p95 µs|
|---|---|---:|---|---|---|
|[競合なし](measurements/index-sparse-gap.csv)|26.438 (24.622–27.029) → 19.971 (19.360–21.105)|24.5%|2421 → 3205|989 → 753|1653 → 1214|
|[全件競合](measurements/index-sparse-hit.csv)|25.502 (23.303–26.513) → 19.574 (18.558–24.882)|23.2%|2510 → 3270|959 → 738|1639 → 1212|

![競合なし](measurements/index-sparse-gap.svg)
![全件競合](measurements/index-sparse-hit.svg)

syscr は両条件とも前後で1,412回。全件競合の最悪遅延は2,061→3,610 µs と悪化した。再試行や書き込み確定は含まない。Lean の sparseExact は境界の分離と探索位置の条件下で全走査と同じブロック列を得ることを証明。Rust の二分探索自体は証明対象外。Aeneas 再抽出結果は既存生成物と一致。

### 184　Unix の範囲走査で読み込み位置を直接指定

[変更 aba780c](https://github.com/YoshiakiNishimura/persist-collections/commit/aba780c) と e1d6628 を比較。Claude と協議し、先読み補充時の seek と read を read_at にまとめた。短い読み込みでは取得済みの部分だけ使い、不足やエラー時には従来のページ読み取りに戻る。Unix 以外は従来通り。

WSL ネイティブ領域、release の grow_scan fixed、1,600万件、プロセス仮想メモリ上限32 MiB、固定16 KiB、ページキャッシュ無効。OS キャッシュは温かい。ビルドと重なった予備測定を除き、各版を暖機後に7組交互測定。全キーと値を照合。中央値（最小〜最大）を示す。

|件/範囲|走査数|合計 ms 旧→新|走査/秒|p95 µs|
|---|---:|---|---|---|
|[4](measurements/pread-16-4.csv)|4096|13.169 (12.523–16.039) → 12.950 (12.797–13.947)|311029 → 316297|3.80 → 3.83|
|[32](measurements/pread-16-32.csv)|4096|27.876 (26.213–29.195) → 27.181 (26.720–29.736)|146939 → 150691|7.45 → 7.50|
|[64](measurements/pread-16-64.csv)|4096|29.367 (27.318–31.175) → 28.549 (27.290–29.623)|139476 → 143471|7.90 → 7.70|
|[4096](measurements/pread-16-4096.csv)|256|13.970 (13.184–15.111) → 13.300 (13.110–13.349)|18325 → 19248|68.80 → 61.98|

![4096件](measurements/pread-16-4096.svg)
[4件](measurements/pread-16-4.svg) · [32件](measurements/pread-16-32.svg) · [64件](measurements/pread-16-64.svg)

4096件で合計時間は4.8%短縮。読み取り回数とバイト数は同じ。4件では補充がなく差はノイズの目安。物理ディスクの高速化は未検証。Lean の anyOffsetWindow と adaptiveWindow を再確認し、Aeneas 再抽出も一致。OS の位置指定読み取りの仕様は前提に残る。

### 185　GC の履歴ファイル名判定

[変更 33958bd](https://github.com/YoshiakiNishimura/persist-collections/commit/33958bd) と fc874f5 を比較。
Claude が提案した走査の分割は、呼び出し間で新たに取得されたピンの扱いが課題になる。今回は毎回すべてのピンを確認し、頻出の .delta 接尾辞を先に照合する。数字部分の検査は従来通り。Lean の suffixExact で、接尾辞と正規の数字列を認識する条件が先頭の点で区切る従来の受理条件と一致することを証明した。

WSL ネイティブ領域、release、retained_gc_latency、世代0を保持、空の模擬履歴、Watermark、削除上限16、実削除0。暖機1回後に32回、旧新版を交互に7組。各列は中央値、括弧は最小〜最大。

|履歴数|32回合計 ms 旧→新|回/秒|p50 µs|p95 µs|
|---|---|---|---|---|
|[2048](measurements/suffix-2048.csv)|15.354 (14.887–15.960) → 15.129 (14.759–15.371)|2084 → 2115|460 → 452|561 → 571|
|[8192](measurements/suffix-8192.csv)|61.299 (59.725–62.490) → 60.311 (58.505–61.692)|522 → 531|1855 → 1813|2296 → 2216|

![2048件](measurements/suffix-2048.svg)
![8192件](measurements/suffix-8192.svg)

合計の中央値は1.5%、1.6%短縮したが分布は重なり、2048件のp95は悪化。長時間の遅延抑制は未確認で、走査量は引き続きファイル数に比例する。

### 186　B+木のページ読み取り用バッファ

[変更 f791b36](https://github.com/YoshiakiNishimura/persist-collections/commit/f791b36dc26dfff0681259cce0df87036683df9a) と 62e3439 を比較。Unix で初回512 Bに収まらない場合、長さ検証後にペイロードが2 KiB以下ならスタック上で組み立てる。大きなページは従来のヒープを使う。追加のスタック領域に注意。Claude と短い読み込みと境界を確認し、両経路で公開末尾と物理EOFをテスト。Lean の suffixRead と prefixCharge はバイト列と課金サイズを扱い、メモリ配置は対象外。

WSL ネイティブ領域 release、page_prefix 512、Postcard、65,536件、枝のみ1,024ページ・1 MiB、暖機後16,384検索、7組交互測定。中央値（最小〜最大）、p99は128件ごとの平均時間の分位点。

|値 B|合計 ms 旧→新|検索/秒|p99 ns|比較図|
|---|---|---|---|---|
|[0](measurements/stack-leaf-0.csv)|8.058 (7.252–8.771) → 7.382 (7.171–8.530)|2033327 → 2219600|970 → 723|[図](measurements/stack-leaf-0.svg)|
|[32](measurements/stack-leaf-32.csv)|17.820 (16.439–19.700) → 16.333 (15.145–17.698)|919412 → 1003112|1580 → 1527|[図](measurements/stack-leaf-32.svg)|
|[96](measurements/stack-leaf-96.csv)|23.373 (21.312–28.533) → 21.954 (20.446–24.722)|700991 → 746304|2231 → 2315|[図](measurements/stack-leaf-96.svg)|
|[256](measurements/stack-leaf-256.csv)|32.003 (30.515–35.336) → 34.050 (30.859–35.304)|511945 → 481176|2875 → 2846|[図](measurements/stack-leaf-256.svg)|

![32 B](measurements/stack-leaf-32.svg)

32 Bで8.3%、96 Bで6.1%短縮。対象外の0 Bでも差があり、256 Bでは6.4%悪化した。分布が重なり、差のすべてを確保削減に帰せない。読み取り回数・バイト数・ヒット数は同じ。

別試行で、保持しない葉の値を clone から swap_remove に変更した案は全幅で中央値が悪化し不採用。基準は同じ62e3439。各図と生データを残す。
- 0 B [図](measurements/move-leaf-0.svg) [CSV](measurements/move-leaf-0.csv)
- 32 B [図](measurements/move-leaf-32.svg) [CSV](measurements/move-leaf-32.csv)
- 96 B [図](measurements/move-leaf-96.svg) [CSV](measurements/move-leaf-96.csv)
- 256 B [図](measurements/move-leaf-256.svg) [CSV](measurements/move-leaf-256.csv)

### 187　WAL のグループ待機を負荷に合わせる

[変更 325cd1d](https://github.com/YoshiakiNishimura/persist-collections/commit/325cd1d6b84a60190f581917b6e7f6190054f1a7)。Claude の提案を基に WalInbox::serve_adaptive を追加。初回は指定上限まで収集し、以後は前回も現在の即時受信も1件なら待機しない。複数なら前回のローカル処理時間（返信込み）の半分と上限の小さい方を使う。既定動作は変更なし。時間制限は追加受信の予算に限る。ローカル同期後に返信し、分散複製の確定は扱わない。

WSL ネイティブ領域、release、同一バイナリで WAL_WAIT_US=200、WAL_POLICY=fixed / adaptive、window_wal_latency。上限16件、各クライアント16件、短いJSON、各回新規DBを1件で暖機。ビルドと重なった予備試験を除き7組交互測定し、再起動後に全IDと値を照合した。中央値（最小〜最大）。

|並列数|合計 ms 固定→適応|件/秒|p50 µs|p95 µs|
|---|---|---|---|---|
|[1](measurements/wal-adaptive-16.csv)|147.240 (130.253–161.793) → 138.600 (119.471–157.876)|108.7 → 115.4|8472 → 8186|11379 → 11399|
|[8](measurements/wal-adaptive-128.csv)|140.180 (131.697–163.939) → 141.925 (129.006–188.131)|913.1 → 901.9|8530 → 8755|11105 → 10032|

![単独](measurements/wal-adaptive-16.svg)
![8並列](measurements/wal-adaptive-128.svg)

単独で合計5.9%短縮、8並列で1.2%増加。分布は重なり、単独のp95は16件中の最大値。Lean の adaptiveDrain は待機予算と受信数上限の下でのFIFO順序・欠落なしを証明。OSの時間精度と実際の同期成功は前提に残る。

### 188　MVCC の単一区間を二分探索で絞る

[変更 e4f3dfc](https://github.com/YoshiakiNishimura/persist-collections/commit/e4f3dfca3eef0ec7aa5b005e602467cc61c8178d) と ff03c6d に同じ計測コードを適用。Claude の提案を受け、点指定がなく統合後の区間が1個の場合、上端が開始キー未満のブロックと下端が終了キーを超えるブロックを除外する。索引全体のCRC、デコード、境界検査は維持した。

WSL ネイティブ領域、release、WIDE_DELTA=1 RANGE_DELTA=1、delta_index_io。VersionHistory、キャッシュ無効、空の版を読んだ後に偶数キー131,072件を1世代に追加（4,096ブロック）。4スレッドで64件の読み取り専用取引を検証。ビルド終了後に7組交互測定した中央値（最小〜最大）。件数は競合拒否を含む検証数で、再試行は含まない。

|閉区間|合計 ms 旧→新|検証/秒|p50 µs|p95 µs|
|---|---|---|---|---|
|[131073のみ、競合なし](measurements/range-delta-false.csv)|18.928 (17.970–24.823) → 17.307 (16.602–20.426)|3381 → 3698|671 → 647|1266 → 1077|
|[131072〜131073、全件競合](measurements/range-delta-true.csv)|17.908 (16.374–18.763) → 16.520 (15.678–20.251)|3574 → 3874|665 → 642|1137 → 1012|

![競合なし](measurements/range-delta-false.svg)
![競合あり](measurements/range-delta-true.svg)

合計時間は8.6%、7.8%短縮。syscr は全条件452回。競合ありでは最も遅い回が20.251 msに延びた。広い範囲での効果は未測定。Lean の rangeExact は二分探索による左右の分割条件の下で中央部分と全件フィルタの一致を証明。Rust の partition_point は前提に残り、境界と隙間を含む3,403通りの閉区間を全走査と照合した。

### 189　Linux の範囲走査で次の窓を予告する

[変更 56e633c](https://github.com/YoshiakiNishimura/persist-collections/commit/56e633c6c8dd58f6c8fd3faed87d1956acc7dd9b)。Claude と協議し、try_visit_range_prefetched を追加。連続読み取りで窓を満たした時、Linux に次の最大1窓分を WILLNEED で予告する。専用スレッドは作らず、OS が無視しても通常の読み取りと検査を実行する。ゼロ長の指定は避ける。早期終了後にも先読みが残り得るため既定は予告なし。他OSも通常通り。

WSL ネイティブ領域、release の range_io と range_io.py --hint、1,600万件、プロセス仮想メモリ上限32 MiB、256 KiB窓、100万件ずつ16区間を順不同に読み、全キーと値を照合。試験ファイルのみ各回 DONTNEED を要求した場合と、事前に全件走査した場合を別々に7組交互測定。中央値（最小〜最大）を示す。

|条件|合計 ms 通常→予告|万件/秒|区間中央値 ms|先頭到着p99 µs|
|---|---|---|---|---|
|[破棄要求](measurements/hint-cold.csv)|242.799 (229.275–303.807) → 236.135 (226.236–290.239)|6590 → 6776|13.805 → 14.067|1009 → 1064|
|[暖機済み](measurements/hint-warm.csv)|185.838 (178.090–192.117) → 185.525 (179.380–194.117)|8610 → 8624|11.558 → 11.407|16.80 → 16.96|

![破棄要求](measurements/hint-cold.svg)
![暖機済み](measurements/hint-warm.svg)

合計は破棄要求時2.7%短縮、暖機後0.2%短縮。分布は重なり、先頭到着p99（16区間の最大）は両条件で悪化。syscr は67,318回で同じ。プロセスのピークRSS中央値は約2.7 MiBでOSキャッシュを含まない。物理ディスクの読み出しや非同期実行は保証されない。Lean の hintBound はヒントの指定範囲が公開末尾を超えないこと、anyOffsetWindow は読み取った窓の意味を扱う。

### 190　GC が保持する差分ファイル情報を世代番号に絞る

[変更 beb91a7](https://github.com/YoshiakiNishimura/persist-collections/commit/beb91a7a3df48e671b29dacc8ca8d5229e7425d0) と 0a56ba2 に同じ計測コードを適用。Claude と協議し、差分ごとの DirEntry を世代番号に置き換えた。計測や削除で必要になった時に正規名を復元する。排他ロックを保持し、シンボリックリンクを追わず通常ファイルであることを確認する。外部からの無断差し替えは想定外。Lean の candidateNames で、正規名を解析して世代から復元した名前の列が元と同じ順序・内容になることを示した。

WSL ネイティブ領域 release、GC_LARGE=1 retained_gc_latency、世代0を保持する読者1件、空の模擬差分32,768個、Watermark、削除上限16、実削除0。1回暖機後32回を計測、7組交互に別プロセスで実行。[生データ](measurements/gc-delta-id.csv)の中央値（最小〜最大）。

|指標|変更前|変更後|
|---|---:|---:|
|プロセス最大RSS KiB|7048 (6956–7164)|3572 (3540–3620)|
|32回合計 ms|261.363 (249.583–282.656)|220.920 (211.562–314.923)|
|回/秒|122.4|144.8|
|p50 µs|8080|6645|
|p95 µs|9153|8647|

![プロセス最大RSS](measurements/gc-delta-rss.svg)
![32回合計](measurements/gc-delta-id.svg)

最大RSSの中央値は49.3%減少、合計時間は15.5%短縮。RSSは準備を含むプロセス全体を /usr/bin/time で測った値。単発の最悪時間は13.187→15.066 msと悪化した。全ファイルの走査は残る。大量削除や適応型の統計採取で発生するパス再構築の費用は未測定。

### 191　B+木の枝ページを直接参照する

[変更 3632772](https://github.com/YoshiakiNishimura/persist-collections/commit/3632772d2dc274343f72f621b0f54be57a488bc1) と 8ea5a1e を比較。Claude の提案から枝ページの配列参照を採用。上限128ページ以上の場合、ルート以外の枝を初めて格納するときに128枠を確保する。アドレスから枠を計算し、完全なアドレスが一致しなければ従来のマップを調べる。衝突時も FIFO 順・ページ数・符号化バイト数の上限を維持。配列自体のメモリは別途必要になる。

WSL ネイティブ領域、release の cached_keys、Postcard、16,384キー、All（8,192ページ・16 MiB）。全件暖機後に順序を変えて32周、合計524,288検索。7組交互測定の中央値（最小〜最大）。p50/p95 は各周の1件当たり平均の分位点。

|キー|合計 ms 旧→新|検索/秒|p50 ns|p95 ns|
|---|---|---|---|---|
|[u64](measurements/branch-slot-0.csv)|43.023 (41.114–43.961) → 34.510 (33.227–36.765)|12186244 → 15192358|79.00 → 63.31|98.60 → 71.92|
|[64文字](measurements/branch-slot-64.csv)|157.639 (146.279–184.403) → 141.354 (129.976–182.352)|3325887 → 3709039|282.74 → 249.22|395.42 → 367.63|

![整数](measurements/branch-slot-0.svg)
![文字列](measurements/branch-slot-64.svg)

整数で19.8%、文字列で10.3%短縮。全試行で2,097,152ページヒット、ミス0。文字列は測定範囲が重なり、ディスク読み込みや頻繁な追い出しを伴う場合の効果は未確認。Lean の taggedRead_eq は直接枠と残りのページを合わせた参照結果を示す。Rust 側の配置・追い出しは同一枠に衝突する4ページのテストで確認した。

### 192　WAL のグループ内で連番の重複保持を削減

[変更 38b3921](https://github.com/YoshiakiNishimura/persist-collections/commit/38b39214216bcd76de4d0a9391730bcd90652c3e) と b79dcb2 に同じ計測コードを適用。Claude の提案に沿って各要素のIDと次のIDを一時配列から除いた。事前に桁あふれを検査し、ローカル同期後に入力と連番を組み合わせる。キューの返信も連番から生成する。公開 insert_group の戻り値は従来の Vec で、書き込み前に用意する。同期失敗時の結果不明と再試行の扱いは変更なし。

WSL ネイティブ領域 release、index_recovery の dense_group_latency、JSON、Rebuild、暖機1件後、空文字65,536件を8グループ（計524,288件）。返却IDと再オープン後の全ID・値を照合。7組交互測定の中央値（最小〜最大）。[生データ](measurements/wal-compact.csv)

|指標|変更前|変更後|
|---|---:|---:|
|プロセス最大RSS KiB|63368 (63300–63544)|61320 (61320–61456)|
|合計 ms|370.454 (350.499–405.200)|362.434 (344.072–378.259)|
|件/秒|1415256|1446573|
|グループ時間の下側中央値 µs|43790|44107|
|グループ最大 µs|55748|52887|

![最大RSS](measurements/wal-compact-rss.svg)
![合計時間](measurements/wal-compact.svg)

最大RSSの中央値は2 MiB減少。RSSは再オープンも含め /usr/bin/time で測定。合計時間は2.2%短縮したが分布が重なり、グループの下側中央値は悪化した。単件や通常サイズのキューにこの改善率は適用できない。Lean の compactOps は同じ入力と開始IDから同期後に復元した操作列が従来の列と一致することを自然数上で証明。実機の同期成功は引き続き前提。

### 193　離れた複数区間の MVCC 競合検証

[変更 69b9c74](https://github.com/YoshiakiNishimura/persist-collections/commit/69b9c74162dca1dd82023efb9cbc35687c8b51fe) と 3001692 に同じ計測コードを適用。Claude と協議し、点指定のない疎な区間列を、未処理の履歴ブロックに対する二分探索で順に絞る。複数区間にまたがるブロックは初回に全条件と照合する。密な条件や点との混在では全走査を維持。索引の CRC と境界検査は共通。

WSL ネイティブ領域 release、WIDE_DELTA=1 RANGE_DELTA=1 MULTI_DELTA=1、delta_index_io。空の版に対し、8192間隔の奇数15個を各1点の閉区間として、さらに131073のみ、または131072〜131073を逆順に指定。偶数131,072件を1世代に追加後、VersionHistory、キャッシュ無効、4スレッドで64件の読み取り専用取引を検証。ビルド終了後に7組交互測定。中央値（最小〜最大）を示す。

|結果|合計 ms 旧→新|検証/秒|p50 µs|p95 µs|
|---|---|---|---|---|
|[競合なし](measurements/multi-range-false.csv)|21.238 (20.406–21.786) → 20.489 (19.380–22.768)|3013 → 3124|823 → 776|1269 → 1274|
|[全件競合](measurements/multi-range-true.csv)|20.777 (20.283–25.853) → 19.811 (17.974–21.300)|3080 → 3231|789 → 753|1234 → 1265|

![競合なし](measurements/multi-range-false.svg)
![競合あり](measurements/multi-range-true.svg)

合計は3.5%、4.6%短縮したが、両条件でp95は悪化。syscr は1,412回で同じ。再試行や更新確定は計測外。Lean の rangesExact は区間の開始順と各二分探索の分割条件の下で、選択列が全件フィルタと順序・重複度まで一致することを示す。Rust の分割位置は全走査との比較テストで確認した。

### 194　読み取り窓をまたぐレコードの重複読み込みを削減

[変更 4c9b480](https://github.com/YoshiakiNishimura/persist-collections/commit/4c9b48002dcfd145b5d4a590f80f42539ea5dff3) と 73a3a9f を比較。Claude と協議し、同じ版の窓の末尾に残ったレコード断片を先頭に移し、続きだけを読み込む。短い読み込みでは実際に取得した分のみ加算。失敗時には窓を無効にして通常の読み取りに戻る。Lean の carryTail は固定されたバイト列上で、新旧の断片を連結した結果が同じ長さの連続読み取りと一致することを示す。

WSL ネイティブ領域、release の grow_scan fixed、1,600万件、プロセス仮想メモリ上限32 MiB、アプリのページキャッシュ無効、OSキャッシュ暖機済み。各版で4,096件の範囲を256回、全キー・値を照合。7組交互測定の中央値（最小〜最大）。

|窓|rchar バイト 旧→新|合計 ms 旧→新|走査/秒|p95 µs|
|---|---|---|---|---|
|[1 KiB](measurements/carry-1-4096.csv)|12913242 → 12211625|14.427 (13.931–15.837) → 14.892 (14.461–15.209)|17745 → 17191|70.05 → 70.12|
|[16 KiB](measurements/carry-16-4096.csv)|14714459 → 14662249|13.448 (12.901–19.062) → 13.451 (12.942–13.991)|19037 → 19032|63.57 → 65.67|

![1 KiBの読み取り量](measurements/carry-1-bytes.svg)
![16 KiBの読み取り量](measurements/carry-16-bytes.svg)
所要時間の比較図は [1 KiB](measurements/carry-1-4096.svg) と [16 KiB](measurements/carry-16-4096.svg) を参照。

プロセス読み取り量は5.4%、0.35%減少。syscr はそれぞれ15,397回、6,116回のまま。物理I/Oの削減は未確認。メモリ内コピーも発生し、1 KiBの時間は3.2%悪化、16 KiBはほぼ横ばいで、高速化は確認できなかった。

### 195　適応型 GC の統計収集でディレクトリを再利用

[変更 8710d87](https://github.com/YoshiakiNishimura/persist-collections/commit/8710d87917c406a0b5e926ef0887d96923bbc71a) と 2fed97b に同一の計測コードを適用。Claude と協議し、Linux では排他ロック中に履歴ディレクトリを一度開き、各ファイルのサイズを相対名で調べる。追加のファイル記述子を取得できない場合や他OSではパスのバッファを再利用する。両経路ともリンクを追わず、通常ファイルに限定する。削除判定と同期処理は変更なし。

WSL ネイティブ領域 release、GC_ADAPTIVE=1、retained_gc_latency、世代0を保持する読者1件、空の模擬差分、削除0件。暖機1回後に32回連続で tick を実行。各回で件数・バイト数・ピン数・保護状態を確認した。7組交互測定の中央値（最小〜最大）。

|差分数|32回合計 ms 旧→新|回/秒|p50 µs|p95 µs|
|---|---|---|---|---|
|[2048](measurements/gc-relative-2048.csv)|57.324 (51.897–75.785) → 38.510 (36.301–40.734)|558 → 831|1681 → 1111|2730 → 1519|
|[8192](measurements/gc-relative-8192.csv)|282.160 (263.046–327.161) → 213.651 (205.964–220.767)|113 → 150|8689 → 6656|10024 → 7859|

![2048件](measurements/gc-relative-2048.svg)
![8192件](measurements/gc-relative-8192.svg)

合計時間は32.8%、24.3%短縮。ファイル数に比例する走査は残る。削除を伴う運用や他OSの効果は未測定。Lean の relativeSample は両方式で同じファイルサイズが観測され、同じ実測値を制御器へ渡した場合の入力と判断の一致を示す。OSの動作や実時間の一致は前提外で、Rustでは非ゼロサイズ・リンク・欠落を両経路で照合した。

### 196　同じ葉に入るキーをまとめて検索する

[変更 83a57c8](https://github.com/YoshiakiNishimura/persist-collections/commit/83a57c83928dfd0d53330382e6ec4f42221795ef)。Claude と協議し、読み取りセッションに get_sorted_batch(&keys) を追加。昇順（重複可）のキーを受け取り、各段の次の境界キーで対象を絞る。同じ葉に入る部分は1回のデコードで検索し、次の葉ではルートから再開する。入力順・重複・欠落分の None を保持。降順を含む入力は探索前に InvalidInput を返す。

WSL ネイティブ領域 release の sorted_get。同一バイナリで従来の get の反復と一括検索を比較。Postcard、整数キー131,072件、枝だけをキャッシュ（1,024ページ、1 MiB）。暖機後に整列済み4,096キーを32回検索し、結果配列を全件照合。7組交互測定の中央値（最小〜最大）。p95は4,096件単位。整列コストは含まない。

|入力|合計 ms 反復→一括|検索キー/秒|p95 µs|ページミス|
|---|---|---|---|---|
|[連続](measurements/batch-get-1.csv)|47.574 (47.172–53.987) → 3.734 (3.635–3.923)|2755140 → 35101485|1726 → 135|131072 → 8192|
|[32刻み](measurements/batch-get-32.csv)|54.216 (53.732–59.069) → 57.596 (56.345–65.216)|2417600 → 2275726|1893 → 2106|131072 → 131072|

![連続](measurements/batch-get-1.svg)
![32刻み](measurements/batch-get-32.svg)

連続入力でスループットは12.7倍。32刻みでは葉を共有できず合計時間が6.2%増加した。Lean の batchExact は各部分の葉が単件検索と同じ結果を返す前提で連結結果の一致を示す。境界による振り分けは Rust で単件検索と照合し、空集合、重複、欠落、キャッシュ追い出しも検査した。

### 197　Undo Journal のローカル複製を並行して同期

[変更 817e0db](https://github.com/YoshiakiNishimura/persist-collections/commit/817e0dbc283bea33d84374b4661994e2d3f0461e) と aeee659 を比較。Claude と同期順序を検討し、Unix の共通退避処理で一時領域に全コピーを書いてから各 sync_all を並行実行する。3コピーは補助スレッド2本、5コピーは4本。起動失敗時はその場で同期する。全コピーの同期成功後にディレクトリを同期・公開し、その後で本体を更新する。多数決は復旧時だけに使い、公開条件は緩めていない。分散複製の応答は扱わない。

WSL ネイティブ領域、release、frame_io_latency、IndexedWal、JSON、Rebuild、既定の3コピー。1件16 KiB、暖機後に64回確定し再オープン後の全IDと値を照合。7組交互測定の中央値（最小〜最大）。p50・p95は確定単位。

|件/確定|合計 ms 旧→新|件/秒|p50 µs|p95 µs|
|---|---|---|---|---|
|[1](measurements/undo-parallel-1.csv)|556.228 (499.965–583.395) → 474.521 (435.334–589.017)|115.1 → 134.9|8292 → 7172|10379 → 9092|
|[16](measurements/undo-parallel-16.csv)|596.397 (570.464–659.541) → 517.970 (501.751–596.411)|1717 → 1977|9016 → 7855|11443 → 10239|

![単件](measurements/undo-parallel-1.svg)
![16件](measurements/undo-parallel-16.svg)

単件14.7%、16件13.2%短縮。syscw は各256回。単件の最も遅い回は悪化。追加のファイル記述子とスレッドが必要で、他のファイルシステムや5コピーの性能は未測定。別試行で全コピー書き込み後に直列同期した案は単件555.415→572.235 ms、16件612.209→598.957 msで不採用（[単件図](measurements/undo-sync-1.svg)・[CSV](measurements/undo-sync-1.csv)、[16件図](measurements/undo-sync-16.svg)・[CSV](measurements/undo-sync-16.csv)）。

Lean の syncOrder は全スロットが過不足なく完了する前提で全成功判定が完了順に依存しないことを、privateStage は準備中に旧版が読めることを示す。実スレッドの合流とOSの永続化はモデル外。Rust では3・5コピーそれぞれの同期にエラーを注入し、失敗時に退避先が公開されないことを確認。

### 198　点指定と範囲指定が混在する MVCC 検証

[変更 858d25c](https://github.com/YoshiakiNishimura/persist-collections/commit/858d25c6e6ffa00df7c3c59e637bb70377c21fee) と 408b97b を同一の計測コードで比較。Claude と協議し、疎な条件では点を単一キーの閉区間として、統合済みの区間と開始順に読み出す。キーは複製せず、履歴ブロックの選択だけに使用する。同一ブロックに複数条件が当たっても一度だけ読み、従来の判定でキーを照合する。密な条件は従来どおり全走査する。

WSL ネイティブ領域 release、delta_index_io で WIDE_DELTA、RANGE_DELTA、MULTI_DELTA、MIXED_DELTA をすべて1に設定。VersionHistory、キャッシュ無効、空の版に8点・8区間を指定後、偶数131,072件を1世代に追加。最後の区間は競合なしが131073のみ、競合ありが131072〜131073。4スレッドで読み取り専用取引64件を検証。ビルド後に7組交互測定した中央値（最小〜最大）。

|結果|合計 ms 旧→新|検証/秒|p50 µs|p95 µs|
|---|---|---|---|---|
|[競合なし](measurements/mixed-range-false.csv)|22.823 (21.715–23.550) → 21.194 (19.956–22.396)|2804 → 3020|861 → 742|1372 → 1325|
|[全件競合](measurements/mixed-range-true.csv)|23.015 (21.434–24.820) → 19.553 (19.100–33.692)|2781 → 3273|829 → 741|1463 → 1174|

![競合なし](measurements/mixed-range-false.svg)
![全件競合](measurements/mixed-range-true.svg)

合計時間は7.1%、15.0%短縮。全件競合の最も遅い回は33.692 msに悪化した。syscr は全条件1,412回。再試行や更新確定は計測外。Lean の mixedExact は2列の各要素を順に消費し、区間順と分割条件を満たす場合に、全件フィルタと同じブロック列になることを証明。Rust 側は同じ開始位置や重複を含む85通りを全走査と照合した。

### 199　B+木の大規模走査で2つの読み取り窓を使う

[変更 ca29bf3](https://github.com/YoshiakiNishimura/persist-collections/commit/ca29bf30c571636fe9d629bad87cbfbda9f14d09)。Claude と協議し、try_visit_range_dual を追加。連続する葉と、その途中で必要になる枝などの読み取りを分ける。補助窓は非連続の葉も扱い、対象が収まらない場合は従来の読み取りに戻る。補助窓0で従来の単一窓を選べる。既定のAPIは変更なし。

WSL ネイティブ領域 release、range_io.py --dual。プロセス仮想メモリ上限32 MiB、アプリのページキャッシュ無効、整数1,600万件、100万件ずつ16区間を順不同に走査して全件照合。主窓256 KiBのまま補助窓を0から16 KiBへ変更。試験ファイルだけに毎回 DONTNEED を要求した条件と全件暖機後の条件を各7組交互測定。中央値（最小〜最大）。

|条件|合計 ms 単一→二窓|万件/秒|区間中央値 ms|先頭到着p99 µs|
|---|---|---|---|---|
|[破棄要求](measurements/dual-cold.csv)|231.288 (223.520–240.589) → 221.529 (213.709–231.680)|6918 → 7223|13.718 → 13.535|807 → 987|
|[暖機済み](measurements/dual-warm.csv)|181.010 (170.548–194.316) → 162.517 (160.076–176.770)|8839 → 9845|11.259 → 10.169|16.6 → 26.1|

![破棄要求](measurements/dual-cold.svg)
![暖機済み](measurements/dual-warm.svg)

合計時間は4.2%、10.2%短縮。両条件で syscr は67,318→8,742回。物理ディスクの読み取り回数は未計測。補助窓分のメモリを追加し、先頭到着p99（16区間の最大）は悪化した。Lean の dualWindow は同じ固定ファイルの異なる位置から読み込んだ窓で同一アドレスの読み取り結果が一致することを示す。短い窓や0指定を含めRustで全件照合した。

### 200　履歴を保護するピンの確認と削除にディレクトリを再利用

[変更 0cf6b00](https://github.com/YoshiakiNishimura/persist-collections/commit/0cf6b00d652392c1d9247cbb93976b6888632a56) と 5d12468 を比較。Claude と協議し、Linux では最初のピン確認時に開いたディレクトリを openat・unlinkat と適応型の統計採取で共有する。ディレクトリを開けない場合や他のOSは従来のパス指定を使う。排他ロック中に全ピンを調べ、削除を先送りしたものも次回再確認する。最古世代の更新や世代の妥当性検査は省略しない。

WSL ネイティブ領域 release、PIN_PAIR=1、history_latency の abandoned_pins。差分なし、未使用の模擬ピン1,024個、Watermark。全件を1回で削除する条件と、128件ずつ8回で削除する条件を7組交互に測定した中央値（最小〜最大）。各回の最古世代が空で最後に全ピンが消えることを確認した。

|削除単位|合計 µs 旧→新|ピン/秒|初回 µs|各試行の最大 µs|
|---|---|---|---|---|
|[全件](measurements/pin-relative-all.csv)|7412 (7061–8784) → 6995 (6329–9656)|138154 → 146390|7412 → 6995|7412 → 6995|
|[128件](measurements/pin-relative-paced.csv)|23511 (21366–28318) → 22657 (21020–35365)|43554 → 45196|4183 → 3934|4454 → 4383|

![全件](measurements/pin-relative-all.svg)
![128件](measurements/pin-relative-paced.svg)

合計の中央値は5.6%、3.6%短縮。両条件とも最も遅い試行は悪化した。分割時も残りのピンを毎回開くため総作業量は多い。実行中の取引と混在した長時間負荷への効果は未確認。Lean の relativeCleanup は両経路で同じロック状態を観測する前提で削除候補列が一致し、使用中の世代を含まないことを示す。

### 201　整列済みキーの一括検索を共通の祖先から再開

[変更 b1b8b90](https://github.com/YoshiakiNishimura/persist-collections/commit/b1b8b90) と e53a5eb を比較。第196節の32刻みでの遅延を受け、Claude と協議して get_sorted_batch を変更。子の境界で分けた残りのキーについて、親のリンクと入力の終端位置だけをスタックに保存する。次の探索は最も近い未処理の祖先から再開する。キャッシュから追い出された場合も同じ版から読み直し、境界を検査する。

WSL ネイティブ領域 release、sorted_get batch、Postcard、整数131,072件、枝のみ1,024ページ・1 MiB。暖機後、整列済み4,096キーを32回、全件照合。7組交互測定の中央値（最小〜最大）。p95は4,096件単位。

|入力|合計 ms 旧→新|キー/秒|p95 µs|キャッシュヒット回数|
|---|---|---|---|---|
|[連続](measurements/resume-get-1.csv)|3.959 (3.692–4.226) → 3.294 (3.120–3.597)|33106698 → 39788224|163 → 112|32768 → 8768|
|[32刻み](measurements/resume-get-32.csv)|56.325 (55.030–63.044) → 46.772 (45.129–49.439)|2327048 → 2802331|2015 → 1618|524288 → 148544|

![連続](measurements/resume-get-1.svg)
![32刻み](measurements/resume-get-32.svg)

合計は16.8%、17.0%短縮。ヒット数の減少は上位ページの探索自体を省いたためで、ミスはそれぞれ8,192回、131,072回のまま。別途同じ新版で単件 get の反復と一括を7組比較した。[連続](measurements/resume-direct-1.svg)は47.390→3.398 ms（[CSV](measurements/resume-direct-1.csv)）、[32刻み](measurements/resume-direct-32.svg)も55.520→47.660 ms（[CSV](measurements/resume-direct-32.csv)）となり、後者で反復より14.2%短縮。整列時間や長いキーの複製費用は含まない。

Lean の resumeExact は各子に割り当てる接頭部分で親と子の検索結果が一致する前提で、再開を繰り返しても入力順・重複・欠落が保存されることを示す。Rust の境界計算とスタック操作は、5種類の間隔とキャッシュ無効・1ページ・枝のみで単件検索と照合した。

### 202　WAL の追記とセクター退避で同じファイルを使う

[変更 1671c17](https://github.com/YoshiakiNishimura/persist-collections/commit/1671c17) と 153821b を比較。Claude と協議し、Unix の WAL 追記ごとにログを読み書き用に一度開く。退避には位置指定読み取りを使い、末尾の修復には同じファイルから取得した長さを使う。書き込み間で記述子を持ち越さない。排他ロック、ディレクトリ同期、退避の公開、ログ同期、退避の撤去の順序を維持した。

WSL ネイティブ領域 release、frame_io_latency、IndexedWal、JSON、Rebuild、退避3コピー。16 KiBの文字列を単件または16件単位で暖機後64回確定。再オープンして全IDと値を照合した。7組交互測定の中央値（最小〜最大）。p50・p95は確定単位。

|件/確定|合計 ms 旧→新|件/秒|p50 µs|p95 µs|
|---|---|---|---|---|
|[1](measurements/wal-fd-1.csv)|494.581 (459.857–555.836) → 477.667 (423.472–758.075)|129.4 → 134.0|7445 → 7205|9592 → 10118|
|[16](measurements/wal-fd-16.csv)|555.237 (490.666–623.601) → 502.190 (481.162–535.257)|1844 → 2039|8166 → 7728|10243 → 9638|

![単件](measurements/wal-fd-1.svg)
![16件](measurements/wal-fd-16.svg)

合計の中央値は単件3.4%、16件9.6%短縮。単件p95と最も遅い試行は悪化。syscw は全条件256回で、同期や実行環境のばらつきがあり、時間差をすべてファイル操作の削減に帰せない。Lean の sharedCapture は確定範囲内の退避に未確定の末尾が混入しないことを証明。Rust では位置の保持、短すぎるログの拒否、余分な末尾を除いた復旧を検査した。ロック外からのファイル置換は対象外。

### 203　複数世代をまたぐ MVCC 検証でバッファを再利用

[変更 d87e0fa](https://github.com/YoshiakiNishimura/persist-collections/commit/d87e0fa) と 700eeea を比較。Claude と協議し、1回の検証中に容量64 KiB以下の作業バッファを世代間で再利用する。新しい世代の読み取り前に長さを0に戻し、ファイル位置は引き継がない。Linux では2世代以上離れているときに履歴ディレクトリを一度開き、相対名で差分を開く。この経路はシンボリックリンクを拒否する。CRC、世代、索引境界の検査を維持した。

WSL ネイティブ領域 release、history_latency の delta_index_io（追加の環境変数なし）、VersionHistory、キャッシュ無効。空の版でキー1または0を読んだ後、キー0を64世代更新。4スレッドで読み取り専用取引64件を検証し、各結果を照合した。7組交互測定の中央値（最小〜最大）。

|結果|合計 ms 旧→新|検証/秒|p50 µs|p95 µs|
|---|---|---|---|---|
|[競合なし](measurements/history-reuse-false.csv)|11.670 (10.084–15.003) → 11.006 (8.871–12.339)|5484 → 5815|394 → 341|717 → 743|
|[全件競合](measurements/history-reuse-true.csv)|13.777 (12.212–17.413) → 12.231 (10.060–25.967)|4646 → 5233|494 → 411|994 → 811|

![競合なし](measurements/history-reuse-false.svg)
![全件競合](measurements/history-reuse-true.svg)

合計時間は5.7%、11.2%短縮。競合なしのp95と全件競合の最も遅い試行は悪化した。syscr は各条件で8,452回、12,548回のまま。2つの変更の個別寄与は未測定。Lean の scratchJournal は完全に読めた有効部分だけを渡す前提で、余剰領域の古い内容に依存せず各世代のデコード結果が一致することを示す。OSのパス解決は証明対象外。

### 204. 最初の葉を読むまで副窓の先読みを遅らせる

f3e07b0 → [f106cf0](https://github.com/YoshiakiNishimura/persist-collections/commit/f106cf09a9bea2825958b992a02fa0ec7f3e085d)。最初の降下では必要なページだけを読み、葉の到着後に副窓を使う。両方のバッファは先に確保する。

WSL ネイティブ release、range_io dual 256（主窓256 KiB、副窓16 KiB）、Postcard 1,600万件、アドレス空間32 MiB、アプリのページキャッシュ無効。全キー・値を検査。cold は対象ファイルに DONTNEED を依頼、warm は事前走査。交互7組の中央値、括弧内は最小–最大。図は各走査の先頭行までの p99（16走査では最大値）。

|条件・件数×走査|先頭 p99 µs 前→後|合計 ms 前→後|万件/秒 前→後|生データ|
|---|---:|---:|---:|---|
|warm 100×256|25.925→8.792|10.111 (9.412–10.795) → 9.408 (8.397–10.961)|253→272|[CSV](measurements/defer-warm100.csv)|
|cold 100×256|830.210→824.972|209.097 (202.861–248.819) → 215.155 (201.432–250.006)|12.24→11.90|[CSV](measurements/defer-cold100.csv)|
|warm 100万×16|27.398→14.055|164.676 (160.652–170.160) → 163.431 (160.232–168.402)|9716→9790|[CSV](measurements/defer-warm1000000.csv)|
|cold 100万×16|1248.717→1020.965|227.848 (219.046–252.537) → 220.065 (216.354–249.839)|7022→7271|[CSV](measurements/defer-cold1000000.csv)|

warm の先頭 p99 は短距離で66.1%、長距離で48.7%短縮。cold 短距離の総時間は2.9%増加し、試行間の幅も大きい。Lean の deferredTrace は不変ファイル上の同一アドレス列で読み幅の選択が結果を保つことを示す。OS の先読み挙動は対象外。

![短距離 warm](measurements/defer-warm100.svg)
![短距離 cold](measurements/defer-cold100.svg)
![長距離 warm](measurements/defer-warm1000000.svg)
![長距離 cold](measurements/defer-cold1000000.svg)

### 205. Linux の履歴 GC でディレクトリを再利用

d8044bb → [c4e1924](https://github.com/YoshiakiNishimura/persist-collections/commit/c4e1924b6b305258ab43021081f18fe074c8ca78)。排他ロック中に同じディレクトリを基準に delta を statat・unlinkat する。削除直前の通常ファイル検査、リンク追跡禁止、保護判定、同期を維持。ディレクトリを開けない場合は従来のパス処理を使う。

WSL ネイティブ release、GC_BULK=1、history_latency の orphan_delta_budget、前後交互7組。空の孤立 delta 8,192件、読者なし。Watermark で毎回512件を4回ずつ回収し、残存世代を全件確認。各列は7試行の中央値、括弧は最小–最大。

|開始件数・keep|4回合計 ms 前→後|4回中の最大 ms 前→後|件/秒 前→後|生データ|
|---|---:|---:|---:|---|
|8192・0|24.262 (22.873–27.403) → 21.853 (19.891–23.043)|8.130→7.254|84412→93717|[CSV](measurements/delta-relative0.csv)|
|6144・8|19.541 (17.461–29.090) → 17.476 (16.958–18.606)|5.867→4.935|104805→117189|[CSV](measurements/delta-relative8.csv)|

合計時間は順に9.9%、10.6%短縮。後半は同じディレクトリの続きで、keep 単独の効果は比較できない。実データの解放や長期競合時の遅延は未測定。Lean の relativeUnlink はサイズ取得と削除の成功・エラーが一致する条件で抽出済み処理の結果が保存されることを示す。OS の名前解決は仮定に残る。

![前半](measurements/delta-relative0.svg)
![後半](measurements/delta-relative8.svg)

### 206. 近いキーを続けて読む local_lookup

680a750 → [db6a52d](https://github.com/YoshiakiNishimura/persist-collections/commit/db6a52ded71cb5afc33742e15725e16135ad0ff2)。同じ版のセッションで `let mut lookup = view.local_lookup();` として `lookup(&key)?` を繰り返す。直前の葉の下限と全祖先から得た上限の内側だけ葉から再開。ページ本体を別途保持せず、再読み込み・境界検査は通常経路を使う。通常の get は変更なし。

WSL release、tools/bench の local_keys（旧版は lookup を `|key: &_| view.get(key)` に置換）。Postcard、16,384件、全ページを暖機、8192ページ・16 MiB 上限、32周524,288回、全件照合、追加ミスなし。交互7組の中央値（最小–最大）。遅延は周ごとの平均の中央値。

|歩幅・キー|合計 ms 前→後|ns/件 前→後|百万件/秒 前→後|生データ|
|---|---:|---:|---:|---|
|1・u64|29.216 (28.808–30.741) → 10.212 (9.990–11.151)|54.29→19.30|17.94→51.34|[CSV](measurements/local-1-0.csv)|
|1・64桁文字列|96.282 (92.338–102.672) → 34.574 (33.494–43.252)|180.12→64.57|5.45→15.16|[CSV](measurements/local-1-64.csv)|
|7919・u64|34.853 (33.928–37.238) → 35.387 (32.892–37.132)|65.26→65.66|15.04→14.82|[CSV](measurements/local-7919-0.csv)|
|7919・64桁文字列|145.359 (129.421–154.968) → 162.099 (148.524–185.407)|259.03→298.20|3.61→3.23|[CSV](measurements/local-7919-64.csv)|

連続時はキャッシュ参照が2,097,152→622,682回で総時間は65.0%、64.1%短縮。分散時は境界の複製などで最大11.5%増えたため明示選択。Lean の upperFences と localResume は有限自然数キーで上限の交差と再開の等価性を示す。区間内で同じ葉に到達することは前提で、Rust クロージャの自動抽出は対象外。

![連続数値](measurements/local-1-0.svg)
![連続文字列](measurements/local-1-64.svg)
![分散数値](measurements/local-7919-0.svg)
![分散文字列](measurements/local-7919-64.svg)

### 207. WAL の追加待ちを前回のグループ件数で切り上げる

ea49f5d → [7855ae7](https://github.com/YoshiakiNishimura/persist-collections/commit/7855ae782e563262729b969ac74d4be6c9bb8991)。serve_adaptive → 任意選択の serve_demand。到着済みは従来どおり上限まで受け取り、前回が複数件ならその件数に達した時点で追加待ちだけを終了。急増時は同期回数が増え得る。ローカル同期と応答順序、失敗時の扱いは共通。分散複製は含まない。

WSL release、wal_queue の window_wal_latency、WAL_POLICY=adaptive/demand、WAL_WAIT_US=200/2000。JSON、上限16、各クライアントは同期的に16件を単件投入し、再オープン後に全応答を照合。交互7組の中央値（最小–最大）。総時間にはスレッド起動と終了を含む。p99 は16件では最大値。

|待ち上限 µs・人数|合計 ms 前→後|件/秒 前→後|応答 p99 ms 前→後|生データ|
|---|---:|---:|---:|---|
|200・1|118.786 (99.709–140.100) → 112.087 (106.159–118.983)|134.7→142.7|9.062→9.400|[CSV](measurements/demand-200-16.csv)|
|200・8|120.259 (108.196–145.702) → 118.170 (112.623–134.118)|1064.4→1083.2|9.050→8.759|[CSV](measurements/demand-200-128.csv)|
|2000・1|118.699 (107.169–176.573) → 124.372 (110.416–134.109)|134.8→128.6|9.231→10.002|[CSV](measurements/demand-2000-16.csv)|
|2000・8|160.627 (149.575–173.303) → 121.742 (104.629–235.085)|796.9→1051.4|12.525→10.435|[CSV](measurements/demand-2000-128.csv)|

8人・2 ms の総時間中央値は24.2%短縮したが最遅試行は悪化。200 µs の差は小さい。1人では切り上げ条件が成立せず、差を改善と解釈しない。Lean の demandDrain は追加受信数が残枠内という前提で上限と FIFO 順を証明。OS のタイミングは対象外。

![200 µs 1人](measurements/demand-200-16.svg)
![200 µs 8人](measurements/demand-200-128.svg)
![2 ms 1人](measurements/demand-2000-16.svg)
![2 ms 8人](measurements/demand-2000-128.svg)

### 208. MVCC の点読み集合を変更キーと同じ順に進める

945a6cf → [9dd1aac](https://github.com/YoshiakiNishimura/persist-collections/commit/9dd1aac)。点読みが2件以上かつブロック数以下のとき、世代ごとに昇順カーソルを作り、変更キーより小さい点だけを飛ばす。履歴の順序・境界・チェックサム検査は維持。範囲判定と世代間の変更の相殺も従来どおり。

WSL release、Postcard、history_latency の delta_index_io に WIDE_DELTA=1 SPARSE_DELTA=1 STRIDED_POINTS=1。空の版で奇数キー1,024点と判定用1点を読み、その後に偶数キー131,072件を一括追加。4スレッドで64件の読み取りトランザクションを確定検査。交互7組の中央値（最小–最大）。競合時は全件が WouldBlock を返すことを検査。

|条件|合計 ms 前→後|検査/秒 前→後|p95 ms 前→後|生データ|
|---|---:|---:|---:|---|
|競合なし|202.712 (196.831–207.803) → 171.838 (171.173–184.267)|315.7→372.4|12.830→10.753|[CSV](measurements/cursor-false.csv)|
|競合あり|204.291 (197.014–209.376) → 176.072 (171.801–179.247)|313.3→363.5|12.752→11.119|[CSV](measurements/cursor-true.csv)|

総時間は15.2%、13.8%短縮。読み取り呼び出し数の中央値は各条件で不変。競合時の数値は再試行を含む書き込み成功率ではない。Lean の pointCursor は整列済み自然数列で現在の一致判定と以後の所属判定の保存を証明。Rust のイテレータ実装との対応は仮定に残る。複数世代の巻き戻し忘れは回帰テストでも検査。

![競合なし](measurements/cursor-false.svg)
![競合あり](measurements/cursor-true.svg)

### 209. 二つの読み取り窓と段階的な先読み

57daa2a → [9ede30d](https://github.com/YoshiakiNishimura/persist-collections/commit/9ede30d4a2ece83662d6b9422a4469db06defa33)。新しい try_visit_range_streaming は葉を最大4 KiBから読み、連続時に倍増し、上限に達すると Linux で次の窓を WILLNEED で先読み依頼する。枝などの読み取りは別の窓を使用。

WSL ネイティブ release、同一バイナリの range_io dual → stream、主窓上限256 KiB・副窓16 KiB。Postcard 1,600万件、プロセスのアドレス空間32 MiB、アプリキャッシュ無効、全キーと値を照合。cold は各試行前に対象ファイルへ DONTNEED、warm は全体走査後。OS キャッシュ量は制限していない。交互7組の中央値（最小–最大）。

|件数×走査|合計 ms 前→後|百万件/秒 前→後|先頭行 p99 µs 前→後|生データ|
|---|---:|---:|---:|---|
|cold 100×256|223.031 (211.728–251.064) → 116.773 (95.914–149.297)|0.115→0.219|855.4→600.8|[CSV](measurements/stream-cold100.csv)|
|warm 100×256|8.226 (7.842–8.839) → 1.578 (1.458–1.621)|3.11→16.23|7.87→10.72|[CSV](measurements/stream-warm100.csv)|
|cold 100万×16|211.626 (198.916–217.062) → 204.565 (200.382–230.195)|75.60→78.21|790.4→807.2|[CSV](measurements/stream-cold1000000.csv)|
|warm 100万×16|152.663 (150.764–160.728) → 160.558 (155.169–164.688)|104.81→99.65|15.33→19.02|[CSV](measurements/stream-warm1000000.csv)|

短距離は総時間が47.6%、80.8%短縮。短距離では通常、先読み依頼の上限に届かない。長距離は読み取り呼び出しが8,742→8,822回に増え、warm の総時間は5.2%増加。長距離の先頭 p99 は16回中の最大値。複合方式の比較であり、ヒント単独の効果は未分離。Lean の streamWindow は不変なバイト列上のレコード一致と先読み範囲の上限を確認する。

![短距離 cold](measurements/stream-cold100.svg)
![短距離 warm](measurements/stream-warm100.svg)
![長距離 cold](measurements/stream-cold1000000.svg)
![長距離 warm](measurements/stream-warm1000000.svg)

### 210. Linux の履歴 GC でファイル名をバッファから直接読む

bb0c3e5 → [0e338f8](https://github.com/YoshiakiNishimura/persist-collections/commit/0e338f8cc944ac6f7eff30b35adf3e28c6f0d313)。32 KiB の RawDir バッファを使い、通常の delta と pin は名前を複製せず世代番号に変換。列挙用ディレクトリを pin の確認・削除と delta の確認・削除にも使用。種類が不明な項目はリンクを追わずに再確認する。Linux 以外は read_dir を維持。

WSL ネイティブ release、history_latency の retained_gc_latency。世代0の読者1人が保持中の空ファイル、Watermark、回収上限16件。暖機1回後に32回実行し、削除ゼロと読者の確定を検査。前後交互7組の中央値（最小–最大）。

|ファイル数|合計 ms 前→後|回/秒 前→後|1回の中央値 µs 前→後|32回中の最大 µs 前→後|生データ|
|---|---:|---:|---:|---:|---|
|2048|13.308 (12.684–14.764) → 10.711 (10.116–13.264)|2405→2988|393→319|607→489|[CSV](measurements/borrowed-2048.csv)|
|8192|50.487 (49.236–52.627) → 40.630 (38.658–44.590)|634→788|1525→1215|2418→1772|[CSV](measurements/borrowed-8192.csv)|

総時間は両条件で約19.5%短縮。削除が発生する負荷の速度と長時間運転時の遅延は未評価。孤立履歴の回収は別テストで確認した。Lean の directoryChunks は同じ項目と分類結果を観測した場合にバッファ分割が候補列を変えないことを示す。OS の列挙自体は前提。複数バッファにまたがる列挙、リンク、ディレクトリ、UTF-8 でない名前は Rust テストで確認。

![2048件](measurements/borrowed-2048.svg)
![8192件](measurements/borrowed-8192.svg)

### 211. 大きなセッションキャッシュで葉も直接参照する

cade5d6 → [0585a33](https://github.com/YoshiakiNishimura/persist-collections/commit/0585a33061d6b3f8c7385335707c16f59f9c5819)。CachePolicy::All で上限が2,048ページ以上かつ1 MiB以上のとき、枝と葉が2,048個のスロットを共用する。アドレスが衝突した場合は従来のマップに格納し、FIFO 順と境界検査を維持する。スロットの管理用メモリは符号化ページのバイト予算とは別に必要。

WSL ネイティブ release、cached_keys、Postcard、16,384件、上限8,192ページ・16 MiB。全件暖機後に歩幅7,919で32周、計524,288回 get。全件照合し、両実装とも追加ミスなし、ヒット2,097,152回。交互7組の中央値（最小–最大）。遅延は周ごとの平均の中央値。

|キー|合計 ms 前→後|百万件/秒 前→後|ns/件 前→後|生データ|
|---|---:|---:|---:|---|
|u64|34.381 (33.310–36.476) → 26.930 (26.405–27.925)|15.25→19.47|63.95→50.35|[CSV](measurements/direct-0.csv)|
|64桁文字列|138.092 (133.298–154.757) → 132.022 (122.972–139.703)|3.80→3.97|251.42→237.33|[CSV](measurements/direct-64.csv)|

総時間の中央値は数値で21.7%、文字列で4.4%短縮。文字列は試行間の幅が重なる。初期化・ミスが多い負荷は未測定。Lean の directTable_eq は各常駐ページが固定版と整合する前提で任意のスロット選択と衝突時の読み取り結果を証明。枝と葉の衝突時の退去順と容量は Rust テストで確認した。

![数値](measurements/direct-0.svg)
![文字列](measurements/direct-64.svg)

### 212. WAL の名前が変化しない区間でディレクトリの重複同期を省く

4513877 → [606b930](https://github.com/YoshiakiNishimura/persist-collections/commit/606b930d6f8a0ac757ce5648be9b3adc7030632d)。Unix の排他書き込みではログ名と Undo 公開を先にそれぞれ同期する。追記後のログ本体の sync_all（長さを含む）と Undo 退役後の親ディレクトリ同期を維持し、その間の名前変更前のディレクトリ同期を1回省いた。非 Unix は従来からこの呼び出しは何もしない。

WSL ネイティブ release、index_recovery の frame_io_latency、JSON、16 KiB 文字列、暖機後に64回、各試行後に再オープンして全 ID・値を検査。交互7組の中央値（最小–最大）。p95 は1グループの応答時間。

|件数/回|合計 ms 前→後|件/秒 前→後|p95 ms 前→後|生データ|
|---|---:|---:|---:|---|
|1|473.508 (438.913–507.615) → 462.063 (454.729–503.992)|135.2→138.5|8.942→8.550|[CSV](measurements/wal-stable-1.csv)|
|16|496.660 (448.784–525.620) → 490.008 (474.191–529.311)|2062→2090|9.240→9.137|[CSV](measurements/wal-stable-16.csv)|

総時間中央値の差は単件で−2.4%、16件で−1.3%。試行間のばらつきが大きく、安定した高速化は未確認。syscw は両方256回で、同期回数を表す指標ではない。

Lean の walStableNames は CrashFS の同期済み2エントリが不変なら、再同期の有無で後続処理の入力が同じことを示す。walProtocol も再検証。Rust テストでは有効な追記を同期した直後の未退役状態を再現し、旧版復旧・再試行・再オープンを確認した。実機の電源断や分散複製は対象外。

![単件](measurements/wal-stable-1.svg)
![16件](measurements/wal-stable-16.svg)

### 213. MVCC の範囲判定で世代ごとに区間を順に進める

698b755 → [32dcd13](https://github.com/YoshiakiNishimura/persist-collections/commit/32dcd13d4f3c68810048a5bbc80f05727c11966d)。統合後の区間数が2以上かつ変更ブロック数以下なら、変更キーより上端が小さい区間だけを読み飛ばす。上端と等しいキーは判定対象に残す。世代を移るたびに先頭から再開し、対象外の件数では従来の二分探索を使う。

WSL ネイティブ release、Postcard、history_latency の delta_index_io で WIDE_DELTA・RANGE_DELTA・MULTI_DELTA・STRIDED_RANGES を1に設定。空の版で32刻みの奇数4,095区間と競合判定用1区間を読み、その後に偶数キー131,072件を追加。4,096ブロックと同数の区間で切り替え境界を検査。4スレッド、64トランザクション、交互7組の中央値（最小–最大）。

|条件|合計 ms 前→後|検査/秒 前→後|p95 ms 前→後|生データ|
|---|---:|---:|---:|---|
|競合なし|384.600 (375.864–414.363) → 302.861 (298.063–422.818)|166.4→211.3|24.130→19.115|[CSV](measurements/interval-false.csv)|
|競合あり|384.606 (374.932–450.784) → 306.817 (300.941–517.384)|166.4→208.6|24.497→19.114|[CSV](measurements/interval-true.csv)|

総時間の中央値は順に21.3%、20.2%短縮したが、最遅試行は両条件で悪化。競合時は全件の WouldBlock を確認し、再試行は含まない。Lean の intervalCursor は下端順に並ぶ自然数区間について、現在と以後のキーの所属判定が保たれることを示す。変更キーが昇順であることは Rust のブロック検査に依存し、複数世代と端点は回帰テストでも確認した。

![競合なし](measurements/interval-false.svg)
![競合あり](measurements/interval-true.svg)

### 214. 範囲走査のバッファを呼び出し側で再利用

6734c29 → [21674d6](https://github.com/YoshiakiNishimura/persist-collections/commit/21674d612bdc0017393ae3dbf6e6d6951c38f928)。固定幅は `ScanBuffers::dual(256 * 1024, 16384)?`、段階的な先読みは `ScanBuffers::streaming(256 * 1024, 16384)?` を一度作り、`session.try_visit_range_buffered(&lo, &hi, &mut buffers, emit)?` に渡す。容量は固定し、走査ごとに両方の有効範囲をリセット。以前のバイトを安全消去する機能はない。

WSL ネイティブ release、range_io の dual → reuse と stream → grow を別々に比較。Postcard 1,600万件、プロセスのアドレス空間32 MiB、主窓上限256 KiB、副窓16 KiB。アプリキャッシュ無効、cold は対象ファイルに DONTNEED、warm は事前全走査。100件×256走査または100万件×16走査、全キーと値を照合。総時間には初回確保を含む。前後交互7組の中央値（最小–最大）。

|方式・件数|合計 ms 前→後|百万件/秒 前→後|先頭行 p99 µs 前→後|比較図・生データ|
|---|---:|---:|---:|---|
|固定 cold100|222.462 (195.970–243.516) → 219.767 (203.537–241.999)|0.115→0.116|805.323→744.961|[図](measurements/reuse-cold100.svg)・[CSV](measurements/reuse-cold100.csv)|
|固定 warm100|8.728 (8.234–9.191) → 7.899 (7.432–9.523)|2.933→3.241|10.580→14.959|[図](measurements/reuse-warm100.svg)・[CSV](measurements/reuse-warm100.csv)|
|固定 cold 100万|214.092 (205.784–219.118) → 215.022 (209.576–221.867)|74.734→74.411|904.771→985.308|[図](measurements/reuse-cold1000000.svg)・[CSV](measurements/reuse-cold1000000.csv)|
|固定 warm 100万|164.520 (160.194–170.893) → 165.971 (159.937–180.422)|97.253→96.403|18.878→7.067|[図](measurements/reuse-warm1000000.svg)・[CSV](measurements/reuse-warm1000000.csv)|
|段階 cold100|123.052 (106.716–152.498) → 125.388 (109.045–132.638)|0.208→0.204|641.692→642.589|[図](measurements/grow-cold100.svg)・[CSV](measurements/grow-cold100.csv)|
|段階 warm100|1.477 (1.456–1.954) → 1.413 (1.294–1.563)|17.330→18.111|8.128→4.916|[図](measurements/grow-warm100.svg)・[CSV](measurements/grow-warm100.csv)|
|段階 cold 100万|206.116 (191.141–216.415) → 199.069 (191.456–205.828)|77.626→80.374|921.103→588.107|[図](measurements/grow-cold1000000.svg)・[CSV](measurements/grow-cold1000000.csv)|
|段階 warm 100万|155.131 (152.182–162.637) → 158.223 (152.302–168.825)|103.139→101.123|17.358→9.736|[図](measurements/grow-warm1000000.svg)・[CSV](measurements/grow-warm1000000.csv)|

暖機後100件の総時間中央値は固定幅で9.5%、段階式で4.3%短縮。ただし固定幅の先頭行 p99 は悪化した。暖機後100万件はそれぞれ0.9%、2.0%増加し、長距離の総時間短縮は確認できなかった。16走査の p99 は最大値。Lean の reusePrefix はリセット時と短い読み込み後に古い末尾が有効範囲に入らないことを示す。別ファイルやコールバック失敗後の再利用は Rust でも検査した。

![固定幅・暖機後100件](measurements/reuse-warm100.svg)
![段階式・暖機後100万件](measurements/grow-warm1000000.svg)

### 215. 保護対象しかない場合の GC 件数計算

f564cd1 → [eca635f](https://github.com/YoshiakiNishimura/persist-collections/commit/eca635f81ebf593889ba5de0afc5b09ba7402b8f)。読者がいて保持期限の境界が0、または読者がいて世代境界方式の保護開始が0なら、回収可能な delta の件数は0と確定する。ステージファイルの件数は通常どおり加算し、世代の重複検査と削除前の検査を維持する。

WSL ネイティブ release、retained_gc_latency、世代0に読者1人、空ファイル、Watermark、上限16件。暖機後32回、交互7組の中央値（最小–最大）。全試行で削除ゼロを確認した。

|ファイル数|合計 ms 前→後|回/秒 前→後|1回の中央値 µs 前→後|生データ|
|---|---:|---:|---:|---|
|2048|10.314 (9.633–10.548) → 10.318 (9.408–11.253)|3103→3101|303→308|[CSV](measurements/zero-cut-2048.csv)|
|8192|39.883 (38.844–42.166) → 39.802 (38.153–43.222)|802→804|1207→1236|[CSV](measurements/zero-cut-8192.csv)|

合計中央値の差は+0.04%と−0.20%。高速化を確認できなかった。ディレクトリ列挙と重複検査は引き続き必要。Lean の zeroCandidates で抽出された削除判定に基づく候補数の一致を証明し、ステージが混在する場合の回収量とその後の競合検出を Rust テストで確認した。

![2048件](measurements/zero-cut-2048.svg)
![8192件](measurements/zero-cut-8192.svg)

### 216. Linux の履歴ファイル名をバイト列から判定

2180381 → [4415c86](https://github.com/YoshiakiNishimura/persist-collections/commit/4415c86e9ae125a53011d5b47d54cfcd09b9e5e8)。delta の接尾辞と世代番号を直接バイト列で検査する。pin を開くときとステージ名を保持するときは UTF-8 検査を維持。Lean の asciiStem で抽出した数値処理が受理する桁は ASCII に限られることを証明。Rust では4,096通りの入力を UTF-8 と標準整数パーサーを使う参照実装と比較した。

WSL ネイティブ release、retained_gc_latency、世代0の読者1人、空ファイル、Watermark、上限16件。暖機後32回、前後交互7組の中央値（最小–最大）。全試行で削除ゼロを確認。

|ファイル数|合計 ms 前→後|回/秒 前→後|1回の中央値 µs 前→後|生データ|
|---|---:|---:|---:|---|
|2048|10.290 (9.955–12.026) → 10.013 (9.152–11.001)|3110→3196|309→296|[CSV](measurements/byte-name-2048.csv)|
|8192|39.290 (37.935–47.630) → 37.312 (36.699–45.223)|815→858|1198→1126|[CSV](measurements/byte-name-8192.csv)|

総時間中央値は2.7%、5.0%短縮したが試行間の幅は重なる。8,192件で32回中の最大時間の中央値は1.502→1.717 msに悪化。長時間運転の遅延改善は未確認。

![2048件](measurements/byte-name-2048.svg)
![8192件](measurements/byte-name-8192.svg)

### 217. 子が16個ある分岐を4回の比較で選択する

af8792d → [c7562d8](https://github.com/YoshiakiNishimura/persist-collections/commit/c7562d89f74eaa5af1c4d9fe1af27f5df88bb1c9)。満杯の分岐だけ8、4、2、1の順で候補位置を進める。先頭キー未満は従来どおり位置0。その他の分岐では既存の partition_point を使用し、ページの境界と整列の検査は維持した。

WSL ネイティブ release、cached_keys、Postcard、16,384件。8,192ページ・16 MiB の上限で暖機後、歩幅7,919で32周524,288件を全件照合。ヒット2,097,152回、追加ミスなし。交互7組の中央値（最小–最大）。遅延は各周平均の中央値。

|キー|合計 ms 前→後|百万件/秒 前→後|ns/件 前→後|生データ|
|---|---:|---:|---:|---|
|u64|26.796 (26.288–29.252) → 23.920 (22.967–26.014)|19.57→21.92|50.21→44.18|[CSV](measurements/four-csv-0.csv)|
|64桁文字列|131.239 (127.383–133.872) → 122.098 (117.799–129.613)|3.99→4.29|237.47→218.39|[CSV](measurements/four-csv-64.csv)|

総時間中央値は数値で10.7%、文字列で7.0%短縮。キャッシュミスや更新への効果は未測定。Lean の fullRoute は昇順の16個の境界に対する4段の選択と既存の論理位置の一致を示す。Rust のテストでは子数0～16と各境界の前後を比較した。

![数値](measurements/four-csv-0.svg)
![文字列](measurements/four-csv-64.svg)

先頭を除くスライス全体に partition_point を使う予備案も別に計測した。数値27.181→27.240 ms、文字列130.006→136.618 ms と改善が見られず不採用。 [数値の図](measurements/four-tail-0.svg)・[CSV](measurements/four-tail-0.csv)・[文字列の図](measurements/four-tail-64.svg)・[CSV](measurements/four-tail-64.csv)

### 218. WAL の Undo 複製同期スレッドを再利用する

4016cf7 → [89ee8b4](https://github.com/YoshiakiNishimura/persist-collections/commit/89ee8b4c5e390f9ef200a471952d90db69d18747)。Unix の IndexedWal で `db.reuse_sync_workers(true)` を指定すると書き手ごとに最大4本を再利用する。既定は従来のスコープ付きスレッド。起動・送信失敗時は呼び出し元で同期し、応答欠落や同期失敗時は公開しない。各ファイルとディレクトリの同期順、ログの確定処理は維持。false に戻すか書き手を破棄すると終了を待つ。

WSL ネイティブ release、同一バイナリの index_recovery / frame_io_latency、WAL_WORKERS=old → new。JSON、16 KiB 文字列、暖機後に64回、再オープンして全 ID・値を照合。初回の起動と終了は計測外。交互7組の中央値（最小–最大）。p95 は1グループの応答時間。

|件数/回|合計 ms 前→後|件/秒 前→後|p95 ms 前→後|生データ|
|---|---:|---:|---:|---|
|1|479.055 (442.194–499.387) → 446.924 (414.490–501.744)|133.6→143.2|9.035→8.503|[CSV](measurements/sync-pool-1.csv)|
|16|557.557 (488.731–588.765) → 498.134 (478.652–573.505)|1837→2056|10.665→9.694|[CSV](measurements/sync-pool-16.csv)|

総時間中央値は6.7%、10.7%短縮。試行間の幅は重なり、16件時の最大遅延の中央値は11.180→13.718 msに増加。スレッド常駐のメモリ負担と多数の書き手がある場合は未測定。ローカル同期のみで分散複製は含まない。

Lean の allResponses は各仕事が一度だけ分類される前提で、応答件数が揃ったときに全件成功の判定が同期順によらないことを示す。チャネル実装は対象外。Rust では各同期の失敗、ワーカー停止による応答欠落、再試行、切り替えとチェックポイント後の再生を検査した。

![単件](measurements/sync-pool-1.svg)
![16件](measurements/sync-pool-16.svg)

### 219. MVCC の点と範囲をまとめて変更ブロックを選択する

4ad7e26 → [805c35b](https://github.com/YoshiakiNishimura/persist-collections/commit/805c35bf7c3a6d9595ab2389827ce15b45947bb8)。疎な検索を除き、点と統合済み区間の合計がブロック数以下なら下端順に走査する。各ブロックの下端に届かない先頭区間だけを捨て、残りの先頭の下端がブロック上端以下なら候補とする。上端が昇順でなくても、先頭が届かない場合は後続の下端もブロック上端を超える。世代ごとに走査を再開する。

WSL ネイティブ release、Postcard、delta_index_io。WIDE_DELTA、RANGE_DELTA、MULTI_DELTA、STRIDED_RANGES、MIXED_DELTA を1に設定。空の版で2,048点と2,048区間を読み、偶数キー131,072件を追加。4スレッドで64件を検査。前後交互7組の中央値（最小–最大）。

|条件|合計 ms 前→後|検査/秒 前→後|p95 ms 前→後|生データ|
|---|---:|---:|---:|---|
|競合なし|308.124 (303.555–327.370) → 304.707 (290.031–315.676)|207.7→210.0|19.250→19.417|[CSV](measurements/dense-false.csv)|
|競合あり|313.088 (303.509–338.357) → 298.113 (294.405–316.007)|204.4→214.7|19.554→18.771|[CSV](measurements/dense-true.csv)|

総時間中央値は競合なしで1.1%、競合ありで4.8%短縮。試行間の幅が重なり、競合なしの p95 は微増。競合ありは WouldBlock を確認し、再試行時間は含まない。Lean の denseCursor は下端の整列だけを前提に現在と後続ブロックの重なり判定を証明した。Rust では入れ子の区間を含む256パターンを単純な全件照合と比較した。

![競合なし](measurements/dense-false.svg)
![競合あり](measurements/dense-true.svg)

### 220. 範囲走査で開始幅と先読み依頼を独立に選ぶ

5a0188a → [77237da](https://github.com/YoshiakiNishimura/persist-collections/commit/77237da77641336b210023b7fbff67b3f28d562b)。`ScanBuffers::<false>::adaptive_dual(4096, 256 * 1024, 16384)?` は Linux の WILLNEED を使わず葉の窓を4 KiBから倍増する。true なら上限到達時に先読みを依頼する。4バイト未満の主窓予算では通常の読み取りに戻る。

WSL ネイティブ release、range_io、Postcard 1,600万件、プロセスのアドレス空間32 MiB、主窓上限256 KiB、副窓16 KiB、バッファ再利用。アプリキャッシュ無効、cold は対象ファイルに DONTNEED、warm は事前全走査。100件×256走査または100万件×16走査、全キーと値を照合。A は初期4 KiBで grow → adaptive（依頼あり→なし）、B は adaptive の初期幅4096→65536バイト。独立に交互7組の中央値（最小–最大）。

|条件|合計 ms 前→後|百万件/秒 前→後|走査中央値 µs 前→後|比較図・生データ|
|---|---:|---:|---:|---|
|A cold100|118.669 (101.090–130.883) → 123.221 (117.608–155.082)|0.216→0.208|435.235→457.281|[図](measurements/nohint-cold100.svg)・[CSV](measurements/nohint-cold100.csv)|
|A warm100|1.389 (1.295–1.507) → 1.499 (1.385–1.693)|18.435→17.083|4.902→5.251|[図](measurements/nohint-warm100.svg)・[CSV](measurements/nohint-warm100.csv)|
|A cold 100万|202.605 (195.844–212.760) → 194.923 (192.282–210.462)|78.971→82.084|12379.949→11736.071|[図](measurements/nohint-cold1000000.svg)・[CSV](measurements/nohint-cold1000000.csv)|
|A warm 100万|158.212 (156.069–163.903) → 153.366 (150.825–156.649)|101.130→104.326|9825.604→9428.704|[図](measurements/nohint-warm1000000.svg)・[CSV](measurements/nohint-warm1000000.csv)|
|B cold100|144.322 (125.812–182.873) → 205.338 (158.814–295.500)|0.177→0.125|529.565→763.014|[図](measurements/initial-cold100.svg)・[CSV](measurements/initial-cold100.csv)|
|B warm100|1.636 (1.494–2.676) → 3.147 (3.060–3.398)|15.650→8.134|5.533→10.857|[図](measurements/initial-warm100.svg)・[CSV](measurements/initial-warm100.csv)|
|B cold 100万|215.286 (189.920–221.788) → 221.008 (211.333–276.880)|74.320→72.396|12187.691→13282.164|[図](measurements/initial-cold1000000.svg)・[CSV](measurements/initial-cold1000000.csv)|
|B warm 100万|157.511 (154.222–160.049) → 155.737 (152.854–159.443)|101.580→102.737|9742.260→9650.497|[図](measurements/initial-warm1000000.svg)・[CSV](measurements/initial-warm1000000.csv)|

A の100万件では依頼なしで冷間3.8%、暖機後3.1%短縮。100件では通常ヒントを出す幅に達しないため、差を依頼の効果とは解釈しない。B は64 KiB開始で暖機後100件の時間が約1.92倍に増加し、暖機後100万件の短縮は1.1%にとどまる。既定の streaming は変更なし。Lean の customWidth は初期幅と飽和倍増の上下限とレコードの一致を確認する。OS の先読み効果はモデル外。

![先読み依頼の有無](measurements/nohint-warm1000000.svg)
![初期幅の比較](measurements/initial-warm100.svg)

### 221. GC で保持する一時ファイル名を回収上限までに絞る

e10467b → [935143f](https://github.com/YoshiakiNishimura/persist-collections/commit/935143fde7d570554c5566e64fb66676aa4ee880)。A は Linux で開いた履歴ディレクトリを基準に一時ファイルのサイズ確認と削除を行う。B は A に加えて手動の分割回収で全件を数えながら、列挙順に上限件数分の名前だけを保持する。C は変更前と最終版を直接比較。自動 GC は引き続き全件をサンプリングする。

WSL ネイティブ release、history_latency の stage_retirement、4,096個の空の一時ファイル、読者なし。Watermark で毎回16または256件ずつ8回回収し、削除件数・バイト数・残数を確認。各比較は独立に交互7組、中央値（最小–最大）。

|比較・上限|合計 ms 前→後|件/秒 前→後|8回中の最大 ms 前→後|比較図・生データ|
|---|---:|---:|---:|---|
|A・16|18.346 (16.268–38.197) → 19.247 (18.764–23.072)|6977.0→6650.4|4.275→4.305|[図](measurements/stage-16.svg)・[CSV](measurements/stage-16.csv)|
|A・256|30.330 (28.425–32.466) → 29.903 (27.665–35.418)|67523.9→68488.1|5.286→4.858|[図](measurements/stage-256.svg)・[CSV](measurements/stage-256.csv)|
|B・16|18.462 (17.758–24.511) → 18.273 (16.521–46.713)|6933.2→7004.9|3.873→3.539|[図](measurements/stagep-16.svg)・[CSV](measurements/stagep-16.csv)|
|B・256|29.739 (28.626–31.244) → 30.623 (26.723–37.483)|68865.8→66877.8|4.376→5.711|[図](measurements/stagep-256.svg)・[CSV](measurements/stagep-256.csv)|
|C・16|18.081 (16.194–30.660) → 18.215 (16.560–20.137)|7079.3→7027.2|3.599→3.529|[図](measurements/stagec-16.svg)・[CSV](measurements/stagec-16.csv)|
|C・256|29.164 (28.227–35.674) → 27.280 (26.300–31.106)|70223.6→75073.3|4.784→4.651|[図](measurements/stagec-256.svg)・[CSV](measurements/stagec-256.csv)|

直接比較では上限256で総時間中央値が6.5%短縮し、上限16では0.7%増加した。試行の幅が重なり、長時間運転時の効果は未確認。保持する名前の個数はコード上の上限で、メモリ使用量は未測定。Lean の stagePrefix では実際の予算が上限以下なら、先行する回収可能な delta を含めても削除対象の先頭列が一致することを示す。OS の列挙順は固定せず、同一の入力列で比較した。

![上限16](measurements/stagec-16.svg)
![上限256](measurements/stagec-256.svg)

### 222. 16件の葉ページで候補を4回の比較で絞り、キーの一致を検査

929b577 → [e8a35e8](https://github.com/YoshiakiNishimura/persist-collections/commit/e8a35e8a2ec293d7fd3970dbb65c7bfe9bb96ca1)。ReadSession の get_with_full_leaf_search は16件の葉で分岐と同じ8、4、2、1の順に比較し、最後に一致した場合だけ値を返す。短い葉では通常の二分探索を使う。境界検査と既定の get は維持した。

WSL ネイティブ release、同一バイナリの cached_keys、FULL_LEAF=old → new。Postcard 16,384件、8,192ページ・16 MiB 上限。暖機後に歩幅7,919で32周、計524,288件を全件照合。両者ともヒット2,097,152回で追加ミスなし。交互7組の中央値（最小–最大）。遅延は周ごとの平均の中央値。

|キー|合計 ms 前→後|百万件/秒 前→後|ns/件 前→後|生データ|
|---|---:|---:|---:|---|
|u64|25.518 (23.474–27.308) → 23.296 (22.367–24.703)|20.55→22.51|45.45→43.07|[CSV](measurements/full-leaf-0.csv)|
|64桁文字列|115.282 (109.870–128.610) → 125.135 (116.611–145.527)|4.55→4.19|210.89→223.17|[CSV](measurements/full-leaf-64.csv)|

数値で8.7%短縮、文字列で8.5%増加したため明示選択にした。冷間や不在キーの速度は未測定。Lean の fullLeaf は自然数キーと値の識別子からなる整列済み16件について、選択位置での完全一致と組の所属が同値であることを証明。Rust テストで空の木、短い葉、分割、キー間の欠番、別版公開後の読み取りを検査した。

![数値](measurements/full-leaf-0.svg)
![文字列](measurements/full-leaf-64.svg)

### 223. Undo の JSON 本体をまとめてチェックサム計算する

1907390 → [3b33fbd](https://github.com/YoshiakiNishimura/persist-collections/commit/3b33fbd135d65841b9ee8ba030630e7c7a56c231)。複製前にメモリ上で組み立てる Undo の初期容量を制限付きで確保し、JSON の断片ごとの CRC 更新を本体全体の一括計算に変更。ヘッダー、末尾、複製と同期の順序は維持。WSL ネイティブ release、前後交互7組の中央値（最小–最大）。

**符号化のみ**。undo_encode_latency で0～255を繰り返す境界バイト列を含む Undo を1,024回生成。遅延は32回ずつの平均の中央値。

|退避量|合計 ms 前→後|回/秒 前→後|ns/回 前→後|生データ|
|---|---:|---:|---:|---|
|512 B|4.791 (4.696–4.836) → 1.763 (1.684–1.819)|213753→580887|4649→1657|[CSV](measurements/undo-body-512.csv)|
|4095 B|34.234 (33.300–36.322) → 12.191 (11.331–12.544)|29912→83999|32902→11629|[CSV](measurements/undo-body-4095.csv)|

![512 B](measurements/undo-body-512.svg)
![4095 B](measurements/undo-body-4095.svg)

**同期を含む WAL**。frame_io_latency、16 KiB 文字列、JSON、既定の同期方式、暖機後に64回。再オープンして全 ID と値を照合。

|件数/回|合計 ms 前→後|件/秒 前→後|グループ p95 ms 前→後|生データ|
|---|---:|---:|---:|---|
|1|464.379 (424.986–484.012) → 474.696 (400.528–549.484)|137.8→134.8|8.764→10.491|[CSV](measurements/undo-body-1.csv)|
|16|536.740 (489.677–707.233) → 528.766 (475.754–560.063)|1908→1937|9.648→9.760|[CSV](measurements/undo-body-16.csv)|

![単件](measurements/undo-body-1.svg)
![16件](measurements/undo-body-16.svg)

符号化単体は63.2%、64.4%短縮。同期込みは単件で2.2%増加、16件で1.5%短縮し、どちらも p95 が増加。WAL 全体の安定した高速化は確認できなかった。Lean の bufferedExact は同一の本体バイト列を前提に分割の違いで抽出済みの出力が変わらないことを示す。Rust では空・境界・複数セクターの出力バイト一致と符号化エラーを検査した。

### 224. MVCC の隣接する履歴ブロックをまとめて読む

f26c848 → [6b9c322](https://github.com/YoshiakiNishimura/persist-collections/commit/6b9c322cd7378ce2abf0bf9869e3dbdaef8300dd)。密な走査で選択済みの連続領域を最大16 KiBずつ読み、各ブロックのCRCを検証する。読み取り失敗時だけ位置を取り直して個別に読み、CRC不一致はエラーにする。Lean の groupSlice は一括読みの中の各区間と直接取得したバイト列の一致を証明する。OSの読み取り動作は対象外。

WSL ネイティブ領域、release、history_latency の delta_index_io、MIXED_DELTA・STRIDED_RANGES・WIDE_DELTA・RANGE_DELTA・MULTI_DELTA をすべて1。偶数キー131,072件、点と範囲各2,048、4スレッド計64件の読み取り専用検証。順序を交互に変えた7組の中央値（括弧は最小〜最大）。

|競合と生データ|合計 ms 旧→新|検証/秒|p95 ms|read系呼び出し|
|---|---|---|---|---|
|[なし](measurements/coalesced-false.csv)|298.6 (295–305) → 273.9 (271–361)|214.4 → 233.7|18.91 → 17.22|131525 → 5445|
|[あり](measurements/coalesced-true.csv)|299.5 (294–305) → 271.2 (270–315)|213.7 → 236.0|18.71 → 16.96|131524 → 5444|

中央値は8.3%・9.4%短縮したが両条件で最遅回は悪化。競合は再試行なしで拒否までを計測。物理ディスクの読み取り回数や書き込み確定性能は測っていない。

![非競合](measurements/coalesced-false.svg)
![競合](measurements/coalesced-true.svg)

### 225. 大規模走査の副窓を独立に調整する

52a6083 → [2423a04](https://github.com/YoshiakiNishimura/persist-collections/commit/2423a041905bcd2f167edb2d2742b4efc224eb8f)。第220節と同じWSLネイティブ release、Postcard 1,600万件、アドレス空間32 MiB。range_io の adaptive 256 N 4096 に副窓バイト数を追加。主窓4→256 KiB、先読み依頼なし。16 KiBから4または64 KiBへ独立に変更し各7組交互に測定。100件×256回、100万件×16回、全件照合。cold は DONTNEED 依頼、warm は事前走査。表は中央値（最小–最大）。

|副窓 KiB・条件|合計 ms|百万件/秒|走査中央値 µs|比較|
|---|---|---|---|---|
|16→4 cold100|148.758 (126.042–228.620)→143.296 (120.922–205.879)|0.172→0.179|543.825→534.201|[図](measurements/branch4-cold100.svg)・[CSV](measurements/branch4-cold100.csv)|
|16→4 warm100|1.474 (1.306–1.890)→1.271 (1.162–1.417)|17.362→20.142|5.255→4.752|[図](measurements/branch4-warm100.svg)・[CSV](measurements/branch4-warm100.csv)|
|16→4 cold1000000|221.657 (211.411–234.295)→210.829 (206.550–227.794)|72.183→75.891|13389.513→12988.609|[図](measurements/branch4-cold1000000.svg)・[CSV](measurements/branch4-cold1000000.csv)|
|16→4 warm1000000|170.377 (164.072–179.703)→164.401 (160.478–171.861)|93.909→97.323|10311.452→10157.074|[図](measurements/branch4-warm1000000.svg)・[CSV](measurements/branch4-warm1000000.csv)|
|16→64 cold100|119.608 (114.852–223.640)→118.710 (91.103–179.470)|0.214→0.216|438.638→420.792|[図](measurements/branch64-cold100.svg)・[CSV](measurements/branch64-cold100.csv)|
|16→64 warm100|1.723 (1.404–2.090)→1.976 (1.756–2.173)|14.856→12.958|5.593→5.361|[図](measurements/branch64-warm100.svg)・[CSV](measurements/branch64-warm100.csv)|
|16→64 cold1000000|221.707 (211.474–250.799)→245.013 (220.052–257.940)|72.167→65.303|13375.679→14519.925|[図](measurements/branch64-cold1000000.svg)・[CSV](measurements/branch64-cold1000000.csv)|
|16→64 warm1000000|174.568 (171.731–181.661)→192.327 (178.977–196.986)|91.655→83.192|10981.707→11911.326|[図](measurements/branch64-warm1000000.svg)・[CSV](measurements/branch64-warm1000000.csv)|

4 KiBでは100万件の合計がcoldで4.9%、warmで3.5%短縮。64 KiBでは双方とも約10%悪化した。read系呼び出し中央値は各条件で変わらず、最小と最大も重なる。OSキャッシュは容量制限外。既定値は変えず、この配置では `ScanBuffers::<false>::adaptive_dual(4096, 256 * 1024, 4096)?` を候補とする。Lean の secondaryWidths は窓幅を変更してもフォールバック込みのレコード取得結果が一致することを示す。

### 226. ペース制御付きGCの履歴バッファ予約

d3cdc6a → [50aaf88](https://github.com/YoshiakiNishimura/persist-collections/commit/50aaf8832da38713f7c48fa8dfb0f9a20f40be57)。WSL ネイティブ release の retained_gc_latency。世代0に読者1、空の履歴ファイル、Watermark、上限16、削除0を確認。予熱1回後32回を交互7組。通常の伸長と、初回に2,048件を予約するA、129件目に同じ容量まで予約するBを別々に比較。中央値、括弧は合計の最小–最大。最大列は各組の最大値の中央値。

|案・件数|合計 ms|回/秒|p95 µs|最大 µs|比較|
|---|---|---|---|---|---|
|A 2048|10.030 (9.82–11.37)→9.978 (9.59–11.01)|3190→3207|370→369|486→421|[図](measurements/reserve-first2048.svg)・[CSV](measurements/reserve-first2048.csv)|
|A 8192|37.212 (36.10–38.89)→37.035 (36.58–41.02)|860→864|1384→1305|1498→1397|[図](measurements/reserve-first8192.svg)・[CSV](measurements/reserve-first8192.csv)|
|B 2048|10.003 (9.42–11.39)→9.751 (9.10–11.03)|3199→3282|373→374|447→558|[図](measurements/reserve-csv2048.svg)・[CSV](measurements/reserve-csv2048.csv)|
|B 8192|36.730 (35.39–37.95)→38.103 (35.69–41.54)|871→840|1290→1472|1321→1627|[図](measurements/reserve-csv8192.svg)・[CSV](measurements/reserve-csv8192.csv)|

Aを採用。8192件でp95が5.7%短縮したが、総時間差は約0.5%でばらつきに埋もれる。長期運用・実削除時の改善は未確認。小規模でも最初の差分で16 KiBを要求し、失敗時は通常の確保に戻る。全件列挙とロック内のピン検査を維持。Lean の sameInventory は両方の走査が成功した場合に収集した列が一致することを示す。実メモリの確保成功は仮定しない。

### 227. 同じ葉を再利用する検索でルート比較を省く

037f7a1 → [0f31f38](https://github.com/YoshiakiNishimura/persist-collections/commit/0f31f38e175326b7a96818da1e1564533ad00175)。`local_lookup` は記憶した葉の区間を先に検査する。Lean の memoGuard では各枝の先頭境界と親のリンクが一致する経路で、選択した子の下限がルート以上になることを帰納的に示した。区間外では従来通りルート下限を確認する。

WSL ネイティブ release、local_keys、Postcard 16,384件、全ページ予熱、32周524,288件を照合、ミス0。交互7組の中央値（合計の最小–最大）。p95は周ごとの1件平均から計算。

|刻み・キー|合計 ms|百万件/秒|p95 ns|比較|
|---|---|---|---|---|
|1・u64|6.758 (6.63–7.10)→6.367 (6.15–6.74)|77.58→82.35|15.38→13.63|[図](measurements/localroot-1-0.svg)・[CSV](measurements/localroot-1-0.csv)|
|1・64桁文字列|26.328 (25.73–27.92)→25.018 (23.92–25.91)|19.91→20.96|57.56→61.37|[図](measurements/localroot-1-64.svg)・[CSV](measurements/localroot-1-64.csv)|
|7919・u64|26.509 (25.27–27.78)→25.934 (25.09–26.87)|19.78→20.22|60.12→56.14|[図](measurements/localroot-7919-0.svg)・[CSV](measurements/localroot-7919-0.csv)|
|7919・64桁文字列|140.209 (129.31–176.65)→139.860 (132.70–141.81)|3.74→3.75|328.29→354.38|[図](measurements/localroot-7919-64.svg)・[CSV](measurements/localroot-7919-64.csv)|

連続検索は整数で5.8%、文字列で5.0%短縮。ただし文字列のp95は悪化した。散在時は葉の再利用が効かず差は小さい。通常のgetやディスク読み込みは変更していない。

### 228. WALの各レコード本文をまとめてCRC計算

a92b887 → [398fffc](https://github.com/YoshiakiNishimura/persist-collections/commit/398fffc2a2d1785c3382e01b0eb832f8832cf23f)。未公開のバッファ内で今回の本文だけを対象にする。ファイルの再オープン、長さ照合、undo、同期と応答順序は維持。Lean の batchExact は同じ直列化バイト列とヘッダ処理の下で任意数のチェックサム付き本文の連結が一致することを示す。OSやコーデックの実装は対象外。

WSL ネイティブ release、JSON、順序交互7組の中央値（合計の最小–最大）。wal_body_latency は16件ずつ同じ入力を反復し出力照合。frame_io_latency は16 KiB文字列を64回確定して再起動後に全件照合。p95は確定単位。

|処理・件数|合計 ms 旧→新|件/秒|p95 ms|比較|
|---|---|---|---|---|
|本文32 B ×65536|19.173 (18.90–19.61)→4.374 (4.34–5.68)|3418117→14982071|未計測|[図](measurements/framebody-32.svg)・[CSV](measurements/framebody-32.csv)|
|本文16 KiB ×2048|9.182 (8.93–9.73)→9.189 (8.70–12.86)|223044→222876|未計測|[図](measurements/framebody-16384.svg)・[CSV](measurements/framebody-16384.csv)|
|単件 ×64|461.846 (386–651)→449.943 (436–546)|138.6→142.2|8.774→9.228|[図](measurements/framecrc-1.svg)・[CSV](measurements/framecrc-1.csv)|
|16件 ×64|524.779 (469–607)→517.995 (466–681)|1951→1977|10.404→10.860|[図](measurements/framecrc-16.svg)・[CSV](measurements/framecrc-16.csv)|

32 B入力の本文生成時間は77.2%短縮。16 KiBでは本文生成はほぼ同じ。同期込みで合計中央値の差は単件2.6%、16件1.3%とばらつきに比べ小さく、両方でp95は悪化。小さい入力の確定性能は未測定。

### 229. MVCC の履歴レコードをスライスから直接デコード

c841a3f → [bdffb53](https://github.com/YoshiakiNishimura/persist-collections/commit/bdffb536873b51dfd5c6f9a2b1876e2afaabf960)。`SnapshotFormat::decode_slice` の既定は従来のdecode。Postcardはヘッダと末尾検査を共有し、本文を一時Vecにコピーする処理を省いた。対象外のキーも値まで検証し、破損を見逃さない。Lean の sliceDecode は一括取得した区間内のレコードと同じバイト列を分割コピーした場合のデコーダ入力・結果の一致を証明する。Postcard内部やOSの実装は対象外。

第224節と同条件、WSLネイティブ release、delta_index_io、131,072キー、点と範囲各2,048、4スレッド計64件の読み取り専用検証。交互7組の中央値（最小–最大）。

|競合と生データ|合計 ms 旧→新|検証/秒|p95 ms|read系呼び出し|
|---|---|---|---|---|
|[なし](measurements/postcard-slice-false.csv)|261.416 (258.85–268.42)→223.905 (219.49–236.35)|244.8→285.8|16.421→14.036|5445→5445|
|[あり](measurements/postcard-slice-true.csv)|265.842 (259.80–275.55)→223.909 (218.99–227.04)|240.7→285.8|16.711→14.322|5444→5444|

合計時間は14.3%・15.8%短縮。競合は拒否まで、再試行なし。書き込みの確定性能や他の形式への効果は未測定。

![非競合](measurements/postcard-slice-false.svg)
![競合](measurements/postcard-slice-true.svg)

### 230. B+木のページ読み取りにも直接デコードを適用

e8a53f8 → [1426ce0](https://github.com/YoshiakiNishimura/persist-collections/commit/1426ce0b64b100a7d7e5dd394d799d65fcb8475f)。Postcardの一時コピーを省き、キー順、境界、子アドレス検査を維持。Lean の pageSlice は窓から取得した入力とコピーを経た入力が共通の検査で同じ結果になることを示す。

第225節のWSLネイティブ release、1,600万件、アドレス空間32 MiB、adaptive 256 N 4096 4096、100件×256回または100万件×16回、全件照合。cold は DONTNEED 依頼、warm は事前走査。交互7組の中央値（最小–最大）。

|条件|合計 ms|百万件/秒|走査中央値 µs|比較|
|---|---|---|---|---|
|cold100|114.673 (93–152)→119.866 (101–137)|0.223→0.214|416→432|[図](measurements/page-slice-cold100.svg)・[CSV](measurements/page-slice-cold100.csv)|
|warm100|1.480 (1.28–1.81)→1.322 (1.25–1.48)|17.30→19.37|5.22→4.80|[図](measurements/page-slice-warm100.svg)・[CSV](measurements/page-slice-warm100.csv)|
|cold100万|199.024 (194–212)→194.402 (188–203)|80.39→82.30|12439→11928|[図](measurements/page-slice-cold1000000.svg)・[CSV](measurements/page-slice-cold1000000.csv)|
|warm100万|158.034 (149–175)→151.343 (143–160)|101.24→105.72|9905→9339|[図](measurements/page-slice-warm1000000.svg)・[CSV](measurements/page-slice-warm1000000.csv)|

100万件で2.3%・4.2%短縮したが、cold100は4.5%悪化。各条件の分布は重なる。OSキャッシュは制限外で、物理ディスクの速度差は測定していない。

### 231. 回収枠が埋まった後のピン検査を選択式にする

e70ee98 → [f70f176](https://github.com/YoshiakiNishimura/persist-collections/commit/f70f176c92d1cb7de1a125c61e4f94f3557a140b)。`collect_watermark_selective(keep_recent, max_files)` は古いピンの削除枠が埋まり、確認済みの最古の読者以上かつ現世代以下の場合に限りロック検査を省く。未来のピンは必ず検査する。省略先のI/Oエラーは観測しないので、全件検査が必要なら従来の collect_history_paced を使う。Lean の skipDominated は検査成功時のどちらのロック結果でも保護境界と満杯の削除予定リストが変わらないことを示す。

WSL ネイティブ release、history_latency の mixed_pin_backlog。128更新、世代0の読者と8世代ごとの共有ロック、計129ピン。PIN_CAP は0または4、PIN_PROBE は old/new。同一バイナリで交互7組、16回分の中央値（最小–最大）。保護中の履歴削除0、残存ピン数と全共有ロックの名前を検査。

|上限|合計 ms|回/秒|1回の中央値 µs|最大値の中央値 µs|比較|
|---|---|---|---|---|---|
|0|3.543 (3.39–5.22)→2.195 (1.76–3.00)|4517→7291|145→51|1278→1202|[図](measurements/selectpin-0.svg)・[CSV](measurements/selectpin-0.csv)|
|4|21.884 (18.51–32.37)→17.012 (14.49–20.84)|731→941|1337→972|1654→1503|[図](measurements/selectpin-4.svg)・[CSV](measurements/selectpin-4.csv)|

削除なしで38.0%、毎回4ピン削除で22.3%短縮。ただし別バイナリで既定動作を変更した[予備試験](measurements/selectpin-pilot.csv)では上限4で19.197→20.211 msと悪化した（[図](measurements/selectpin-pilot.svg)）。列挙順とI/Oの影響があり、継続負荷での効果は未確認。既定動作は維持した。

### 232. 整列済み一括検索で葉内を一方向に走査

4a7a4c8 → [f36cc9f](https://github.com/YoshiakiNishimura/persist-collections/commit/f36cc9f7b2a1ebfcccca3ab4c7050fc19dc13698)。get_sorted_batch は同一葉に4件以上の検索キーがあると、現在のキーより小さい行だけを飛ばす。一致した行は次の重複検索に残す。Lean の cursorExact と seekMember で自然数キーのモデルについて、各キーを先頭から独立に検索した結果との一致と、昇順の葉での所属条件を証明した。

WSL ネイティブ release、sorted_get batch、Postcard、整数131,072件、予熱後4,096件×32回、全結果を照合。枝のみ1 MiBと WARM_ALL=1（全ページ32 MiB）。交互7組の中央値（合計の最小–最大）。p95は一括呼び出し単位。

|キャッシュ・入力|合計 ms|百万件/秒|p95 µs|比較|
|---|---|---|---|---|
|枝・各4重複|1.113 (1.081–1.210)→0.891 (0.840–1.657)|117.72→147.05|36→37|[図](measurements/cursor-get-0.svg)・[CSV](measurements/cursor-get-0.csv)|
|枝・連続|3.083 (3.026–3.298)→2.836 (2.804–2.935)|42.51→46.21|104→95|[図](measurements/cursor-get-1.svg)・[CSV](measurements/cursor-get-1.csv)|
|枝・32刻み|47.502 (44.932–52.131)→45.896 (44.892–47.136)|2.76→2.86|1683→1556|[図](measurements/cursor-get-32.svg)・[CSV](measurements/cursor-get-32.csv)|
|全・各4重複|0.548 (0.534–0.707)→0.506 (0.227–0.607)|239.36→259.08|25→16|[図](measurements/cursor-warm-0.svg)・[CSV](measurements/cursor-warm-0.csv)|
|全・連続|0.764 (0.742–1.041)→0.453 (0.426–0.487)|171.62→289.34|33→15|[図](measurements/cursor-warm-1.svg)・[CSV](measurements/cursor-warm-1.csv)|
|全・32刻み|6.162 (5.665–7.743)→5.811 (5.524–6.760)|21.27→22.56|242→225|[図](measurements/cursor-warm-32.svg)・[CSV](measurements/cursor-warm-32.csv)|

連続検索は枝のみで8.0%、全ページ予熱で40.7%短縮。枝のみの重複検索でp95は36→37 µsに悪化した。32刻みでは従来の二分探索が動くため差を新方式の効果とはみなさない。4件の境界は暫定で、他のキー型での最適値は未確認。

### 233. WALの先頭フレームから一括書き込み用の容量を予約

c337ee1 → [064685a](https://github.com/YoshiakiNishimura/persist-collections/commit/064685a54a47c31b34b97fd94a79318a4eb586e4)。最初の符号化サイズにID伸長分の目安8バイトを加え、件数の下限（最大4096）を掛けて512 KiBまで予約する。確保できない場合や長さが不均一な場合も通常の伸長と16 MiBの検査を残す。Lean の reserveBound は飽和演算下での予約要求上限を証明する。実際の確保容量や速度は保証しない。同期と応答順序に変更なし。

WSLネイティブ release、index_recovery の frame_io_latency、JSON、16 KiB文字列、予熱後に64回確定、再起動後の全IDと値を照合。交互7組の中央値（最小–最大）。p95は各確定単位。

|件数|合計 ms|件/秒|p95 ms|比較|
|---|---|---|---|---|
|単件×64|442.907 (398–486)→459.051 (443–541)|144.5→139.4|8.382→8.888|[図](measurements/framehint-1.svg)・[CSV](measurements/framehint-1.csv)|
|16件×64|513.619 (438–626)→476.579 (455–557)|1993.7→2148.6|9.976→9.043|[図](measurements/framehint-16.svg)・[CSV](measurements/framehint-16.csv)|

16件一括の合計は7.2%、p95は9.4%短縮。予約処理を通らない単件でも合計が3.6%悪化しており、同期時間の変動を含む。両条件とも書き込み呼び出し中央値は256回で変化なし。先頭だけ長い場合は余分に予約することがある。

### 234. MVCCの履歴索引を直接デコード

f24206c → [81f4a95](https://github.com/YoshiakiNishimura/persist-collections/commit/81f4a95138cb6637470794622435497af55bcad1)。第229節のdecode_sliceを索引にも適用。CRC・ヘッダ・末尾・世代・境界の確認順を維持。Lean の directorySlice は同じバイト列とデコーダに対して後続の検査結果がエラーを含めて一致することを示す。Postcard内部は対象外。

WSL ネイティブ release、delta_index_io、WIDE_DELTA=1、Postcard、偶数131,072キー、履歴4,096ブロック、4スレッド計64件の読み取り専用検証。16点は SPARSE_DELTA=1。交互7組の中央値（最小–最大）。競合は再試行なしで拒否まで。

|点・競合|合計 ms|検証/秒|p95 ms|比較|
|---|---|---|---|---|
|16・なし|19.512 (18.22–20.99)→18.710 (18.25–21.64)|3280→3421|1.226→1.177|[図](measurements/dir-slice-false.svg)・[CSV](measurements/dir-slice-false.csv)|
|16・あり|19.704 (18.11–20.76)→17.740 (17.36–20.42)|3248→3608|1.261→1.069|[図](measurements/dir-slice-true.svg)・[CSV](measurements/dir-slice-true.csv)|
|1・なし|18.056 (16.61–18.58)→17.713 (16.43–19.04)|3545→3613|1.136→1.105|[図](measurements/dir-one-false.svg)・[CSV](measurements/dir-one-false.csv)|
|1・あり|17.516 (17.03–17.94)→18.215 (16.46–18.76)|3654→3514|1.088→1.152|[図](measurements/dir-one-true.svg)・[CSV](measurements/dir-one-true.csv)|

16点の合計は4.1%・10.0%短縮。1点で競合すると4.0%悪化。測定範囲が重なり、単一キーで安定した改善は確認できなかった。索引の展開先Vecと検証コストは残る。

### 235. 副窓の縮小を避ける案は不採用

f4fe26b → [実験差分と境界テスト f110d7a](https://github.com/YoshiakiNishimura/persist-collections/commit/f110d7a6ef4cb7691991231e5a85d253a2fafce2)。ファイル末尾で短く読んだ後も初期化済みの長さを保持する[試作](measurements/secondary-reuse.patch)を比較した。第230節と同じWSLネイティブ release、Postcard 1,600万件、アドレス空間32 MiB、adaptive 256 N 4096 4096。100件×256回または100万件×16回。cold は DONTNEED 依頼、warm は事前走査。交互7組の中央値（最小–最大）。

|条件|合計 ms 既存→試作|百万件/秒|走査中央値 µs|比較|
|---|---|---|---|---|
|cold100|111.889 (91.458–150.591)→107.798 (102.866–137.272)|0.229→0.237|399.522→395.739|[図](measurements/secondary-reuse-cold100.svg)・[CSV](measurements/secondary-reuse-cold100.csv)|
|warm100|1.388 (1.297–1.722)→1.405 (1.230–1.698)|18.448→18.221|5.074→5.073|[図](measurements/secondary-reuse-warm100.svg)・[CSV](measurements/secondary-reuse-warm100.csv)|
|cold1000000|196.143 (191.478–211.275)→202.160 (198.116–213.233)|81.573→79.145|12574.013→12688.822|[図](measurements/secondary-reuse-cold1000000.svg)・[CSV](measurements/secondary-reuse-cold1000000.csv)|
|warm1000000|145.341 (143.451–151.185)→159.678 (151.651–161.114)|110.086→100.201|9168.011→9789.323|[図](measurements/secondary-reuse-warm1000000.svg)・[CSV](measurements/secondary-reuse-warm1000000.csv)|

100万件の合計はcoldで3.1%、warmで9.9%悪化。短い読み取り後の再拡張頻度は未計測で原因は未確定。実装は従来通りとし、ファイルが伸びても固定版の末尾より先を参照しない回帰テストを残した。Lean の reusePrefix と pageSlice を再検証した。

### 236. 少量の履歴回収で最大ヒープを使う

80dd7ce → [50498b2](https://github.com/YoshiakiNishimura/persist-collections/commit/50498b2c39898739d1d18e906066a3a3b1054f89)。未整列で4,096件以上、世代番号が密で回収枠が2〜32件の場合、重複検査後に最古の候補だけを保持。ヒープが満杯なら最大候補より新しい世代の適格性検査を省く。予約失敗時は既存の分割選択に戻る。ピン検査や削除直前の保護判定は維持。Lean の heapReject と heapReplace は候補の棄却・交換で選択境界を保つことを証明した。標準ライブラリのヒープと移動処理は全件整列との比較テストで確認した。

WSLネイティブ release、history_latency の orphan_delta_budget、読者なし、空の孤立ファイル8,192件。毎回16件ずつ32回、同じディレクトリで保持設定0の後に8。最後に削除された世代を照合。交互7組の中央値（合計の最小–最大）。

|保持設定|合計 ms|ファイル/秒|p95 µs|最大 µs|比較|
|---|---|---|---|---|---|
|0|88.149 (85.25–90.03)→86.566 (85.95–93.32)|5808→5915|3425→3456|5813→5724|[図](measurements/heapgc-0.svg)・[CSV](measurements/heapgc-0.csv)|
|8|83.542 (71.25–86.42)→80.176 (78.75–99.58)|6129→6386|3067→3124|3364→3353|[図](measurements/heapgc-8.svg)・[CSV](measurements/heapgc-8.csv)|

合計中央値は1.8%・4.0%短縮したが、ばらつきは大きくp95は両方で悪化した。保持設定の間で残存件数も異なる。長時間の負荷平準化や読者が多い場合の効果は未確認。

### 237. B+木のキャッシュ衝突時に隣のスロットも使う

7d45076 → [f9a60b8](https://github.com/YoshiakiNishimura/persist-collections/commit/f9a60b802cbb8277f8c1d2547e255335dc86d654)。全ページキャッシュの2,048スロット構成で隣接2枠を共有し、両方埋まった場合は既存のHashMapに格納する。FIFO順と容量計算は維持。Lean の pairedTable_eq は各枠が固定版のページを保持する前提で、どちらの枠から取得しても直接読み取りと一致することを示す。退避・再利用・衝突はRustテストで確認。

WSLネイティブ release、cached_keys、Postcard、16,384キー、全ページ予熱（8,192ページ・16 MiB上限）、刻み7,919で32周524,288回のget。全結果を照合しミス0。交互7組を2回実施した中央値（合計の最小–最大）。p95は周ごとの1件平均から算出。

|キーと試行|合計 ms|百万件/秒|p95 ns|比較|
|---|---|---|---|---|
|整数 1|24.181 (23.360–26.389)→23.420 (22.213–23.666)|21.681→22.386|54.720→50.930|[図](measurements/pairedslot-0.svg)・[CSV](measurements/pairedslot-0.csv)|
|64桁文字列 1|115.668 (110.544–121.671)→118.446 (115.112–133.340)|4.533→4.426|275.170→299.210|[図](measurements/pairedslot-64.svg)・[CSV](measurements/pairedslot-64.csv)|
|整数 2|23.937 (23.494–25.427)→22.759 (22.528–23.486)|21.902→23.037|50.730→47.820|[図](measurements/pairedslot-repeat-0.svg)・[CSV](measurements/pairedslot-repeat-0.csv)|
|64桁文字列 2|119.207 (110.044–131.718)→120.673 (114.659–128.396)|4.398→4.345|293.300→311.940|[図](measurements/pairedslot-repeat-64.svg)・[CSV](measurements/pairedslot-repeat-64.csv)|

整数は3.1%・4.9%短縮。文字列は2.4%・1.2%悪化した。比較コストや配置の異なるキーで一律の改善は確認できない。小規模キャッシュと枝専用キャッシュは従来の1枠方式を維持した。

### 238. WALの初回単件で追加の待ち時間を省く

01fec61 → [b5cf8b6](https://github.com/YoshiakiNishimura/persist-collections/commit/b5cf8b6658aee240d84236f47a3f716c9b47edb1)。`WalInbox::serve_prompt` を追加。初回の即時受信が1件、または直前のグループが1件なら、受信済み分をそのまま提出する。それ以外はserve_demandと同じ。既定動作は維持。Lean の promptDrain は待ち時間の設定上限、追加受信ゼロの条件、件数上限、受信順序の保存を示す。実時間やOSのスケジューリングは保証しない。ローカル同期後に応答する境界は共通で、複製確認を含まない。

WSL ネイティブ release、wal_queue の window_wal_latency、JSON、Rebuild、各クライアント16件の同期insert、上限16件。再起動後の全IDと文字列を照合。demand→prompt、交互7組の中央値（最小–最大）。合計にスレッド起動を含む。

|待ち上限・並列数|合計 ms|件/秒|p95 ms|比較|
|---|---|---|---|---|
|2 ms・1|112.937 (109–118)→106.980 (98–116)|141.7→149.6|9.075→8.544|[図](measurements/prompt-2-16.svg)・[CSV](measurements/prompt-2-16.csv)|
|2 ms・8|113.118 (108–146)→109.456 (100–120)|1132→1169|9.703→9.404|[図](measurements/prompt-2-128.svg)・[CSV](measurements/prompt-2-128.csv)|
|20 ms・1|139.196 (133–154)→123.542 (101–160)|114.9→129.5|28.056→8.962|[図](measurements/prompt-20-16.svg)・[CSV](measurements/prompt-20-16.csv)|
|20 ms・8|143.326 (134–149)→140.736 (120–275)|893→910|28.516→28.946|[図](measurements/prompt-20-128.svg)・[CSV](measurements/prompt-20-128.csv)|

単独クライアントで合計5.3%・11.2%短縮。16件のp95は最大値で初回待ちの影響が大きい。8並列・20 msでは最遅回が大幅に悪化した。急な負荷増加で同期回数が増える可能性があり、定常時の改善率には換算できない。

### 239. MVCCで選択した履歴ブロック間の短い隙間をまとめて読む

0f05248 → [5deb671](https://github.com/YoshiakiNishimura/persist-collections/commit/5deb6718e84f56b8fb6e7388d195b7374d4eaf6e)。密な検索経路で隙間が次の選択ブロック長以下かつ4 KiB以下なら、合計16 KiBまで一括取得する。選択部分だけを個別にCRC検証して処理し、短い読み取りで失敗した場合は個別取得する。CRC不一致は再試行しない。Lean の gapSlice は隙間をまたいだ次の選択区間の一致と、一括要求量が選択量の2倍以下に収まる帰納ステップを示す。再試行や物理I/O量はこの上限の対象外。

WSLネイティブ release、delta_index_io、Postcard、偶数131,072キー、4スレッドで読み取り専用検証64件。飛び石はWIDE_DELTA・SPARSE_DELTA・STRIDED_POINTSを1にし128刻みの1,024点と競合判定用の1点。連続は第224節の点と範囲の混合。交互7組の中央値（最小–最大）。

|入力・競合|合計 ms|検証/秒|p95 ms|read系呼び出し|比較|
|---|---|---|---|---|---|
|飛び石・なし|146.327 (141–149)→122.914 (122–130)|437→521|9.238→7.732|65989→5445|[図](measurements/gap-read-false.svg)・[CSV](measurements/gap-read-false.csv)|
|飛び石・あり|145.555 (141–149)→122.977 (122–125)|440→520|9.033→7.654|65988→5444|[図](measurements/gap-read-true.svg)・[CSV](measurements/gap-read-true.csv)|
|連続・なし|223.967 (220–238)→224.344 (220–240)|286→285|14.062→14.172|5444→5444|[図](measurements/gap-dense-false.svg)・[CSV](measurements/gap-dense-false.csv)|
|連続・あり|223.638 (220–231)→227.137 (222–232)|286→282|14.072→14.282|5444→5444|[図](measurements/gap-dense-true.svg)・[CSV](measurements/gap-dense-true.csv)|

飛び石は合計16.0%・15.5%短縮。連続は0.2%・1.6%悪化。読み取り回数の減少と引き換えに不要なバイトも取得するため、低帯域環境での効果は未確認。競合は拒否までで、再試行や書き込みの確定を含まない。

### 240. 読み取り終端の4 KiB整列と主窓の拡大を個別比較

7511060 → [実験差分と証明 88422c1](https://github.com/YoshiakiNishimura/persist-collections/commit/88422c152bd26657abe280bfd372345cc41f44b5)。Aは主窓上限256 KiBで[終端を切り下げる案](measurements/aligned-end.patch)。Bは整列せず主窓上限を256 KiBから1 MiBに変更。Lean の alignedEnd は保持中の接頭辞より先まで読める場合に限って境界を調整し、短縮量が4096バイト未満でレコード取得結果が一致することを示す。

WSLネイティブ release、range_io、Postcard 1,600万件、アドレス空間32 MiB、adaptive、初期幅・副窓とも4 KiB。100件×256回または100万件×16回、全件照合。cold は DONTNEED 依頼、warm は事前走査。各案交互7組の中央値（最小–最大）。

|案・条件|合計 ms|百万件/秒|走査中央値 µs|read系回数|比較|
|---|---|---|---|---|---|
|A cold100|122.079 (111.977–138.434)→114.104 (96.797–160.183)|0.210→0.224|452.439→429.059|1898→1898|[図](measurements/aligned-end-cold100.svg)・[CSV](measurements/aligned-end-cold100.csv)|
|A warm100|1.383 (1.147–1.969)→1.300 (1.220–1.373)|18.510→19.699|5.063→4.936|1898→1898|[図](measurements/aligned-end-warm100.svg)・[CSV](measurements/aligned-end-warm100.csv)|
|A cold1000000|186.266 (182.464–210.140)→188.380 (182.840–207.106)|85.899→84.935|11292.622→11719.830|8822→8830|[図](measurements/aligned-end-cold1000000.svg)・[CSV](measurements/aligned-end-cold1000000.csv)|
|A warm1000000|144.927 (141.809–146.177)→141.467 (136.898–153.234)|110.401→113.101|9010.031→8743.993|8822→8830|[図](measurements/aligned-end-warm1000000.svg)・[CSV](measurements/aligned-end-warm1000000.csv)|
|B cold100|115.864 (109.051–132.035)→123.446 (106.900–150.065)|0.221→0.207|422.998→434.263|1898→1898|[図](measurements/primary1m-cold100.svg)・[CSV](measurements/primary1m-cold100.csv)|
|B warm100|1.279 (1.132–1.658)→1.262 (1.111–1.313)|20.013→20.290|4.785→4.682|1898→1898|[図](measurements/primary1m-warm100.svg)・[CSV](measurements/primary1m-warm100.csv)|
|B cold1000000|192.032 (186.767–216.313)→191.150 (190.481–193.547)|83.319→83.704|11557.838→11557.574|8822→8446|[図](measurements/primary1m-cold1000000.svg)・[CSV](measurements/primary1m-cold1000000.csv)|
|B warm1000000|143.208 (141.576–153.303)→146.913 (141.653–148.548)|111.726→108.908|8992.606→9004.288|8822→8446|[図](measurements/primary1m-warm1000000.svg)・[CSV](measurements/primary1m-warm1000000.csv)|

100万件でAはwarmで2.4%短縮したがcoldでは1.1%悪化し、読み取り回数も8回増えた。100件では上限に達せず整列の効果は判別できない。Bは読み取り回数が4.3%減る一方、warmの時間が2.6%増え、最大常駐メモリの中央値も2,728→3,476 KiBに増加した。両案とも既定には採用せず、Bは既存APIで選択可能。OSキャッシュは制限外。

### 241. GCの削除上限を前回実績から段階的に増やす

e65e50f → [ad2b6a9](https://github.com/YoshiakiNishimura/persist-collections/commit/ad2b6a97cfda5ea8523e4832f26d8249d411baea)。ストアごとに `let mut ramp = HistoryRamp::new(16, 256);` を保持し、周期ごとに `ramp.collect(&tree, HistoryGcStrategy::Watermark, 0)?;` を呼ぶ。既存の3方式に適用できる。成功時の履歴削除数にその4分の1（最低1）を足し、初期値と上限の範囲で次の枠を決める。失敗時は枠を維持。再起動時は初期値から開始する。ピン削除枠は別で、1回の総削除数は枠の最大2倍。Lean の rampBound と rampPaced は上限・空振り時のリセット・正の候補数と上限に対する正の予算を示す。時間制限は保証しない。

WSLネイティブ release、history_latency の ramp_backlog、GC_RAMP=old/new、読者なしのWatermark。空の一時ファイル1,024件を4回投入し、各山で空振りまで回収。作成時間は除外し全4,096件の削除を確認。固定上限256と段階式を交互7組で比較した中央値（最小–最大）。[生データ](measurements/gcramp.csv)

|指標|固定上限|段階式|
|---|---:|---:|
|1回の最大削除数|256|129|
|呼び出し回数|92|124|
|p50 ms|1.167|1.320|
|p95 ms|2.506 (2.288–2.859)|1.893 (1.695–2.311)|
|最大 ms|3.514|2.900|
|合計 ms|122.707 (121.279–145.632)|166.104 (153.124–180.549)|
|ファイル/秒|33,380|24,659|

p95は24.5%短縮したが、再走査が増え、同量の回収にかかる合計時間は35.4%増えた。各回の停止時間を重視する場合の選択肢として追加した。長期運用や書き込み側の待ち時間は未測定。

![1回のp95](measurements/gcramp.svg)
![同量の回収時間](measurements/gcramp-total.svg)

### 242. B+木のキャッシュでアドレスとページを別の配列にする

3a82871 → [5aff61d](https://github.com/YoshiakiNishimura/persist-collections/commit/5aff61da0d214e844691ded556ab4d4e19adc922)。隣接する候補のアドレスを連続したu64配列に配置。タグが一致しても同じ位置にページがなければミスとして扱う。Lean の splitSlot_eq は空き枠に古いタグが残っても取得結果が変わらないことを示す。FIFO退避と衝突はRustで確認した。

第237節と同じWSLネイティブ release、cached_keys、Postcard、16,384キー、全ページ予熱、刻み7,919で32周524,288回のget、ミス0。各試行は交互7組の中央値（合計の最小–最大）。p95は周ごとの1件平均から算出。最初の2試行で方向が揃わなかったため、追加試行では両バイナリをtasksetでWSLの論理CPU 2に固定した。

|試行・キー|合計 ms|百万件/秒|p95 ns|比較|
|---|---|---|---|---|
|1・整数|24.249 (22.594–29.146)→24.413 (21.589–28.241)|21.62→21.48|63.46→59.27|[図](measurements/tags-csv-0.svg)・[CSV](measurements/tags-csv-0.csv)|
|1・64桁文字列|143.336 (107.046–218.600)→138.948 (116.303–151.896)|3.66→3.77|380.94→438.35|[図](measurements/tags-csv-64.svg)・[CSV](measurements/tags-csv-64.csv)|
|2・整数|26.369 (22.981–28.546)→23.659 (21.653–24.929)|19.88→22.16|82.50→64.56|[図](measurements/tags-second-0.svg)・[CSV](measurements/tags-second-0.csv)|
|2・64桁文字列|123.913 (115.240–147.585)→128.848 (108.868–143.750)|4.23→4.07|311.86→299.54|[図](measurements/tags-second-64.svg)・[CSV](measurements/tags-second-64.csv)|
|CPU固定・整数|22.953 (22.476–30.292)→22.144 (21.571–26.426)|22.84→23.68|52.73→46.21|[図](measurements/tags-pinned-0.svg)・[CSV](measurements/tags-pinned-0.csv)|
|CPU固定・64桁文字列|112.000 (109.535–125.168)→108.760 (106.956–112.752)|4.68→4.82|274.10→232.45|[図](measurements/tags-pinned-64.svg)・[CSV](measurements/tags-pinned-64.csv)|

CPU固定では整数3.5%、文字列2.9%短縮。固定なしでは整数が0.7%悪化と10.3%短縮、文字列が3.1%短縮と4.0%悪化だった。一般的な性能向上は未確認。タグ配列の確保が1回増え、初回読み込みやキャッシュ不足時のコストは未測定。

### 243. WALのファイル記述子再利用は単件更新で不採用

741d130 → [実験と証明 dce3fe8](https://github.com/YoshiakiNishimura/persist-collections/commit/dce3fe8b3e637d2d54dd7268a5d7b3ea93ddfaad)。[Unix向け試作とテスト](measurements/loghandle.patch)で前回確定したファイルのデバイスとinodeを照合して再利用。チェックポイントで破棄し、差し替え時は停止。退避・長さ検査・同期・応答順序は維持。Lean の reusedAppend はロック下で同一ファイルを指し同じ位置に移動した前提で短い書き込みを含む結果が一致することを示す。OSの名前解決は証明対象外。

WSLネイティブ release、index_recovery の frame_io_latency、JSON、Rebuild、16 KiB文字列、予熱後64回確定、再起動後に全IDと本文を照合。WAL_HANDLE=old→new。通常と同期スレッド再利用（WAL_WORKERS=new）を各7組交互測定。中央値（最小–最大）、p95は確定単位。

|同期・件数|合計 ms|件/秒|p95 ms|比較|
|---|---|---|---|---|
|通常・1|440.214 (398–530)→479.970 (408–762)|145→133|8.104→8.680|[図](measurements/loghandle-1.svg)・[CSV](measurements/loghandle-1.csv)|
|通常・16|512.758 (457–563)→493.441 (437–602)|1997→2075|9.715→9.080|[図](measurements/loghandle-16.svg)・[CSV](measurements/loghandle-16.csv)|
|再利用・1|454.411 (387–706)→471.413 (417–545)|141→136|8.463→9.573|[図](measurements/pooledhandle-1.svg)・[CSV](measurements/pooledhandle-1.csv)|
|再利用・16|509.758 (386–553)→468.629 (421–675)|2009→2185|9.082→8.832|[図](measurements/pooledhandle-16.svg)・[CSV](measurements/pooledhandle-16.csv)|

16件一括は合計3.8%・8.1%短縮したが、単件は9.0%・3.7%悪化した。いずれもばらつきが大きく、追加の照合とファイル保持の利点は確定できないため製品コードは変更しなかった。

### 244. MVCCの点と範囲を一つのカーソルで照合

ba8d62d → [6ed659b](https://github.com/YoshiakiNishimura/persist-collections/commit/6ed659b2e5567b193ec35afe10d8b982a1d0ae1f)。点を両端が等しい閉区間とし、点と範囲の合計が履歴ブロック数以下の混合検索で下端順に併合する。現キーより上端が小さいものだけを捨て、世代ごとに再開する。全レコードの検証は維持。Lean の mixedProbe は下端順と併合内容を前提に、現在と以降のキーで点または範囲への所属判定と一致することを示す。Rustでは重なり・重複照合・最大キーを含む256通りの入力を単純な照合と比較した。

第229節と同じWSLネイティブ release、Postcard、delta_index_io。偶数131,072キー、点と範囲各2,048、4スレッドで読み取り専用検証64件。交互7組の中央値（最小–最大）。競合は拒否までで再試行なし。

|競合|合計 ms|検証/秒|p95 ms|比較|
|---|---|---|---|---|
|なし|237.833 (220–264)→225.561 (218–234)|269→284|15.674→14.413|[図](measurements/merged-key-false.svg)・[CSV](measurements/merged-key-false.csv)|
|あり|232.877 (219–243)→229.515 (218–246)|275→279|15.160→14.785|[図](measurements/merged-key-true.svg)・[CSV](measurements/merged-key-true.csv)|

合計時間は5.2%・1.4%短縮。read系呼び出し中央値はすべて5,444回。競合時のp50は7.998→8.625 msに悪化した。ばらつきが大きく、混合検索全般の改善率には換算できない。

### 245. 検索範囲に完全に含まれる葉の比較を省く

ca89171 → [163496f](https://github.com/YoshiakiNishimura/persist-collections/commit/163496f46a0ad5f318d84b51c5ed910145ececae)。各ページで順序を検証した後、葉の先頭と末尾が閉区間内なら全行を順番に渡す。部分一致では従来の各行判定を使い、コールバックが失敗すればその時点で停止する。Lean の coveredLeaf は整列済みの非空の葉で、両端が収まればフィルター結果が元の列に一致することを示す。

第230節と同じWSLネイティブ release、range_io、Postcard 1,600万件、アドレス空間32 MiB、adaptive 256 N 4096 4096、100件×256回または100万件×16回。全キーと値を照合。cold は DONTNEED 依頼、warm は事前走査。交互7組の中央値（最小–最大）。

|条件|合計 ms|百万件/秒|走査中央値 µs|比較|
|---|---|---|---|---|
|cold100|164.596 (124–189)→150.943 (104–183)|0.156→0.170|493→500|[図](measurements/whole-leaf-cold100.svg)・[CSV](measurements/whole-leaf-cold100.csv)|
|warm100|1.284 (1.20–1.31)→1.332 (1.21–1.50)|19.93→19.22|4.67→4.78|[図](measurements/whole-leaf-warm100.svg)・[CSV](measurements/whole-leaf-warm100.csv)|
|cold100万|185.994 (177–208)→181.679 (178–200)|86.02→88.07|11275→11126|[図](measurements/whole-leaf-cold1000000.svg)・[CSV](measurements/whole-leaf-cold1000000.csv)|
|warm100万|149.084 (140–157)→142.545 (139–157)|107.32→112.24|9102→8890|[図](measurements/whole-leaf-warm1000000.svg)・[CSV](measurements/whole-leaf-warm1000000.csv)|

100万件の合計はcoldで2.3%、warmで4.4%短縮し、read系呼び出し中央値は8,822回のまま。warm100は3.7%悪化した。各条件の時間分布は重なり、OSキャッシュは制限外。ディスク自体の高速化は示していない。

### 246. 履歴GCの回収枠を一定数ずつ増やす

1191b47 → [d69283de5c60c1fe3a15c6ae03b5271c670517b2](https://github.com/YoshiakiNishimura/persist-collections/commit/d69283de5c60c1fe3a15c6ae03b5271c670517b2)。
WSLネイティブ領域、release の ramp_backlog で GC_RAMP=new（比例）と additive（加算）を交互順で7組比較。読み手なし、Watermark、保持0、空の履歴ファイルを1,024個ずつ4回投入し、各回アイドルまで回収した。初期16、上限256。加算は枠を使い切ると16増やし、一部回収時は実績と前回枠の半分の大きい方を採用。空振りで初期値に戻す。

|方式|回数|総時間 ms 中央値（範囲）|ファイル/秒|1回 p50 / p95 / 最大 ms（各中央値）|
|---|---:|---:|---:|---:|
|比例|124|161.49（149.10–173.97）|25,364|1.258 / 1.988 / 2.403|
|加算|112|152.56（134.44–162.08）|26,848|1.221 / 2.038 / 5.355|

総時間は5.5%短縮したが、p95は2.5%増え、最大遅延も悪化した。滞留解消向けの選択肢 HistoryRamp::with_additive_step とし、既定は比例を維持する。長時間の競合負荷は未測定。Lean の additiveBound は回収数が枠内という条件で上下限と増減規則を証明。Aeneas再抽出は既存カーネルと一致し、新しい制御コード自体は手書きモデルで検証した。

[生データ](measurements/gcadd.csv)

![総時間](measurements/gcadd-total.svg)
![回収遅延](measurements/gcadd.svg)

### 247. 単一クライアントの読み書き混合負荷

[テスト b5d7d38](https://github.com/YoshiakiNishimura/persist-collections/commit/b5d7d38)・[生データ](measurements/mixed247.csv)。性能変更を伴わない基準測定。WSLネイティブの一時領域で cargo test --locked --release --features postcard --test durable_sessions mixed_latency -- --ignored --nocapture を3回実行。Postcard、COW B+木、整数16,384件、seed 17、疑似乱数キー、更新割合を100操作ごとに固定。200操作予熱後2,000操作。直接getと1件ごとの永続コミット、値の照合と参照配列の更新を含む操作時間の合計から算出。再オープン後の全件照合は計測外。

|読取/更新|操作/秒 中央値（範囲）|全操作のp50 µs|p99 ms|
|---|---:|---:|---:|
|100/0|141,189（138,006–155,223）|6.06|0.015|
|95/5|7,761（5,327–9,214）|7.97|2.638|
|50/50|859（697–951）|116.47|4.253|

各分位も3回の中央値。全ページを予熱したセッションのキャッシュヒット性能とは条件が異なる。短時間で試行間のばらつきが大きく、混合の分位は更新単独の遅延を示さない。標準YCSBのスコアではない。通常テストでは別途16ラウンドの更新・削除・ロールバック・再オープン・範囲検索・一括検索をBTreeMapと照合する。

### 248. 4クライアントの同時確定とキーの偏り

[テスト 8f4b6e66cb241a6ddb04f6bdabd60e1e3c21b58e](https://github.com/YoshiakiNishimura/persist-collections/commit/8f4b6e66cb241a6ddb04f6bdabd60e1e3c21b58e)・[生データ](measurements/contention248.csv)。WSLネイティブ領域、release、Postcard、KeyRange、キャッシュ無効。cargo test --locked --release --features postcard --test durable_sessions contention_latency -- --ignored --nocapture を5回実行。毎回、別キー、集中の順。5個のカウンターを使い、同じ版で4件の加算を準備し、バリアで確定開始を揃えて50回反復。集中時は各クライアントが5回中4回同じキーを選ぶ。再試行なし。通常テストでも5回反復し、同じキーで成功は毎回1件、別キーは全件成功、再オープン前後の値は成功数と一致することを確認。

|負荷|成功/試行|成功/秒 中央値（範囲）|確定呼び出し p50 / p99 ms|
|---|---:|---:|---:|
|別キー|200/200|287.3（129.8–334.0）|7.98 / 27.58|
|80%集中|90/200|210.1（168.1–340.5）|5.37 / 21.73|

成功/秒には準備・スレッド作成と同期を含む。分位は競合拒否も含む各試行の中央値。集中時に短く見える遅延は成功した更新だけの応答時間ではない。実運用の競合率を推定するには自然到着と再試行込みの測定が必要。

![確定成功数](measurements/contention248.svg)

### 249. 葉あたり2件の一括検索

[測定コード aeeded5e3f456fe92a708b499e42c32b1a62d27f](https://github.com/YoshiakiNishimura/persist-collections/commit/aeeded5e3f456fe92a708b499e42c32b1a62d27f)。dcfc55b の get_sorted_batch で葉内カーソルの開始条件を4件から2件に変える試作。WSLネイティブ release、sorted_get batch、Postcard、131,072行、刻み8で4,096件×32回、予熱後に交互7組。中央値（最小–最大）、p95は一括呼び出し単位。

|キャッシュ|総時間 ms|百万件/秒|p95 µs|資料|
|---|---|---|---|---|
|全ページ|2.614（2.513–2.840）→2.421（2.331–3.545）|50.13→54.14|98→93|[図](measurements/skip-warm-8.svg)・[CSV](measurements/skip-warm-8.csv)|
|分岐のみ|21.315（20.822–21.925）→21.573（20.932–24.556）|6.15→6.08|727→776|[図](measurements/skip-get-8.svg)・[CSV](measurements/skip-get-8.csv)|

全ページ予熱時は7.4%短縮したが、分岐のみでは1.2%延びた。全条件で閾値を下げる変更は見送った。重複、連続、刻み16・32は経路が変わらない対照群。結果は measurements/skip-{warm,get}-{0,1,16,32}.csv。試作でRust関連180件が合格し、既存のカーソルのLean証明とカーネル再抽出を再確認した。

### 250. WALの退避データの形式確認を省く試作

4b29500 → [試作差分](measurements/retire250.patch)。排他ロック下で複製ディレクトリの公開に成功した直後だけ、形式の再確認を省いて退役処理を呼び出した。旧形式の復旧経路、同期、確定順は維持。第243節と同じWSLネイティブ release、frame_io_latency、JSON、Rebuild、16 KiB文字列、通常の同期、予熱後64回確定。交互7組、再起動後に全IDと本文を照合。中央値（最小–最大）、p95は確定単位。

|件数/確定|総時間 ms|件/秒|p95 ms|比較|
|---|---|---|---|---|
|1|486.38（446–559）→484.60（462–569）|131.6→132.1|9.031→8.871|[図](measurements/retire250-1.svg)・[CSV](measurements/retire250-1.csv)|
|16|517.84（486–576）→539.08（467–568）|1977→1900|9.778→10.382|[図](measurements/retire250-16.svg)・[CSV](measurements/retire250-16.csv)|

単件の差は0.4%未満で試行のばらつきが大きく、16件の総時間は4.1%延びたため不採用。試作でRust関連40件合格。既存のByteWrite証明とAeneas再抽出を再確認。OS上のファイル種別の判定は証明対象外。

### 251. MVCCの範囲を同じ配列内で併合する試作

eaae0d4 → [試作](measurements/ordered-ranges.patch)。端点の参照ペアを整列し、dedup_by で重なる区間を併合。第244節と同じWSLネイティブ release、Postcard、delta_index_io、131,072キー、点と範囲各2,048、4スレッドで64件検証、再試行なし。交互7組の中央値（最小–最大）。

|競合|合計 ms|検証/秒|p95 ms|比較|
|---|---|---|---|---|
|なし|223.20（221–229）→232.41（222–240）|286.7→275.4|13.959→14.663|[図](measurements/ordered-ranges-false.svg)・[CSV](measurements/ordered-ranges-false.csv)|
|あり|221.72（217–223）→227.64（219–251）|288.7→281.2|13.912→14.200|[図](measurements/ordered-ranges-true.svg)・[CSV](measurements/ordered-ranges-true.csv)|

合計時間がそれぞれ4.1%、2.7%延びたため現行を維持。[Leanの吸収則](https://github.com/YoshiakiNishimura/persist-collections/commit/8fc40a2a0860ba9fb09845512f300841081c493f)は両方式に共通する閉区間の併合1回で所属判定が保存されることを示す。整列・併合ループ全体は対象外。Rust関連141件合格、Aeneasカーネル再抽出一致。

### 252. 適応的な読み取り窓とLinuxの先読みヒント

[測定コード 3e0f21ae3465c31a5220200c95c4c9b2d9c92d4a](https://github.com/YoshiakiNishimura/persist-collections/commit/3e0f21ae3465c31a5220200c95c4c9b2d9c92d4a)。第245節と同じWSLネイティブ release、Postcard 1,600万行、アドレス空間32 MiB、range_io adaptive → adaptive-hint、引数 256 N 4096 4096。葉の窓が4 KiBから256 KiBに達し満杯になると、次の最大256 KiBにWILLNEEDを依頼する。100行×256回と100万行×16回で全行照合。交互7組の中央値（最小–最大）。coldはDONTNEED依頼であり物理ディスクアクセスを保証しない。warmは予熱後。

|条件|合計 ms|百万行/秒|走査中央値 µs|比較|
|---|---|---|---|---|
|cold100|143.56（122–215）→142.07（118–187）|0.178→0.180|549→518|[図](measurements/adaptive-hint-cold100.svg)・[CSV](measurements/adaptive-hint-cold100.csv)|
|warm100|1.275（1.17–1.61）→1.326（1.13–1.40）|20.08→19.30|4.69→4.91|[図](measurements/adaptive-hint-warm100.svg)・[CSV](measurements/adaptive-hint-warm100.csv)|
|cold100万|186.27（179–194）→187.62（181–204）|85.90→85.28|11143→11639|[図](measurements/adaptive-hint-cold1000000.svg)・[CSV](measurements/adaptive-hint-cold1000000.csv)|
|warm100万|134.58（131–145）→134.43（132–137）|118.89→119.02|8260→8286|[図](measurements/adaptive-hint-warm1000000.svg)・[CSV](measurements/adaptive-hint-warm1000000.csv)|

100行は窓が上限に届かない対照群。100万行でも総時間の差は1%未満で、既定のヒントなしを維持。Rust関連180件合格、Aeneas再抽出一致。LeanのhintBoundは助言範囲の上限を証明し、OSが先読みするかどうかは対象外。

### 253. 履歴GCの上限を256から64に下げる比較

[測定コード 7d7616f8633dfc143cadcfb10581ef0258e9e21a](https://github.com/YoshiakiNishimura/persist-collections/commit/7d7616f8633dfc143cadcfb10581ef0258e9e21a)。第246節と同じWSLネイティブ release、ramp_backlog、GC_RAMP=new（比例、初期16）、GC_CEILING=256 と64を交互に7組。読み手なし、Watermark、保持0、空ファイル1,024個を4回投入。各回アイドルまで回収して毎回上限と残数を検査。作成時間は除外。

|上限|回数|最多削除数/回|総時間 ms 中央値（範囲）|ファイル/秒|p50 / p95 / 最大 ms（各中央値）|
|---|---:|---:|---:|---:|---:|
|256|124|129|171.37（156–196）|23,901|1.327 / 1.925 / 3.598|
|64|136|64|194.77（175–222）|21,030|1.457 / 2.085 / 2.509|

上限64で試行ごとの最大時間の中央値は30.3%下がったが、p95は8.3%、総時間は13.7%増加。件数制限は時間上限を保証しない。短期間の滞留解消であり、長時間の並行負荷への効果は未確認。ライブラリの動作は変更せず。Rust関連140件合格。LeanのrampBound・rampPacedで回収枠の範囲を再確認し、Aeneasカーネル再抽出も一致。

[生データ](measurements/gccap253.csv)

![回収遅延](measurements/gccap253.svg)
![総時間](measurements/gccap253-total.svg)

### 254. 疎なキー列の一括検索

001211c → [実装と証明 828631bda6667fe306f1227ec0f4087f8bb286e0](https://github.com/YoshiakiNishimura/persist-collections/commit/828631bda6667fe306f1227ec0f4087f8bb286e0)。get_sparse_sorted_batch は昇順（重複可）の2番目のキーが次の子の境界以上なら、先頭1件だけを現在の子に渡す。LeanのsingletonFenceは先頭の経路が正しい前提で残り全件が境界以上であることを証明。Rustで重複、欠損、順序違反、キャッシュ退避を照合。関連180件合格、Aeneasの既存カーネル再抽出一致。

WSLネイティブ release、Postcard、整数131,072行、全ページ予熱、論理CPU 2固定、sorted_get batch → sparse。4,096件×32回、交互7組の中央値（最小–最大）。p95は一括呼び出し単位。

|刻み|総時間 ms|百万件/秒|p95 µs|比較|
|---|---|---|---|---|
|1|0.411（0.391–0.697）→0.437（0.397–0.481）|319.06→300.27|20→15|[図](measurements/final-fence-1.svg)・[CSV](measurements/final-fence-1.csv)|
|16|5.512（5.204–5.667）→5.321（5.028–5.765）|23.78→24.63|190→192|[図](measurements/final-fence-16.svg)・[CSV](measurements/final-fence-16.csv)|
|32|5.762（5.522–6.226）→5.655（5.459–6.267）|22.75→23.18|206→207|[図](measurements/final-fence-32.svg)・[CSV](measurements/final-fence-32.csv)|

刻み16と32では総時間が3.5%、1.9%短縮。ばらつきが重なりp95は改善せず、連続キーは6.3%延びたので既定のget_sorted_batchは維持。追加の[4重複](measurements/final-fence-0.csv)・[刻み8](measurements/final-fence-8.csv)。試作時の別バイナリ比較は measurements 内の single-fence（分岐のみ）、warm-fence（全ページ）、pin-fence（全ページ・CPU固定）に収録。

### 255. WALの単件確定後に追加の到着を待つ条件

8631b29 → [試作](measurements/burst255.patch)。serve_promptで前回が1件でも今回すでに2件以上なら、前回所要時間の半分と2 msの小さい方まで追加を待つ。WSLネイティブ release、JSON、Rebuild、window_wal_latency、WAL_POLICY=prompt、WAL_WAIT_US=2000、上限16、各クライアント16件。再起動後にIDと本文を照合。交互7組の中央値（最小–最大）。

|クライアント|総時間 ms|件/秒|応答p95 ms|比較|
|---|---|---|---|---|
|1|134.15（120–216）→136.53（104–193）|119.3→117.2|10.41→9.98|[図](measurements/burst255-16.svg)・[CSV](measurements/burst255-16.csv)|
|8|130.76（125–205）→143.65（110–188）|978.9→891.1|11.09→14.30|[図](measurements/burst255-128.svg)・[CSV](measurements/burst255-128.csv)|

単独は待機条件が変わらない対照群。8クライアントでは総時間が9.9%延びた。変更条件の成立回数は未計測で、ばらつきも大きく、改善を確認できないため不採用。[LeanのburstDrain](https://github.com/YoshiakiNishimura/persist-collections/commit/322c473172fda20e97b6573e8e193c7ced59e13b)は待機予算と受信数の条件下での順序・件数を検証。実時間の上限は保証しない。Rust関連40件合格、Aeneasカーネル再抽出一致。

### 256. MVCCで同じ範囲の連続した検証をまとめる

b6f6245 → [実装と証明 61b526dcb35b67d136adb6bbbc3871cf418ce081](https://github.com/YoshiakiNishimura/persist-collections/commit/61b526dcb35b67d136adb6bbbc3871cf418ce081)。KeyRangeの点検証が済んでから、範囲リストで隣り合う同一閉区間を1回だけ検証する。利用者の読み取りでは毎回トランザクション内の変更を反映。LeanのduplicateScanは固定した2版で判定が一定なら重複を1つ除いても最初の競合が同じことを証明。I/OエラーやRustのdedup自体は対象外。範囲端への挿入と未確定変更を含むRust関連142件合格、Aeneasカーネル再抽出一致。

WSLネイティブ release、Postcard、contended_key_range、MVCC_OVERLAP=1 TRACK_WIDTH=256 TRACK_MODE=new MVCC_REPEAT=1 または8。8,192件中の先頭256件を指定回数走査し、同じ256点を読み、範囲外の1点を更新。4スレッド×12回、別キーは48件確定、同じキーは12件確定・36件拒否、再試行なし。交互7組の中央値（最小–最大）。総時間は読み取りと待機込み、確定呼び出しの中央値には拒否も含む。

|走査回数・更新先|合計 ms|確定/秒|確定呼び出し µs|比較|
|---|---|---|---|---|
|1・別|130.60（112–194）→123.78（102–276）|368→388|6364→5622|[図](measurements/repeat256-1false.svg)・[CSV](measurements/repeat256-1false.csv)|
|1・同|39.16（34–112）→38.28（31–76）|306→314|2495→2406|[図](measurements/repeat256-1true.svg)・[CSV](measurements/repeat256-1true.csv)|
|8・別|125.67（117–143）→111.84（108–125）|382→429|6162→5516|[図](measurements/repeat256-8false.svg)・[CSV](measurements/repeat256-8false.csv)|
|8・同|36.33（35–63）→34.19（32–42）|330→351|2376→1986|[図](measurements/repeat256-8true.svg)・[CSV](measurements/repeat256-8true.csv)|

8回走査の総時間は別キーで11.0%、同じキーで5.9%短縮。1回の対照群でも変動があり、重複の少ない負荷には一般化できない。同じキーでは点競合で早期終了した処理に範囲の省略は効かない。

### 257. 副窓の末尾を次の読み込みに引き継ぐ試作

0948ba5 → [試作](measurements/secondary-prefix.patch)。固定された版の副窓に次のページの先頭部分が残っていれば、バッファの縮小前に移し、足りない部分だけを要求する。[LeanのboundedCarry](https://github.com/YoshiakiNishimura/persist-collections/commit/6cdc14d36b01764c2be9f71430601e2428e10c24)は同一バイト列から補充する場合、短い読み取りでも有効長が窓に収まり内容が対応する区間と一致することを示す。Rust関連181件合格、Aeneasカーネル再抽出一致。

第245節と同じWSLネイティブ release、Postcard 1,600万行、アドレス空間32 MiB、range_io adaptive 256 N 4096 4096。100行×256回と100万行×16回、全行照合。coldはDONTNEED依頼、warmは予熱後。交互7組の中央値（最小–最大）。

|条件|合計 ms|百万行/秒|走査中央値 µs|比較|
|---|---|---|---|---|
|cold100|118.76（101–178）→119.70（93–137）|0.216→0.214|432→447|[図](measurements/secondary-prefix-cold100.svg)・[CSV](measurements/secondary-prefix-cold100.csv)|
|warm100|1.264（1.15–1.41）→1.251（1.16–1.45）|20.25→20.47|4.61→4.66|[図](measurements/secondary-prefix-warm100.svg)・[CSV](measurements/secondary-prefix-warm100.csv)|
|cold100万|186.96（177–197）→185.48（181–188）|85.58→86.26|11204→11646|[図](measurements/secondary-prefix-cold1000000.svg)・[CSV](measurements/secondary-prefix-cold1000000.csv)|
|warm100万|141.57（131–144）→143.27（141–150）|113.02→111.68|8494→9040|[図](measurements/secondary-prefix-warm1000000.svg)・[CSV](measurements/secondary-prefix-warm1000000.csv)|

読み取り呼び出し数の中央値はどちらも短距離1,898、長距離8,822。引き継いだバイト数は未計測。総時間に一貫した改善がなく、副窓は従来の読み直しを維持した。

### 258. 継続的な投入と突発的な滞留を組み合わせた履歴GC

[試験・証明 fdfd4542fb5281e3b48670c97454b09ab4abd409](https://github.com/YoshiakiNishimura/persist-collections/commit/fdfd4542fb5281e3b48670c97454b09ab4abd409)・[全試行CSV](measurements/gc258.csv)。WSLネイティブ領域、release、history_latency の sustained_backlog。毎回8個、さらに1・51・101・151回目に1,024個ずつ空の一時ファイルを作成。200回の投入後も空になるまで回収。全5,696個、Watermark、保持0、読み手なし。GC_RAMP=fixed（上限256固定）、proportional（初期16、上限256）、additive（同、加算16）を順番を回して各7回。作成・検査を除く回収時間。実際の並行更新や長時間運用は未測定。

|回収枠|合計 ms 中央値（範囲）|ファイル/秒|p50 / p95 / p99 ms（各中央値）|回収直後の最多残数|
|---|---|---|---|---|
|固定|297.75（261–468）|19,131|1.309 / 2.442 / 3.268|800|
|比例|301.96（265–345）|18,863|1.335 / 2.242 / 3.037|1,040|
|加算|315.38（264–350）|18,061|1.253 / 2.419 / 2.760|1,040|

全21試行で周期末の最大残数は24個。投入停止後9回で空になった。毎回の回収目標は対象数の4分の1を切り上げ、枠で制限する。LeanのsteadyEightは残数21〜24に8個追加し枠が8以上なら、抽出した計算が8個を返し、その通り回収しても残数が変わらないことを示す。個々のファイルの待ち時間は保証しない。Rust関連141件合格、Aeneas再抽出一致。

加算は固定比でp99の中央値が15.6%低く、合計時間は5.9%長い。p99の範囲は固定2.72〜6.46 ms、加算2.41〜5.03 msで重なる。既定の変更はなし。

![固定と比例](measurements/gc258-proportional.svg)
![固定と加算](measurements/gc258-additive.svg)

### 259. 32ページのキャッシュをどの階層に使うか

[測定コードと証明 e5826804b9bef5c3cdd96c202e1a7dc0543463ed](https://github.com/YoshiakiNishimura/persist-collections/commit/e5826804b9bef5c3cdd96c202e1a7dc0543463ed)。WSLネイティブ release、論理CPU 2固定、Postcard 16,384整数キー、CachePolicy::All（32ページ、64 KiB）。depth_skew all と top2 を交互7組。get_with_cache_depth の上限なしと上位2階層を比較。seed 17で全域から疑似乱数で選ぶ条件と、10件中9件を先頭64キーから選ぶ条件。各2,048件予熱後、65,536件を全件照合。中央値（最小–最大）、p95は2,048件単位の平均から算出。

|分布|合計 ms|百万件/秒|p95 ns|ページヒット率|比較|
|---|---|---|---|---|---|
|全域|45.795（45.33–49.60）→41.051（39.42–42.94）|1.43→1.60|785→697|48.4%→50.0%|[図](measurements/depth259-false.svg)・[CSV](measurements/depth259-false.csv)|
|集中|9.480（9.33–10.58）→38.295（37.04–41.47）|6.91→1.71|173→628|93.7%→50.0%|[図](measurements/depth259-true.svg)・[CSV](measurements/depth259-true.csv)|

全域では上位2階層に絞ると退避回数が135,286から0になり総時間が10.4%短縮。集中時は葉の再利用を失い約4倍の時間がかかった。深さ制限によるバイパスはミスに含む。OSキャッシュは破棄していない。分布に応じた既存APIの使い分けであり既定は維持。LeanのdepthTraceは各アクセス時のキャッシュが同じ固定版と整合する前提で、深さ制限によらずページ列が一致することを示す。Rust関連181件合格、Aeneasカーネル再抽出一致。

### 260. WALのグループ確定と同期スレッド再利用の組み合わせ

[試験と証明 825d299e79f8cf1c4133f475c93ee51591ed7f50](https://github.com/YoshiakiNishimura/persist-collections/commit/825d299e79f8cf1c4133f475c93ee51591ed7f50)・[全試行CSV](measurements/wal260.csv)。WSLネイティブ release、JSON、Rebuild、window_wal_latency。WAL_BENCH_BYTES=64（識別文字列に64バイト追加）、各クライアント16件、予熱1件、上限16件、WAL_WAIT_US=2000。WAL_POLICY は mutex（単件直列）、fixed（固定待ち）、prompt（需要に応じて待機を省略）。WAL_POOL=on で退避コピーの同期スレッドを再利用。5条件の順を回し各7回、再オープン後に全IDと本文を照合。総時間は起動・待機込み、中央値（最小–最大）。p99は個別応答の試行内分位の中央値で、16件では最大値と同じ。

|接続数・方式|総時間 ms|件/秒|p50 / p99 ms|
|---|---|---|---|
|1・mutex|112.8（103–128）|142|6.90 / 8.44|
|1・[fixed](measurements/wal260-fixed16.svg) 通常→再利用|158.4（148–197）→151.1（143–168）|101→106|9.31 / 14.03→9.12 / 11.48|
|1・[prompt](measurements/wal260-prompt16.svg) 通常→再利用|114.8（103–148）→113.7（98–157）|139→141|7.26 / 8.40→6.94 / 8.26|
|8・mutex|920.4（835–1028）|139|7.49 / 424.84|
|8・[fixed](measurements/wal260-fixed128.svg) 通常→再利用|151.3（146–177）→158.4（144–182）|846→808|9.40 / 11.12→9.80 / 11.65|
|8・[prompt](measurements/wal260-prompt128.svg) 通常→再利用|124.9（114–203）→120.7（99–216）|1025→1060|7.43 / 10.90→7.18 / 9.49|

8クライアントでpromptの同期スレッド再利用による総時間短縮は3.4%。単件直列との差の大部分はグループ確定で得られた。固定待ちではむしろ延び、試行間の幅も大きいので既定は維持。straceがなく同期回数は未計測。ローカル確定のみ。

LeanのequivalentGroupsは同一順序・同一事前判定の要求列で両実行が同期契約を満たす場合、グループ境界が変わっても連結バイト列と拒否位置を含む応答列が一致することを示す。OSの同期保証や並行到着順は前提。Rust関連41件合格、Aeneasカーネル再抽出一致。

### 261. 同じキーに集中する更新を再試行込みで比較

[試験と証明 61c3e45971edaed71fbfb4235709ae6d5805d6a5](https://github.com/YoshiakiNishimura/persist-collections/commit/61c3e45971edaed71fbfb4235709ae6d5805d6a5)・[生データ](measurements/retry261.csv)。WSLネイティブ release、history_latency の retry_latency、Postcard、KeyRange、キャッシュ無効。4スレッドが同じカウンターを各64回加算。開始時だけ同期し、開始時の版不一致と確定時の競合（WouldBlock）だけで版を更新して処理全体を再試行。1件最大1,024試行。RETRY_MODE=immediate と jitter を交互7組。後者は初回0〜100 µs、以降上限を倍増し最大6,400 µsの疑似乱数待機。全試行で成功値1〜256の重複・欠落がなく、再オープン後も256を確認。

|方式|合計 ms 中央値（範囲）|確定/秒|試行数|開始時拒否 / 確定時拒否|p50 / p95 / p99 ms|
|---|---|---|---|---|---|
|即時|622.46（602–705）|411.3|673|145 / 272|5.91 / 27.59 / 43.45|
|待機あり|597.64（580–741）|428.3|531|118 / 157|2.59 / 33.77 / 75.06|

各列は試行ごとの中央値。遅延は成功までの待機と再試行込み。待機で試行数が21.1%減り、総時間は4.0%短縮したが、p99は72.7%延びた。短時間かつ1キーに集中した試験で総時間の範囲も重なる。ライブラリに自動再試行は追加していない。

LeanのcounterSequenceとequalQuotaは検証時に現値と一致する読み取りだけが加算に成功するモデルで、拒否を挟んでも成功値は連続し、成功数が同じなら列が一致することを示す。進行保証・スレッド公平性・結果不明の再送は対象外。Rust関連143件が合格し、Aeneasの既存カーネル再抽出も一致。

![合計時間](measurements/retry261.svg)
![再試行込みのp99](measurements/retry261-tail.svg)

### 262. 大小の範囲検索を混ぜたときの初期読み取り幅

[試験・証明 0d35bb05b39244782b3f493c17be8a6515dccda8](https://github.com/YoshiakiNishimura/persist-collections/commit/0d35bb05b39244782b3f493c17be8a6515dccda8)。WSLネイティブ release、Postcard 1,600万行、アドレス空間32 MiB。range_io mixed K は互いに離れた512区間で100行を7回、16,384行を1回の順に64組、計1,093,376行を照合する。主窓上限256 KiB、副窓4 KiB。K は初期KiB、0は要求ごとに短距離4・長距離256のバッファを使い分ける。順番を回して各7回。coldはファイルにDONTNEED依頼、warmは同じ負荷を256で予熱。OSのキャッシュ状態は保証しない。

|初期 KiB|cold 合計 ms（範囲）|warm 合計 ms（範囲）|百万行/秒 cold・warm|warm p95 µs 短・長|読取 MB|
|---|---|---|---|---|---|
|4|163（142–231）|12.78（12.42–14.08）|6.70・85.57|7.0・189|21.8|
|16|201（160–252）|13.04（12.86–13.46）|5.44・83.85|8.5・189|27.6|
|64|241（196–257）|15.85（15.31–16.37）|4.54・68.98|17.6・200|46.5|
|256|146（134–166）|27.44（26.70–28.73）|7.51・39.85|55.0・216|138.7|
|使い分け|213（179–274）|12.96（12.37–13.86）|5.14・84.34|6.7・212|23.1|

各列は中央値。読取量は /proc/self/io の rchar 差分で、計測用の読み取りも含み物理I/O量とは異なる。256は4に比べcoldで10.8%短縮したが、読み取り量は6.4倍、warmで総時間が2.15倍になった。使い分けでも一貫した短縮はなく、既定は維持。LeanのmixedWidthsは任意の要求別の幅でレコード復元結果が一致することを示す。Rust関連181件合格、Aeneasカーネル再抽出一致。

[cold全試行](measurements/mixed262-cold.csv)・[warm全試行](measurements/mixed262-warm.csv)・[使い分け cold](measurements/mixed262-cold-pair.svg)・[使い分け warm](measurements/mixed262-warm-pair.svg)

![cold](measurements/mixed262-cold-wide.svg)
![warm](measurements/mixed262-warm-wide.svg)

### 263. 継続投入で残る履歴に回収目標の下限を設定する

[実装と証明 0f9f7f07b3f2987e1daee177b0f372fffefe531a](https://github.com/YoshiakiNishimura/persist-collections/commit/0f9f7f07b3f2987e1daee177b0f372fffefe531a)・[全試行CSV](measurements/gc263.csv)。HistoryRamp::new(16, 256).with_minimum_batch(16) で通常の4分の1の目標に下限を設定できる。実際の枠は毎回の上限と回収可能数を超えない。既定の下限は0。保護判定と古いピンの掃除枠は変更しない。

第258節と同じWSLネイティブ release、sustained_backlog、Watermark、毎回8個と50回ごとに追加1,024個、200回投入後に残りも回収。空の一時ファイル計5,696個。比例方式のままGC_RAMP=proportional、floor8、floor16を順番を回して各7回測定。

|下限|合計 ms 中央値（範囲）|ファイル/秒|p95 / p99 ms|周期末の最大残数|停止後の追加回数|
|---|---|---|---|---|---|
|0|279.81（271–337）|20,357|2.20 / 2.84|24|9|
|8|256.48（247–338）|22,208|2.07 / 2.52|24|3|
|16|273.71（248–468）|20,811|2.02 / 2.70|0|0|

下限8は合計の中央値を8.3%短縮したが、投入中の残数は変わらなかった。下限16では全試行の各周期末で空になった。一方でp99は2.26〜8.37 msと幅があり、時間の保証はない。読み手のいる長期運用は未測定。

LeanのfloorBoundsは抽出済みの回収量計算に下限を加えたモデルの上下限と既定値の同値性を示す。catchUpEightは上限と下限がともに16以上で予算通り回収できれば、毎回8個追加しても残数が8個以上減るかゼロになることを示す。Rustの新しい呼び出し部分は直接抽出していない。3方式でピン保護・上限0・対象不足・競合検出を確認。関連143件合格、既存カーネルのAeneas再抽出一致。

![下限8のp99](measurements/gc263-floor8.svg)
![下限16のp99](measurements/gc263-floor16.svg)

### 264. 分布が変化する検索でキャッシュの深さを切り替える

[実装・証明 5908e14de08d7ed84a016372fdd2170cce41d962](https://github.com/YoshiakiNishimura/persist-collections/commit/5908e14de08d7ed84a016372fdd2170cce41d962)。小容量の全ページ対象キャッシュ向けに ReadSession::adaptive_lookup() を追加。返されたクロージャを保持して使う。全階層で64件検索して退避が64回を超えれば、次の448件だけ上位2階層に絞り、その後再測定。既存のgetは変更しない。

WSLネイティブ release、depth_change、論理CPU 2固定、Postcard、整数16,384行、32ページ・64 KiB。seed 17、全階層で2,048件予熱後に65,536件を照合。全域、90%を先頭64件に集中、予熱開始から8,192件ごとに両者を交替する条件。3方式の順を回して各7回。以下は全階層→自動の中央値と範囲。p95は2,048件単位の平均から算出。

|分布|合計 ms|百万件/秒|p95 ns|退避回数|比較|
|---|---|---|---|---|---|
|全域|49.45（47.67–56.54）→47.67（44.27–50.88）|1.33→1.37|857→831|135286→16966|[図](measurements/depth264-uniform-pair.svg)・[CSV](measurements/depth264-uniform.csv)|
|集中|10.17（9.68–11.95）→10.56（9.73–12.11）|6.44→6.21|189→202|16539→16539|[図](measurements/depth264-hot-pair.svg)・[CSV](measurements/depth264-hot.csv)|
|交替|30.02（29.04–31.29）→28.11（26.45–30.17）|2.18→2.33|839→808|75835→16774|[図](measurements/depth264-mixed-pair.svg)・[CSV](measurements/depth264-mixed.csv)|

交替時は6.4%短縮。上位2階層固定の総時間は順に43.89、40.09、41.54 ms。全域が続けば固定が速く、集中だけでは自動の方が全階層より3.8%遅い。閾値はこの環境での試作値。LeanのadaptiveDepthTraceは各アクセスのキャッシュが固定版と整合する前提で、深さを繰り返し変えてもページ列が一致することを示す。切替判断の最適性は保証しない。別版の公開をまたぐ読み取りを含むRust関連183件合格、既存カーネルのAeneas再抽出一致。

<a id="five265"></a>
### 265. SQLite・redb・RocksDB・LMDBと同じ操作列で比較

[再現方法](README.md#five-engine-comparison-on-linux)・[比較コード c86ee94](https://github.com/YoshiakiNishimura/persist-collections/commit/c86ee94f4d193199f75ebd21a8e62b7bbeb04472)・[変更前CSV](measurements/five265-base.csv)・[変更前の図](measurements/five265-base.svg)・[採用版CSV](measurements/five265.csv)

![採用版の5エンジン比較](measurements/five265.svg)

WSLのext4上、release、1クライアント、各条件5回、実行順を循環。毎回新規DBに10万件をキー順で一括投入。直後に1万件の点検索を同一の読み取り版で実行し、1,024件を1件または128件ずつ同期確定した。全方式で同じキー列、同じ整数値、同じ確定回数。初期化と再オープンは計測外。全プロセスで再オープン後に未更新分を含む10万件を照合。下表は採用版の中央値。投入・検索の列は単件確定試行の値。更新は件/秒、括弧内は更新総時間の最小–最大。p99は各単件トランザクション全体の試行内分位を比較。

|方式|投入 ms|検索 ms|単件 件/秒（総時間 ms）|単件p99 ms|128件ずつ 件/秒（総時間 ms）|
|---|---:|---:|---:|---:|---:|
|persist COW|13.49|4.50|382（2196–3229）|7.80|35,868（25.8–38.7）|
|SQLite|27.49|3.01|293（2915–3754）|7.75|22,205（42.2–54.8）|
|redb|42.35|2.70|1,657（604–721）|1.27|49,616（18.6–25.3）|
|RocksDB|42.15|15.30|899（1074–1501）|1.99|76,997（11.8–17.3）|
|LMDB|20.38|3.03|983（950–1264）|1.94|51,094（18.8–47.9）|

**比較の範囲**　COWはPostcard、load_sorted、分岐キャッシュ4,096ページ・4 MiB、begin_write。SQLiteはrusqlite 0.43同梱版、INTEGER PRIMARY KEY、DELETE/FULL。redb 5.0.1はImmediate。RocksDB 9.11.2は圧縮なし、WriteBatch、WAL有効、sync=true。LMDB 0.9.31は通常同期、マップ上限512 MiB。後者2つはC++、キーと値は8バイトのビッグエンディアン。キャッシュ予算、内部形式、初回ファイル作成、バックグラウンド処理、言語境界は一致しない。COWには整列済み専用の投入経路がある。キャッシュを破棄せず、障害時の各DBの保証や長期の書込み増幅を比較したものではない。自作WALの文字列追加APIもこの表には含めない。

**ボトルネック**　[別試行のシステムコール](measurements/five265-syscalls.csv)で単件確定ごとの明示的なfsync・fdatasync合計はCOWが2、SQLiteが4、ほかは1。同期フラグやデバイスの実際の動作は数に含まれない。[採用版のファイル別トレース](measurements/five265-sync.csv)では単件更新13.73秒のうちページ同期5.51秒、ルート同期5.52秒。合計約80%はトレース下の参考値で通常時の内訳とは異なる。データを先に永続化し、次にルートを公開する順序は維持した。

**採否**　[64 KiB単位の連続書き込み a06cae5](https://github.com/YoshiakiNishimura/persist-collections/commit/a06cae551e4a56256de4ea2dff05ef1514ef4590)を整列済み投入に採用。バッファを超えるレコードは先行分を排出後に直接書く。変更前後を交互に7組測定した[10万件の投入](measurements/five265-load.csv)は36.39（32.66–51.29）→35.01（24.69–79.48）msでばらつきが大きい。[比較図](measurements/five265-load.svg)。上の5方式比較とは別試行。

[更新経路にも適用した試作](measurements/five265-updates.patch)は[別トレース](measurements/five265-trial-syscalls.csv)で128件ずつの書き込み呼び出しを4,440→32回に削減（標準エラーの計測マーカーを除外）。一方、[交互5組](measurements/five265-trial.csv)の更新総時間は単件2,314→2,579 ms、128件ずつ23.95→26.60 msで、採用しなかった。

**検証範囲**　LeanのcowPageDrainは各バッファに連続するレコードが正しい順で格納された前提で、抽出した書き込みループの成功時に全バイトが一致し、失敗時には出力が予定列の接頭辞になることを示す。Rustのバッファ構築・OSの永続化は直接証明していない。短い書き込み後の失敗、64 KiB境界をまたぐ失敗、大きなレコード、途中のプロセス強制終了、再起動と再投入を含むRust関連357件合格。Aeneas既存カーネル再抽出一致。

**100万件での再確認**　既存の pc-fast で両コミットを交互に7組測定。整列済み投入の中央値は123.53（118.37–129.69）→79.00（70.87–94.92）ms。7組すべてで短縮し、中央値で36.0%短縮、毎秒約810万→1,266万件。各試行で後続の1万件更新を再オープン後に確認し、ファイル長合計は全試行9,809,145バイト。[全試行CSV](measurements/five265-million.csv)

![100万件投入の前後比較](measurements/five265-million.svg)

### 266. COW の条件なし put を同時に確定する

1e9d03c → [12b6a1b](https://github.com/YoshiakiNishimura/persist-collections/commit/12b6a1b308919a7be84cc3260824c5d17618f9ff)。第265節で同期に時間が集中したため、Claude と協議し、複数の呼び出しでデータとルートの同期を共有する方式を追加した。

WSL ネイティブ領域、release、Postcard、10万件を投入後に異なる128キーを更新。各クライアントは応答を待って次を送る。Mutex で直列に確定する場合と、上限16件・追加待ち時間ゼロで到着済みの要求をまとめる場合を7組交互に比較した。総時間にはスレッドの起動・終了を含む。再オープン後に更新値と世代を検査。各列は中央値、括弧内は最小〜最大。

|人数・生データ|方式|確定回数|総時間 ms|件/秒|要求 p50 / p99 µs|
|---|---|---:|---:|---:|---:|
|[1](measurements/group266-1.csv)|直列|128|307 (279〜1612)|417|2216 / 4669|
|1|共有|128|283 (258〜1583)|452|2108 / 3817|
|[4](measurements/group266-4.csv)|直列|128|309 (258〜1833)|415|2402 / 145131|
|4|共有|52|125 (111〜640)|1021|3931 / 6942|
|[8](measurements/group266-8.csv)|直列|128|305 (240〜1516)|419|2165 / 179126|
|8|共有|23|58 (48〜281)|2195|2553 / 8831|

![8人の総時間](measurements/group266-8.svg)

[1人](measurements/group266-1.svg)・[4人](measurements/group266-4.svg)。8人では約5.2倍。4人・8人では p50 が悪化した。1人では同期を共有できず、差を改善と判断できない。短い試行で外れ値が大きく、第265節の単一クライアント1024件と直接比較できない。再現には tests/history_latency.rs の cow_group_latency を COW_WRITER=serial と group で実行する。

CowPuts::channel で送信側を複製し、別スレッドで CowPutInbox::serve を実行する。同じキーの再登場で次の組に区切り、組内では同じ世代を返す。条件付き更新や読み取りを含む取引には使わない。成功はローカル同期まで。確定エラーでは当該組を結果不明として停止し、未送信分は BrokenPipe。自動再試行はしない。

Lean 4 の acknowledgedPrefix は同期済み世代への応答という前提の下で、成功した接頭辞の直列実行との一致、応答数、世代の下限を証明する。結果不明の組の残存は断定しない。既存カーネルの Aeneas 再抽出は一致した。チャネル、OS の同期、Rust ラッパー全体の抽出証明は対象外。

### 267. 5エンジンの範囲検索

[比較コード bcc6638](https://github.com/YoshiakiNishimura/persist-collections/commit/bcc66386ca2232184cec6e51a15df1c1534e77a6)・[生データ](measurements/range267.csv)。第265節の five.py に --ranges を追加して実行。CSV の width=0 は範囲検索モード。Claude と相談し、各DBに昇順で10万組を投入し、一つの読み取りビュー内で同じ100区間を予熱後に再走査した。各区間は両端を含む連続1000組。開始位置の探索から再利用する配列への格納までを計測し、毎回、件数・順序・全キーと値を計時外で照合した。WSL ext4、release / C++ -O3、1クライアント、実行順を循環して各10回。各列は中央値。

|エンジン|100区間合計 ms（最小〜最大）|百万行/秒|区間 p50 / p99 µs|
|---|---:|---:|---:|
|LMDB|0.661 (0.604〜0.796)|151.4|6.44 / 9.82|
|persist COW|1.065 (1.009〜1.157)|93.9|10.09 / 14.34|
|redb|3.918 (3.835〜4.626)|25.5|38.35 / 54.64|
|SQLite|5.968 (5.865〜6.434)|16.8|58.17 / 76.99|
|RocksDB|12.583 (11.926〜13.712)|7.9|122.52 / 190.97|

![範囲走査時間とファイルサイズ](measurements/range267.svg)

COW は Postcard と16 KiBの窓2個、LMDB はカーソル、RocksDB は同一イテレータ、SQLite は準備済み文、redb は range を利用。物理表現や内部キャッシュは異なる。図の容量は開いた状態の論理ファイル長の合計。メモリに収まる投入直後の比較で、コールド読み取りや長期運用時の順位は不明。

別実行の strace で COW は投入・予熱を含むプロセス全体で pread64 が1463回。区間ごとに窓をリセットするため、上位ページの再読が差の一因という仮説を次に検証する。呼び出し回数は物理ディスク読み取り回数を示さない。

### 268. 範囲の先頭を探すときに同じ版の分岐ページを再利用

[実装 482c9c9](https://github.com/YoshiakiNishimura/persist-collections/commit/482c9c9172bf41dac8b184720e9c3bdd3b86bfad)・[10組の実測](measurements/cache268.csv)。Claude と協議し、ReadSession の既存の分岐キャッシュを try_visit_range_cached から利用できるようにした。最初の葉に着くまで各リンクの境界キーを再検査し、以後は従来の連続読み取りを使う。分岐の追い出しは起こり得る。既定の走査は変更していない。

第267節と同じ入力・検査・予熱で、同じ release バイナリの pc、幅0を使用。PC_SCAN_CACHE 未設定と設定あり（分岐4096ページ、符号化サイズ計4 MiBまで）を交互に先行させた。予熱・セッション生成・結果検査は計時外。

|方式|100区間の中央値 ms（最小〜最大）|百万行/秒|区間 p50 / p99 µs|
|---|---:|---:|---:|
|従来|1.073 (0.989〜1.286)|93.2|10.12 / 20.36|
|分岐再利用|0.939 (0.899〜1.165)|106.5|9.12 / 20.07|

![10組の時間比較](measurements/cache268.svg)

総時間の中央値は12.4%短縮。別実行で投入・予熱込みの pread64 は1463回から790回に減った。デコードも省くため、短縮分のすべてをシステムコールの削減には帰せない。p99 の改善は明確でなく、前節の LMDB の 0.661 ms には届かない。

Rust で別ファイル・新旧の版をまたぐバッファ再利用、容量制限、点検索との共有を検査。関連テスト187件成功。Lean 4 の scanDescentExact は固定したファイルと整合するキャッシュを各段で仮定し、後続処理に渡すページ列が直接読み込みと一致することを示す。Rust の走査全体の抽出証明ではない。既存カーネルの Aeneas 再抽出結果は一致した。

### 269. 単件同期更新と点検索を混ぜた場合

[コード cc12072](https://github.com/YoshiakiNishimura/persist-collections/commit/cc120726f6d71a20473908fcddd9d144a91cee43)・[全25試行](measurements/mixed269.csv)。第265節と同じ5実装・同期設定で、WSL ext4、release、CPU 3 に固定し、taskset -c 3 python3 five.py RUST NATIVE measurements/mixed269.csv --mixed を実行。順番を循環して各5回。Claude と相談し、読み取りビューの準備と解放を点検索から分けた。

10万件の昇順投入と1万件の点検索で予熱後、1件の同期更新が成功するたび、新しいビューで9件を読み取る。これを1024回反復。CSV の width=9 はこの読み取り件数。キー番号 i の更新後に (i + 12347j) mod 100000（j は0〜8）を第265節と同じキー置換に通す。先頭は直前の更新値、残りは未更新の値。毎回の値照合は計時内、再オープン後の全10万件照合は計時外。並行実行や複数操作をまとめたトランザクションは含まない。

|エンジン|総時間 ms（最小〜最大）|操作/秒|更新合計 ms|ビュー合計 ms|検索合計 ms|単件更新 p50 / p99 ms|
|---|---:|---:|---:|---:|---:|---:|
|redb|768 (638〜3342)|13334|756|2.94|9.09|0.69 / 1.65|
|LMDB|1151 (1105〜1366)|8900|1141|0.91|7.75|1.00 / 2.61|
|RocksDB|1310 (1218〜5974)|7814|1272|2.53|35.82|1.13 / 2.65|
|persist COW|2858 (2533〜12163)|3583|2783|45.73|28.16|2.47 / 6.98|
|SQLite|4344 (3054〜16669)|2357|4271|40.40|32.12|3.51 / 11.11|

![混合負荷の内訳](measurements/mixed269.svg)

各列は独立の中央値。ビュー時間は読み取り全体から検索ループを引いた値で、SQLite の文準備も含む。遅延初期化は初回検索に入る。最終周に複数エンジンが大きく遅くなり、原因は未特定。COW の更新時間と総時間の中央値の比は97.4%。読み取りだけを改善しても差の大部分が残る。単一クライアントが応答を待つため第266節のグループ確定も効かない。次の検証対象は2段階の同期を維持したままの公開コストとする。

### 270. 固定長ルートの同期を選択可能にする

[実装 0501e2f](https://github.com/YoshiakiNishimura/persist-collections/commit/0501e2f00fc6f3f315b9b70c99c3c8453c6b6d77)・[7組の生データ](measurements/anchor270.csv)。Claude と協議し、Linux で tree.with_anchor_sync(AnchorSync::Data) を選べるようにした。通常更新で検査済みの128バイトのファイル内の64バイトを上書きするときだけ sync_data を使う。ページファイル、初回公開、コンパクションは従来の完全同期。タイムスタンプ等の永続性は要求しない。既定と再オープン時は Full。

第269節の pc、幅9を同じ release バイナリで実行。CPU 3 に固定し、環境変数 PC_ANCHOR_DATA 未設定と設定ありを交互に先行させた。1024回の単件更新と9216件の検索を照合し、再オープン後も10万件を検査した。

|方式|総時間の中央値 秒（最小〜最大）|操作/秒|更新 p50 / p99 ms|
|---|---:|---:|---:|
|Full|2.393 (2.188〜3.412)|4280|2.13 / 5.77|
|Data|1.744 (1.603〜1.854)|5873|1.53 / 3.26|

![同期方式の交互比較](measurements/anchor270.svg)

総時間の中央値は27.1%短縮。各組の短縮率は20.3〜51.5%。別の strace 計測で128件ずつ8回確定した区間は Full が fsync 16回、Data が fsync 8回と fdatasync 8回。同期の回数は変わらない。[試作段階](measurements/anchor270-prototype.csv)と[ビルドやテストと重なった初回](measurements/anchor270-busy.csv)も掲載した。初回は途中で負荷が大幅に変わったため、上表はそれらの終了後に再測定した結果。WSL の実測であり、別のファイルシステムや第269節の別試行との倍率は推定しない。

Rust の関連188テストが成功。両スロットについて書き込み先頭0〜64バイトを反映したファイルを再オープンし、旧版か新版の値が揃うことを検査した。電源断実験ではない。Lean 4 の slotBarrier と slotRestart は同期成功時にデータと取得に必要なメタデータが残り、確定後の復旧関係が成立するという仮定から、既存の履歴証明で復旧下限と読み戻しを示す。OS の実装と実機の耐久性は証明対象外。既存カーネルの Aeneas 再抽出は一致した。

### 271. 変更ログへの同期追記で単件の応答を早める

[実装 08c05f6](https://github.com/YoshiakiNishimura/persist-collections/commit/08c05f6cdb5acf0e331762701003243bec811e53)・[生データ](measurements/redo271.csv)。Claude と設計・レビューを実施。Linux の単独所有・条件なし put 用に RedoTree を追加した。通常の COW や MVCC とは独立した選択肢で、専用ディレクトリ内の base を直接開かない。異なるストアのファイルを混ぜることも禁止する。

```rust
use persist_collections::{CachePolicy, Postcard, RedoTree};
let mut db = RedoTree::<u64, u64, Postcard>::open(existing_directory, 1)?;
db.put(7, 42)?;
assert_eq!(db.lookup(CachePolicy::Disabled)?(&7)?, Some(42));
db.checkpoint()?;
```

既存の永続ディレクトリを使い、スキーマ番号には型とコーデックを対応させる。ログを排他ロックし、各 put は追記と sync_data の成功後にメモリ上の最新値を公開する。読み取り中は Rust の借用で更新を防ぐ。書き込み結果が不明ならハンドルを停止し、再オープンして照合する。自動再試行や複製先の応答待ちは含まない。チェックポイントはキーごとの最終値をまとめて本体に確定してからログを空にして同期する。

第269節と同じ 1024 周、CPU 3、WSL ext4、release。PC_ANCHOR_DATA=1 で five の pc と redo にそれぞれ新規の空ディレクトリと幅9を渡し、先行順を交替して7組測定。初期投入と再オープン後の10万件照合は計時外。測定後に初期投入の再実行防止を強化した。更新ループの変更はない。

|方式|総時間中央値 秒（最小〜最大）|操作/秒|更新 p50 / p99 ms|
|---|---:|---:|---:|
|直接 COW Data|2.119 (1.569〜5.312)|4832|1.73 / 6.18|
|RedoTree|1.429 (1.079〜1.639)|7164|1.11 / 2.81|

![直接確定とログ追記](measurements/redo271.svg)

総時間の中央値は32.5%短縮。**チェックポイントはこの試行中に実行していない**。本体への反映を後に回した短期の値で、ログは更新回数、メモリは異なる更新キー数に応じて増える。継続運用の性能と複数利用者での性能は未評価。

復旧は同期済みのバイトが残り、末尾への未完了追記は先頭からの一部、長さの切り詰めは全体か空のどちらかという仮定を置く。不完全な末尾は除き、完全なフレームの検査値・スキーマ・位置が不正なら停止する。Rust 関連190テスト成功。末尾の全切断位置、破損、二重起動、旧ログが残る確定境界も検査した。Lean 4 の redoIdempotent と redoCheckpoint は、同一ログの再適用と、その後の任意の更新列の論理結果が直列適用と一致することを示す。既存カーネルの Aeneas 再抽出は一致。新しいフレーム解析と OS の永続性は抽出証明の対象外。

### 272. 変更ログに上限を設け、16回のチェックポイントを含めて比較

[実装 bf9e459](https://github.com/YoshiakiNishimura/persist-collections/commit/bf9e459e9bdc83aa0782d7b0236d8d619b3f9a6a)・[全試行](measurements/redo272.csv)。Claude と協議し、手動方式に加えて RedoTree::open_bounded(dir, schema, RedoLimits { keys: 64, bytes: 65536 }) を追加した。次の put が異なるキー数かログのバイト数の上限を超える場合、追記前に本体へ反映する。単独で収まらないレコードは拒否する。既存ログが制限を超える場合は削らず、より大きな上限で開き直して反映できる。チェックポイントでは値を複製せず書き込みバッチへ移す。

第271節と同じ入力で taskset -c 3 python3 redo_cycles.py RUST OUTPUT.csv を実行。WSL ext4、release、7組交互。1024件の異なるキーへの同期更新と9216件の検索に、キー上限による15回と最後の明示的な1回の反映を含めた。更新遅延には直前の自動反映を含む。最後の反映は総時間にのみ含む。再オープンと10万件の全数照合は計時外。

|方式|総時間中央値 秒（最小〜最大）|操作/秒|更新 p50 / p99 / 最大 ms の中央値|最大RSS中央値 KiB|
|---|---:|---:|---:|---:|
|直接 COW Data|2.064 (1.567〜2.270)|4960|1.67 / 4.88 / 12.98|3748|
|上限付き RedoTree|1.676 (1.229〜2.057)|6111|1.18 / 6.41 / 13.67|3704|

![チェックポイントを含む7組](measurements/redo272.svg)

全7組で総時間が短縮し、中央値は18.8%短縮。一方、更新 p99 は約31%悪化した。最終チェックポイント単体の中央値は3.93 ms。自動反映の停止時間を個別には計測しておらず、p99 悪化の全てをこの処理には帰せない。次の比較では前景の待ち時間を分離する。

上限は保留キー数と符号化済みログ長に対するもの。プロセス全体のメモリや一時的なデコード領域は含まない。RSS は初期投入・再オープンを含むプロセスの最大値。ログを空にした直後の再オープンで、長時間運用やコールド復旧は未評価。

Rust 関連191テスト成功。上限ぴったりの再生、同一キーの更新、上限縮小時の拒否、繰り返し反映後の復旧を検査。Lean 4 の redoBounds は追記後の二つの上限、boundedCycles は任意回の反映後に次の反映で中断しても論理結果が一致することを第271節の仮定の下で示す。既存カーネルの Aeneas 再抽出は一致した。新規の Rust コード全体の抽出証明は含まない。

### 273. 二つのログを交替してバックグラウンドで本体に反映する

[実装 ccc9fa8](https://github.com/YoshiakiNishimura/persist-collections/commit/ccc9fa84f6895d6075e0c12cbb62d297ff8007c7)。Claude と設計・レビューを実施。Linux の PipelinedRedo::open(dir, schema, limits) を実験用に追加した。専用の既存ディレクトリを排他使用し、通常の RedoTree とは保存先を分ける。既定は変えていない。

新しいログとディレクトリを同期してから書き込み先を切り替える。前のログは作業スレッドが本体へ反映し、次の切り替えまでに完了を待つ。読み取りは書き込み中のログ、反映中のログ、固定した旧版の順で調べる。復旧時は古い番号から再生する。上限はログごとに適用するため最大2本で、反映中は読み取り用に保留マップの複製も持つ。作業スレッドの失敗は次の切り替えか明示的な checkpoint で報告する。Drop は終了を待つがエラーは返せない。

第272節と同じ条件で taskset -c 3 python3 redo_cycles.py RUST OUTPUT.csv --pipeline を2回実行。各7組、64キー・64 KiB上限、最終反映込みの16回。全要求の値と再オープン後の10万件を照合。各列は中央値。

|試行・方式|総時間 秒（最小〜最大）|操作/秒|更新 p50 / p99 / 最大 ms|最大RSS KiB|
|---|---:|---:|---:|---:|
|[初回](measurements/redo273.csv) 同期|1.773 (1.553〜4.147)|5777|1.24 / 7.04 / 19.78|3668|
|初回 バックグラウンド|1.795 (1.268〜2.835)|5703|1.27 / 6.40 / 13.02|3824|
|[再測定](measurements/redo273-repeat.csv) 同期|1.345 (1.190〜1.657)|7615|1.04 / 5.79 / 12.58|3740|
|再測定 バックグラウンド|1.408 (1.242〜1.639)|7275|1.11 / 4.12 / 12.40|3860|

![再測定の総時間](measurements/redo273-repeat.svg)

[初回の比較図](measurements/redo273.svg)。再測定で更新 p99 は28.8%短縮したが、総時間は4.7%増えた。初回のばらつきも大きく、総合的な高速化とは判断できない。旧版の固定に伴い読み取りビューの再利用方法も変わる。ログ切り替え時のファイル作成と同期がどれだけ影響したかは未分離。

関連Rustテスト193件成功。未反映ログと後続の部分追記、古いログの再出現、同じキーへの連続更新を検査した。Lean 4 の pipelineRead と pipelineRecover は、古いログが本体の確定後にのみ回収されるという前提で、新しい値を優先する検索と復旧後の結果の一致を証明した。Aeneas で既存カーネルの再抽出は一致。OS のディレクトリ操作と実際のスレッド実行順はモデルの前提で、全クラッシュ点の実機検証は未実施。

### 274. ログ切り替えを伴う更新と全体を分けて測る

[実装 5da51be](https://github.com/YoshiakiNishimura/persist-collections/commit/5da51beeee11adbc0e1d5da8e929ece0cf417ba5)。Claude と協議し、PipelinedRedo の with_preparation() で次の空ログを作業スレッドから準備できるようにした。最初の切り替えは従来通り。古いログは本体の確定後に直接削除し、ディレクトリを同期してから後続ファイルを作成する。削除前の切り詰めとその同期は省いた。3世代の名前が残るのを防ぐため、削除後のディレクトリ同期はまとめない。新しいファイルとディレクトリの同期が成功するまで書き込み先には使わない。

第273節と同じ release、WSL ext4、CPU 3、各7組交互。taskset -c 3 python3 redo_cycles.py RUST OUTPUT.csv --prepared --phases で、各試行の1024更新のうち切り替えが発生する15件を抽出した。計測は put 全体で、同期追記の時間も含む。キーは全て異なり64件ごとに切り替わる。最終チェックポイントは総時間に含め、再オープンと全数照合は計時外。

|方式|切り替えを伴う更新の中央値 ms|15件合計 ms|全更新 p99 ms|総時間 秒（最小〜最大）|操作/秒|再オープン ms|
|---|---:|---:|---:|---:|---:|---:|
|都度作成|4.28|67.1|6.13|2.258 (1.189〜6.079)|4535|1.95|
|事前準備|2.69|50.3|7.55|2.516 (1.094〜5.959)|4070|8.72|

![切り替えを伴う更新の中央値](measurements/redo274-phase.svg)

[区間別の実測](measurements/redo274-phase.csv)。切り替えを伴う更新は7組とも中央値が下がり、各試行の中央値をさらに集計すると37%短縮。ただし15件の合計は総時間の約2〜3%で、全体の改善は確認できない。準備済みの空ログを残すと再起動時に古いログの処理も必要になる。事前準備は既定にしない。

[初回の全体比較](measurements/redo274.csv)（[図](measurements/redo274.svg)）も総時間中央値は1.415秒から1.438秒。[第273節の実行ファイルと直接削除版の比較](measurements/redo274-unlink.csv)（[図](measurements/redo274-unlink.svg)）では事前準備を両方とも無効にし、1.302秒から1.471秒。直接削除版が速かったのは7組中4組。同期の削減による一貫した短縮は見られず、試行間の変動が大きい。

Rust 関連194テスト成功。明示的な確定をまたぐ予約ファイルの使用、空の最新ログを伴う再起動と再追記を検査。Lean 4 の preparedEpochs と preparedRecovery は削除の永続化順を仮定し、残る世代の連続性と、空ログの有無によらない論理結果の一致を示した。既存カーネルの Aeneas 再抽出も一致。OS 操作そのものの抽出証明は含まない。

### 275. 4クライアントの同期カウンター更新を5エンジンで比較

[比較コード 6384907](https://github.com/YoshiakiNishimura/persist-collections/commit/6384907aa7ae31708103c9cb7d981cc262735d08)・[98試行の記録](measurements/contention275.csv)。第265節のビルド対象を Rust の contend と C++ の contend.cc に替え、WSL ext4 上で taskset -c 2-5 python3 contention.py RUST NATIVE OUTPUT.csv を実行した。Claude と相談し、RocksDB は楽観方式と、同じトランザクションをアプリ側の Mutex で直列化した対照を測った。

初期値0の4キー。各クライアントは自分のキーか共通の1キーを読み、1を加えて同期確定する。各64回、合計256回。開始バリアから最後の完了までを計測し、再オープン後に4キー全部が分散時は各64、集中時は256と残り0であることを照合した。初期化直後、追加予熱なし。試行ごとに実行順を循環、キー条件の先行順も交替した。

COW は AnchorSync::Data、refresh 後にトランザクション開始、キャッシュ無効。RocksDB は OptimisticTransactionDB、GetForUpdate、同期WAL。COW の WouldBlock と RocksDB 確定時の Busy / TryAgain は上限付き乱数待ちで再試行した。redb は Immediate、LMDB は通常の書き込みトランザクション、SQLite は DELETE / FULL と BEGIN IMMEDIATE。内部のロック待ち時間は含むが、内部待ち回数は計測しない。

|方式|別キー 件/秒（最小〜最大）|別キー 再試行 / p99 ms|共通キー 件/秒（最小〜最大）|共通キー 再試行 / p99 ms|
|---|---:|---:|---:|---:|
|COW KeyRange|472 (121〜568)|98 / 34.20|481 (119〜616)|272 / 64.74|
|COW VersionHistory|221 (130〜292)|67 / 70.88|220 (176〜276)|315 / 122.83|
|SQLite|253 (202〜323)|0 / 333.67|270 (207〜309)|0 / 232.50|
|redb|1048 (391〜1771)|0 / 79.57|1599 (415〜2074)|0 / 56.22|
|LMDB|936 (448〜1110)|0 / 75.10|915 (545〜1003)|0 / 98.99|
|RocksDB 楽観|1950 (1463〜2155)|0 / 5.27|831 (616〜895)|123 / 95.62|
|RocksDB 直列|726 (511〜893)|0 / 93.34|837 (576〜998)|0 / 71.94|

![競合条件ごとの同期確定性能](measurements/contention275.svg)

各列は7回の中央値。再試行は256件あたりのアプリ側の合計。p99 は待ち・再試行を含む。単一キーの加算だけで一般の分離レベルや大規模な履歴の優劣は判定できない。

COW は別キーでも再試行が発生した。実装を追うと refresh と開始処理が別々にロックを取るため、その間に他の書き込みが確定すると開始時点でやり直す。次に同じロック内での最新版取得と固定を測る。

### 276. 最新版の取得とトランザクション開始を一つのロックで行う

[実装 c98e33f](https://github.com/YoshiakiNishimura/persist-collections/commit/c98e33fd9937e46a6ea8639e06194f55eadf5088)。Claude と協議し、begin_latest_transaction を追加。共通の共有ロック内で最新版を取得し、必要な履歴の購読とページの固定に成功してからハンドルに反映する。既存の begin_transaction は古い版に対する拒否を維持し、確定時の競合検査は両方で共通。

第275節の Rust contend で PC_CAPTURE=two（refresh 後に開始）と one（新API）を交互に先行させて5組。WSL ext4、release、CPU 2〜5、4クライアント各64回。全試行で再オープン後のカウンターを検査した。各列は従来→新APIの中央値。

|条件・生データ|件/秒|再試行回数|p50 ms|p99 ms|
|---|---:|---:|---:|---:|
|[KeyRange 別キー](measurements/capture276-pc-split.csv)|557→565|97→0|3.28→4.58|38.17→24.29|
|[VersionHistory 別キー](measurements/capture276-history-split.csv)|226→253|72→0|12.52→14.12|69.05→45.77|
|[KeyRange 共通](measurements/capture276-pc-hot.csv)|549→550|237→236|1.87→1.86|74.00→54.16|
|[VersionHistory 共通](measurements/capture276-history-hot.csv)|222→218|318→288|5.95→4.55|113.26→155.88|

![別キーの履歴方式](measurements/capture276-history-split.svg)

[別キーのKeyRange](measurements/capture276-pc-split.svg)・[共通キーのKeyRange](measurements/capture276-pc-hot.svg)・[共通キーの履歴方式](measurements/capture276-history-hot.svg)。別キーの再試行は従来の79〜107回と38〜90回から新APIでは全試行0回になった。一方、別キーのp50は上昇し、同一キーでの確定競合は残る。物理的な公開処理は直列のまま。

Rust 関連195テスト成功。取得前の古いハンドルと取得後の競合を3方式で確認。Lean 4 の MVCC.captureLatestSafe は取得・固定の原子性を仮定し、失敗時の旧状態保存と、取得世代を保護した履歴検査が全走査と一致することを示す。既存カーネルの Aeneas 再抽出は一致。OS ロック自体は抽出証明の対象外。

### 277. キー単位の更新関数をまとめて確定する

[実装 471ef84](https://github.com/YoshiakiNishimura/persist-collections/commit/471ef841a0cae05b9f3c6e48ef94445390b79489)・[全42試行](measurements/group277.csv)。Claude と設計を協議し、CowUpdates を追加した。単一の消費者が、現在値と引数から新しい値と応答を返す関数を受信順に適用する。同じキーを何度更新しても、直前の未確定値を次の入力にする。組全体を既存の COW で確定してから個々の結果を返す。

```rust
let (client, inbox) = CowUpdates::<u64, u64, u64>::channel(4);
// 所有する木と一緒に、呼び出し元とは別のスレッドで実行する。
let writer = std::thread::spawn(move || {
    inbox.serve(&mut tree, 16.try_into().unwrap(), std::time::Duration::ZERO,
        |old, delta| {
            let next = old.unwrap_or_default().wrapping_add(delta);
            (next, next)
        })
});
let (generation, new_value) = client.apply(7, 1)?;
drop(client);
writer.join().unwrap()?;
```

組内で共有するのは世代番号。各操作の中間値を個別の永続版として開くことはできない。関数は副作用がなく全入力を扱えるものを使う。競合を含む確定エラー時は当該組に結果不明を返し、後続の未提出分を停止する。自動再試行や複製先の確認は含まない。複数キーにまたがる取引には従来のトランザクションを使う。

第275節と同じ4クライアント各64回、WSL ext4、CPU 2〜5。taskset -c 2-5 python3 grouped_updates.py RUST NATIVE OUTPUT.csv で順番を替えて各7回。直接実行は第276節の最新版取得とKeyRange。グループ方式は待ち行列4、上限16、追加待ち時間ゼロ。両方とも AnchorSync::Data。RocksDB は同期WALの楽観トランザクション。全試行で再オープン後に4カウンターを照合した。

|キー|方式|件/秒（最小〜最大）|再試行回数|p50 / p99 ms|
|---|---|---:|---:|---:|
|別々|直接|641 (529〜679)|0|4.38 / 26.51|
|別々|グループ|1850 (1564〜2181)|0|1.77 / 4.42|
|別々|RocksDB|2047 (1388〜2374)|0|1.89 / 3.94|
|共通|直接|558 (511〜669)|225|2.07 / 42.36|
|共通|グループ|1915 (1255〜2699)|0|1.70 / 3.66|
|共通|RocksDB|807 (468〜963)|126|1.08 / 87.02|

![同一トレースでの確定性能](measurements/group277.svg)

各列は中央値。256操作あたりのCOW確定回数は別キー78回、共通キー77回に減少し、直接実行比で約2.9倍と3.4倍になった。共通キーの比較では競合時の待ち方も異なる。RocksDB に対する一般的な優位性は示していない。

関連Rustテスト198件成功。同一キーへの非可換な更新順、確定前に応答しないこと、外部更新との競合、4クライアントの応答が1〜64を一度ずつ返すことを検査した。Lean 4 の groupedUpdates は純粋な更新関数について、段階的に作った変更をキーごとにまとめて適用した最終状態と応答列が逐次実行に一致することを示す。既存カーネルの Aeneas 再抽出は一致。チャネル・同期の実行そのものは新しい定理の対象外。

### 278. 1 KiBの値をランダムに読むときのI/O

[比較プログラム dc95e93](https://github.com/YoshiakiNishimura/persist-collections/commit/dc95e93c5215cc9995415eb016b4d33257222131)・[生データ](measurements/cold278.csv)。Claude と相談し、WSL ext4 の各エンジン専用一時ディレクトリだけを対象にキャッシュを退避した。第265節のビルド対象を cold と cold.cc に変更し、taskset -c 3 python3 cold.py RUST NATIVE OUTPUT.csv で実行。26万2144件、値だけで256 MiB。昇順投入後に閉じ、各試行で fsync と POSIX_FADV_DONTNEED を使い、mincore で起動前の常駐ページが全25試行で0であることを確認した。システム全体のキャッシュは操作していない。

別プロセスの単一読み取りビューで、同じ疑似乱数列の2048キーを2回読む。各回のキー検索から所有バッファへの取得までを合計。オープン、ビューの用意、直後の全バイト照合は計時外。順番を循環して各5回。COW は Postcard、分岐4096ページ・4 MiBまで、葉は16行。SQLite は mmap 無効、redb と SQLite の設定は4 MiB、RocksDB はブロックキャッシュ4 MiB、圧縮なし、投入後にフラッシュ・コンパクション。LMDB はOSのマッピング。各設定はプロセス全体のメモリ上限ではない。

|方式|初回合計 ms（最小〜最大）|初回 件/秒|初回 p50 / p99 µs|初回 read_bytes MiB|再読合計 ms|
|---|---:|---:|---:|---:|---:|
|COW|651 (555〜783)|3144|358 / 853|124.69|33.42|
|SQLite|292 (242〜367)|7008|115 / 392|8.87|4.34|
|redb|384 (320〜525)|5327|172 / 662|12.15|5.66|
|RocksDB|325 (248〜541)|6292|111 / 423|15.75|8.93|
|LMDB|192 (183〜274)|10693|3 / 3818|342.71|2.14|

![初回、再読、遅延と読み込み量](measurements/cold278.svg)

中央値。要求した値は合計2 MiB。COW では初回に約62倍の読み込みが発生し、再読でも全エンジン中で最も時間がかかった。現在は1件に対して葉全体の復号を行う。16行の葉とOS先読みの影響を切り分けるため、次は葉をバイト数で区切る。read_bytes は検索区間の /proc/self/io の差で、ホストの物理ディスク転送量とは異なる。WSL の下のホストキャッシュが残る可能性があり、RAMを超える定常負荷は未計測。

### 279. 葉を符号化後のバイト数で分割する

[実装 45fea55](https://github.com/YoshiakiNishimura/persist-collections/commit/45fea55e978af2fd955b7280929c03d97f120bc1)。Claude と協議し、初期投入に tree.load_sorted_with_leaf_budget(0, entries, 4096usize.try_into().unwrap()) を追加。16件以下のまとまりを符号化し、長さ欄を含めて予算を超えるときは中央で二分し、順序を維持して再判定する。1件だけの場合は予算超過を許すが既存のレコード上限は守る。分岐は従来どおり最大16個。ファイル形式と既定の投入処理は変えていない。

第278節の cold.py に --leaf を付け、同じ release 実行ファイルで2配置を交互に7組比較。WSL ext4、CPU 3、26万2144行、各1 KiB、初回の起動前常駐ページは全14試行で0。各2048件の値を照合。中央値を示す。

|条件・生データ|配置|合計 ms（最小〜最大）|件/秒|p50 / p99 µs|read_bytes MiB|
|---|---|---:|---:|---:|---:|
|[初回](measurements/leaf279-cold.csv)|16件|641.88 (574〜1056)|3191|331.11 / 911.80|124.69|
|初回|4 KiB|417.69 (363〜551)|4903|156.17 / 866.37|22.72|
|[再読](measurements/leaf279-repeat.csv)|16件|35.04 (32.97〜36.18)|58440|16.10 / 31.06|0|
|再読|4 KiB|7.19 (6.62〜13.94)|284837|3.08 / 8.04|0|

![初回の合計時間](measurements/leaf279-cold.svg)

[再読の比較図](measurements/leaf279-repeat.svg)。初回の読み込み量は81.8%減り、合計時間は初回34.9%、再読79.5%短縮した。論理ファイル長は270,044,337から272,246,628バイトへ約0.8%増えた。分割のため符号化を繰り返す。投入時間や範囲走査とのトレードオフは未測定。この版では初期投入に限定し、後続の更新とコンパクションで同じ配置を保つ保証はない。

Rust 関連199テスト成功。予算を変え、不正入力の拒否、全件・点・範囲の読み戻し、更新後の旧版参照を検査した。Lean 4 の packExact はサイズ判定を関数として与え、十分な再帰回数で二分した非空ページ列を連結すると入力と一致し、各ページは単独行か判定を満たすことを示した。既存カーネルの Aeneas 再抽出は一致。新しい Rust の符号化処理全体を抽出した証明は含まない。

### 280. 更新とコンパクションにも葉のバイト予算を適用

[実装 3129a85](https://github.com/YoshiakiNishimura/persist-collections/commit/3129a8532331c1ceb2aca5b8cd8d8f4ed38cd8f8)。Claude と協議し、DurableBPlusTree の with_leaf_budget(4096usize.try_into().unwrap()) でハンドルごとに選択できるようにした。設定はファイルに保存しない。再オープン後も適用するには再指定する。既存の load_sorted_with_leaf_budget はその投入だけの指定として優先する。

publish は変更順を維持し、WriteBatch とトランザクションは編集対象の葉を再分割する。既存の大きな葉も触らなければそのまま残る。compact は全ての葉を再配置する。単独で予算を超える値の扱いは第279節と同じ。

第278節の cold.py に --repack を指定。WSL ext4、CPU 3、release、先行順を交替して3組。両方式とも同じ16行配置で26万2144件を投入し、64キーごとに先頭バイトを変更する4096件のバッチを一度確定した後、全体をコンパクションした。全件の順序と値を検査し、ファイルの常駐ページ数を0にして別プロセスで2048件を検索。以下は中央値。

|配置|更新 ms|コンパクション ms|初回検索 ms（最小〜最大）|再検索 ms|初回読み込み MiB|
|---|---:|---:|---:|---:|---:|
|16行|166|764|601 (539〜633)|33.21|124.69|
|4 KiB|331|1264|381 (369〜386)|6.66|22.72|

![更新・コンパクション後の初回検索](measurements/leaf280-cold.svg)

[初回データ](measurements/leaf280-cold.csv)・[再検索データ](measurements/leaf280-repeat.csv)・[再検索の比較図](measurements/leaf280-repeat.svg)。更新・圧縮後も初回検索は36.6%、再検索は79.9%短縮した。一方で更新は約2倍、コンパクションは約1.65倍の時間を要した。バイト予算方式では16行から2行までの二分の各段階で符号化が必要で、書き込む葉と分岐も増える。コンパクションでは予算方式のみ書き込みバッファを使用しており、個々の要因の寄与は未分離。

Rust 関連200テスト成功。ファイル内の葉のサイズ、異なる設定の混在、複数の更新経路、圧縮前の固定版と再オープン後の結果を確認した。Lean 4 の repackExact は、編集済みの非空ブロック列のうち任意の部分だけを再分割しても、平坦化した列に対する観測結果が変わらないことを packExact から導く。編集対象の選択と Rust の入出力全体はこの定理の範囲外。既存カーネルの Aeneas 再抽出は一致した。

#### 280 補足　環境に基づく物理戦略の選択

今後は物理戦略ごとに、根拠となる環境情報、取得元、適用条件、未取得時の動作、明示指定、実測結果を併記する。木の順序やファイル形式の制約とは分ける。

| cold.py の選択 | 根拠 | 適用先 |
|---|---|---|
| 引数なし | 各エンジンの通常設定 | 5方式比較 |
| `--budget os-page` | sysconf の SC_PAGE_SIZE | OSのページキャッシュを意識した葉の目標バイト数。--leaf と --repack の既定 |
| `--budget fs-block` | 計測ディレクトリの statvfs.f_bsize | ファイルシステムのブロックサイズを試す |
| `--budget 4096` | 利用者指定の正のバイト数 | 279・280節の条件を他環境で再現する場合 |

引数で予算を指定すると通常の葉との比較になる。取得不能なサイズを固定値で補わない。CPUのアーキテクチャ、実行可能CPU、sysfsから読めたキャッシュライン幅は記録用。CPU命令の選択には別途命令セットの利用可否を確認する。葉の目標サイズは開始位置のアライメントや物理セクターの原子性を保証しない。単独で大きいレコードは目標を超え得る。

[環境記録](measurements/layout-host.csv.host.json)・[動作確認の生データ](measurements/layout-host.csv)。WSL2のext4、CPU 3固定、280節のreleaseバイナリで --repack を3組交互実行し、照合に成功。OSページとFSブロックは各4096 B、CPUキャッシュラインは64 B。対象ファイルのキャッシュは fadvise 後に mincore で確認。ホスト側のキャッシュは制御していない。両サイズが同じ環境であり、選択肢間の性能優劣は判断できない。

### 281. 葉の符号化サイズを予測する選択肢

[実装 93ac256](https://github.com/YoshiakiNishimura/persist-collections/commit/93ac256247787d66b1b03100bb9f43d512eb5081)。Claudeとの協議を踏まえ、`with_predicted_leaf_budget` は直前の符号化長と件数から次の試行件数を推定する。超過したら試行件数を必ず減らし、実際に符号化して検査したバイト列をそのまま書く。単一行の目標超過は許し、レコード上限は維持する。点検索で不利だったため従来の `with_leaf_budget` は二分割のまま。

280節と同条件。WSL2 ext4、CPU 3、同一releaseバイナリを `cold.py RUST NATIVE OUT --repack --budget os-page --baseline RUST` の両方の RUST に指定。[環境](measurements/leaf281-host.json) のOSページは4096 B。262144件、値1 KiB、4096件の一括更新後に全体を再配置し全件照合。3組交互、中央値（最小–最大）。

|処理 ms|二分割|予測|
|---|---:|---:|
|更新|334.14 (307–458)|220.79 (198–251)|
|再配置|1286.03 (1282–1599)|862.40 (745–963)|
|点検索2048件 cold|556.84 (479–565)|679.08 (494–756)|
|同じ検索を反復|6.63 (5.94–8.50)|8.15 (8.12–15.62)|

更新時間34%、再配置時間33%短縮。cold は3678→3016件/秒、p50/p99 は212/903→289/775 µs。反復は308953→251355件/秒。対象ファイルの残留ページは全試行ゼロ、cold 読み込み量は22.72→30.59 MiB。葉に収める行数の増加で読むページが増えた可能性がある。ホストキャッシュ未制御、少数試行のため尾部遅延の改善は判断しない。

![再配置](measurements/leaf281-compact.svg)
![初回](measurements/leaf281-cold.svg)
![反復](measurements/leaf281-repeat.svg)

[初回CSV](measurements/leaf281-cold.csv)・[反復CSV](measurements/leaf281-repeat.csv)。更新・再配置列は同一試行の再掲。Rust対象200件成功、16件ignore、Clippy通過。Leanの hintedExact は受理された分割の順序・重複度・件数と予算条件、retryProgress は再試行の減少を示す。既存Aeneasカーネル再抽出一致。予測器とコーデック自体のRust抽出は含まない。

### 282. 葉の分割位置を保ったまま符号化を一度にする

[実装 6636813](https://github.com/YoshiakiNishimura/persist-collections/commit/663681349e0d706fe6a184227d676ad09e95e123)。281節の予測方式で増えた読み込み量を避けるため、Claudeの提案した行単位の符号化を二分割に適用。Postcard では行を一つのバッファに連続して書き、境界位置を記録する。各分割候補では実際のヘッダーと行区間の長さで判定する。単位型が空で要素の符号化が文脈に依存しない形式だけが SnapshotFormat::append_element を提供できる。未対応形式は従来の全体符号化を使う。予測方式は独立に選択できる。

[環境](measurements/leaf282-host.json) はWSL2 ext4、CPU 3、OSページ4096 B。281節のreleaseバイナリを保存し、今回のものと `cold.py NEW NATIVE OUT --repack --budget os-page --fragments --baseline OLD` で交互に3組実行。どちらも二分割。262144件×1 KiB、4096件一括更新、再配置、全件照合。中央値と最小–最大は以下の通り。

|処理 ms|従来|行バイト再利用|
|---|---:|---:|
|更新|317.28 (306–319)|201.10 (184–206)|
|再配置|1191.23 (1158–1266)|763.05 (716–772)|
|初回2048件|406.62 (327–481)|373.88 (350–458)|
|反復2048件|6.51 (6.30–7.34)|6.82 (5.87–7.17)|

更新時間36.6%、再配置時間35.9%短縮。全試行でファイル合計272246628 B、対象の残留ページ0、初回読み込み22.72 MiB。初回5037→5478件/秒、p50/p99 は176/597→141/451 µs。反復314607→300205件/秒。分散が大きく、ホスト側キャッシュも未制御なので検索速度の優劣は判断しない。

![更新](measurements/leaf282-update.svg)
![再配置](measurements/leaf282-compact.svg)
![初回](measurements/leaf282-cold.svg)
![反復](measurements/leaf282-repeat.svg)

[初回CSV](measurements/leaf282-cold.csv)・[反復CSV](measurements/leaf282-repeat.csv)。更新・再配置は同一測定の再掲。Rust対象201件成功、16件ignore。可変長・奇数件を含む7予算でページファイルのバイト一致を検査。Clippy通過。Lean fragmentSlice は行区間の復元、fragmentPacking は連結可能な符号化を仮定した分割一致を示す。既存Aeneasカーネル再抽出一致。Postcard自体とRustのオフセット構築は抽出対象外。

### 283. MVCCの読み手が履歴を保持する間の空振りGC

[測定コード](https://github.com/YoshiakiNishimura/persist-collections/commit/2af33ab2e095d7ea9698c7a9eb8b1ed3ddd02bf6)。Claudeと検討し、架空の履歴ファイルから実際の同期確定と競合検証に移した。WSL2 ext4のTMPDIRで release の history_latency テスト実行ファイルを指定し `taskset -c 3 python3 pin_cycles.py BIN OUT.csv`。単一スレッドで読取トランザクションを保持し、別ハンドルで同じキーを128回更新。旧値の再読、確定時の WouldBlock、再オープン後の最新値を照合。毎更新後のWatermark回収（eager）と、保持中の回収を省く場合（defer）を3組交互実行。両方とも解放後に16ファイルずつ全回収する。128件は8バッチ分の滞留を作る負荷条件。1周期のウォームアップ後8周期を測定。

|中央値|毎回|保持中は延期|
|---|---:|---:|
|1024更新＋競合検証＋全回収の合計 秒（最小–最大）|6.240 (6.103–7.187)|4.855 (4.840–4.944)|
|合計から算出した更新/秒|164|211|
|更新＋直後の処理 p50 / p99 / p99.9 ms|5.57 / 14.50 / 21.08|4.38 / 9.12 / 16.08|
|保持中のGCと計時オーバーヘッド ms|1108.44|0.21|
|解放後の回収合計 ms|175.83|164.05|

合計時間22.2%減。全試行で保持中の削除はゼロ、解放後は計1024ファイル・37823 Bを回収し各周期末の残存なし。計時は各処理の和であり、読み手の準備、検査用ディレクトリ列挙や再オープンを除く。書き込み自体の所要時間にも差があり、短縮のすべてをGCに帰属できない。保持期間が既知で古い滞留がない場合の上限を見る実験。長期間の定常性、並列負荷、自動判定の効果は未確認。ライブラリの既定動作は維持した。

![履歴保持中のGC比較](measurements/pins283.svg)

[集計](measurements/pins283.csv)・[全更新と周期別回収](measurements/pins283.steps.csv)。Rust対象201件成功、17件ignoreのうちpin_cyclesを別途releaseで実行。Clippy通過。既存Lean Adaptive.defer を含む adaptive_safe と adaptive_iff_scan を再確認しAeneas再抽出一致。性能や回収完了時間を保証する定理ではない。

### 284. 空振りを観測して履歴回収の間隔を自動調整

[実装 f0588aa](https://github.com/YoshiakiNishimura/persist-collections/commit/f0588aa23fe3e0d906f8756d52452d098e979e14)。Claudeと協議し、呼び出し側がストアごとに保持する `HistoryThrottle::new(max_skips)` を追加。既定値0は常に実行。最古の保持世代が同じで削除ゼロの観測が続いたとき、次の回収を1、2、4…回と上限まで延期する。回収方式と独立に `gate.tick(|| tree.collect_history_paced(strategy, keep, cap))?` で選べる。None は未走査。エラー後は次回再走査する。解放通知、容量逼迫、ポリシー変更時は `gate.reset()` して次回を即実行する。必須の永続化処理は延期しない。

283節と同条件、同一releaseバイナリで `taskset -c 3 python3 pin_cycles.py BIN OUT.csv --throttle`。延期上限は1回の回収枠16件に合わせ、毎更新1件の到着を想定。保持終了を通知して全回収する。WSL2 ext4、8周期×128更新、3組交互。

|中央値|毎回実行|自動延期|
|---|---:|---:|
|1024更新＋検証＋全回収 秒（範囲）|5.878 (5.83–28.10)|5.291 (4.82–21.75)|
|更新/秒|174|194|
|保持中のGC処理時間 ms|1060.6|124.1|
|更新＋直後処理 p50 / p99 ms|5.38 / 16.26|4.80 / 10.28|
|解放後の回収合計 ms|190.6|163.5|

保持中の1024回中928回を延期。全試行で旧版参照と競合検出、解放後の1024件・37823 Bの全回収、最新値を確認。合計の中央値は10.0%減。第1組は双方とも大幅に遅く、除外していない。第3組のp99は9.38→10.28 msと悪化。延期上限は呼び出し回数に対するもので、時間や容量を保証しない。未通知の解放を発見するには更新停止後も定期的に呼ぶ必要がある。

![自動延期比較](measurements/pins284.svg)

[集計](measurements/pins284.csv)・[全更新と周期別回収](measurements/pins284.steps.csv)。Rust対象202件成功、17件ignoreのうちpin_cyclesはreleaseで別途実行。Clippy通過。Leanの throttleBound、throttleSafe はカウントダウンの上限と既存の Adaptive.defer による必要履歴の保存を確認。Aeneas既存カーネル再抽出一致。新しいRust制御器自体の抽出、実時間での回収保証は含まない。

### 285. 5方式の比較一覧とOSページ基準の再測定

[測定コード ea5ecc9](https://github.com/YoshiakiNishimura/persist-collections/commit/ea5ecc949ee00ca554e3a66d07dc3162f25a2f83)。各行は同じ操作列による5方式比較の中央値。265・267・269節は当時の測定であり、現在の全戦略の再測定ではない。

|負荷|自作COW|SQLite|redb|RocksDB|LMDB|
|---|---:|---:|---:|---:|---:|
|265 順次10万件一括投入 ms|13.49|27.49|42.35|42.15|20.38|
|265 整数1万件の点検索 ms|4.50|3.01|2.70|15.30|3.03|
|267 範囲 百万行/秒|93.9|16.8|25.5|7.9|151.4|
|265 既存キー単件同期更新 件/秒|382|293|1657|899|983|
|265 128件ずつ同期更新 件/秒|35868|22205|49616|76997|51094|
|269 読み9・書き1 操作/秒|3583|2357|13334|7814|8900|
|285 初回1 KiB点検索 件/秒|4058|6056|4708|5917|9962|
|285 同一列再読 件/秒|287287|486954|355304|218696|1290581|

単件同期更新から新規キー挿入だけのコストは分離できない。277節のグループ確定は4クライアントによるカウンター更新専用の別比較。

#### 285a. 対象ファイルのキャッシュを排除したランダム読み取り

[環境](measurements/cold285.csv.host.json)・[生データ](measurements/cold285.csv)。278節と同じWSL2 ext4、CPU 3、release、262144件×1 KiB、2048件を全値照合、5回循環。今回の `cold.py RUST NATIVE OUT --five-page` は自作の葉の目標をOSから取得した4096 Bに設定。配置の境界指定はない。全試行で対象ファイルの残留ページ0、ホストキャッシュ未制御。

|方式|初回 ms（範囲）|初回p99 µs|読み込み MiB|再読 ms|
|---|---:|---:|---:|---:|
|自作COW|504.68 (431–735)|801.0|22.72|7.13|
|SQLite|338.18 (312–559)|515.9|8.87|4.21|
|redb|434.98 (343–480)|571.3|12.15|5.76|
|RocksDB|346.11 (287–527)|365.5|15.75|9.36|
|LMDB|205.58 (182–304)|3801.1|342.71|1.59|

![5方式の再測定](measurements/cold285.svg)

初回の自作はLMDBの41%、SQLiteの67%のスループット。プロセスのread_bytesには先読みも入り、物理装置の読み込み時間と一対一には対応しない。

#### 285b. 読み手の解放通知がない場合のGC

Claudeと検討したタイマー比較を `periodic_release.py BIN OUT --interval-ms 10` で実行。10 msは実験上の待ち時間。284節の延期上限16回について残り0〜16の全位相を試した。保持中は同期更新ごとに1回または9回旧値を読み、1回GCを試行。解放後は通知時のみ即時リセットして初回実行、それ以外は前回処理後に10 ms待つ。ウォームアップ後17周期、5組交互、各方式3400更新。全周期で競合検出・最新値・全回収を確認した。

|解放後の時間 ms、85周期の中央値（最大）|通知あり|通知なし|
|---|---:|---:|
|最初の回収完了|1.21 (3.19)|94.09 (178.03)|
|全回収完了|121.67 (143.18)|218.11 (320.03)|

[周期別CSV](measurements/period285.csv)・[試行別中央値](measurements/period285-pairs.csv)。単一スレッドの固定遅延試験であり、タイマーの実時間保証はない。解放通知は回収開始の遅れを減らし、通知を失った場合も定期呼び出しで回収できた。

![解放から全回収](measurements/period285-pairs.svg)

Rust対象202件成功、18件ignoreのうちperiodic_releaseはreleaseで別実行。Clippy、既存Leanの延期上限と履歴保護、Aeneasカーネル再抽出一致を確認。

### 286. 新規キーの挿入と既存キーの上書きを切り分ける

[比較コード 6d77c5b](https://github.com/YoshiakiNishimura/persist-collections/commit/6d77c5b4cedcccc277e08dc94b59607d2a1a5f28)・[50試行](measurements/insert286.csv)・[同期の別計測](measurements/sync286.csv)。Claudeと条件を確認し、偶数キー10万件を投入して1万件を読み、同じ順列で既存キー2kを更新する場合と隣の未使用キー2k+1を追加する場合を比較。値は同一。どちらも同じput経路で1024件を1件ずつ同期確定した。新規挿入は途中への挿入で、末尾追加とは分割頻度が異なり得る。各試行で新しいDBを作り、再オープン後に全期待キーと値を時間外に照合した。

WSL2 ext4、release、CPU 3、単一クライアント。265節と同じエンジン構成（COWはFull、SQLiteはDELETE/FULL）。`taskset -c 3 python3 insert.py RUST NATIVE OUT` でエンジン順を循環、前後順を交替、各5組。表は中央値。範囲は新規挿入の1024件合計時間。

|方式|新規 件/秒|上書き 件/秒|新規 秒（最小–最大）|新規 p50 / p99 ms|同じ組の新規時間÷上書き時間の中央値|
|---|---:|---:|---:|---:|---:|
|自作COW|93|92|11.04 (2.57–11.46)|9.58 / 25.74|0.993|
|SQLite|64|61|16.03 (2.93–23.11)|14.04 / 39.07|0.940|
|redb|248|363|4.12 (1.29–4.38)|3.26 / 13.58|1.492|
|RocksDB|318|477|3.22 (1.19–5.89)|1.89 / 13.95|0.994|
|LMDB|157|193|6.51 (1.23–7.23)|5.32 / 19.37|1.197|

![既存キーと新規キーの比較](measurements/insert286.svg)

途中で複数方式の同期遅延が大きく変動した。表の速度は各モードの中央値から算出し、右端は各組内で比を求めてから集計した。絶対速度を265節と直接比較できない。自作の組内比は0.948〜1.033。新規だけに大きい負担は見えない。

別実行の `five_sync.py RUST --adjacent` では両方ともページとアンカーに各1024回のfsyncを観測。新規は合計12.38秒のうち同期11.10秒（89.6%）、上書きは12.68秒のうち11.75秒（92.7%）。straceの影響を含み、上表の速度には混ぜていない。次の改善対象は耐久性を保った同期経路。

Lean 4の AdjacentTrace.lean で順列の単射性と対象キーの区別を確認。ベンチ実装の自動抽出は含まない。Rust対象202件成功、18件ignore、Clippy、既存Leanの履歴安全性、Aeneasカーネル再抽出一致も確認した。

### 287. 新規キーの単件同期確定と最終チェックポイント

[測定と終了試験 2ae990b](https://github.com/YoshiakiNishimura/persist-collections/commit/2ae990b93fa690165a6d82201cc77411209f42f7)。286節の新規挿入を既存のLinux専用RedoTreeでも計測可能にした。Claudeと協議し、最後の未反映分を本体に確定するまで計時。WSL2 ext4、release、CPU 3、1クライアント。10万偶数キーの投入と1万検索後、隣接する未使用奇数キー1024件を1件ずつ同期し、最後に再オープンして101024件を全照合。各方式5回交互、毎回新規DB。閉ループ測定で待ち行列は含まない。

`taskset -c 3 python3 redo_insert.py RUST OUT --keys 64`。272節と同じ上限64キー・64 KiBを使い、1試行で16回の反映を観測できるようにした。全キーが異なり、この整数値ではバイト上限よりキー上限が先に効く。65件目以降64件おきに15回、最後に1回。各putの応答はログ同期後で、次のputが直前の反映を負担する。各列は中央値。

|方式|件/秒|総時間 秒（最小〜最大）|put p50 / p99 / p99.9 / 最大 ms|再オープン ms|
|---|---:|---:|---:|---:|
|直接COW Full|389|2.633 (2.517〜10.999)|2.26 / 8.11 / 14.80 / 18.80|0.030|
|RedoTree|811|1.263 (1.114〜2.066)|1.03 / 5.18 / 8.30 / 12.23|1.404|

総時間の中央値から算出した速度は2.08倍。全5組で短縮したが、初回は直接COWが特に遅く、286節の他社結果と直接順位付けできない。RedoTreeで切り替えを伴う15件の合計は83.20 ms、最終反映は3.81 ms。最終反映は総時間に含みput分位には含まない。

[別実行のシステムコール集計](measurements/redo287-sync.csv) は `python3 redo_sync.py RUST`。直接COWはfsync 2048回、RedoTreeはfdatasync 1024回とfsync 48回。対象ディレクトリへの書き込み要求の成功バイト合計は731276→385317 B。デバイスへの物理書き込み量は未測定。

![単件挿入と最後の反映](measurements/redo287.svg)

[試行別](measurements/redo287.csv)・[全put](measurements/redo287.puts.csv)。RedoTreeは単一所有者による無条件put専用。一般のMVCCや複数プロセスの同時更新には適用しない。子プロセスで63・64・65・128件目の成功直後にデストラクタを通さず終了し、再起動で元の値・挿入値・未挿入キーを照合した。電源断や破損媒体は模擬していない。Rust対象203件成功、18件ignore。Clippy、Leanの redoBounds・redoCheckpoint・redoIdempotent と挿入列の単射性、既存Aeneasカーネル再抽出一致を確認。OS同期の実効性は前提。

### 288. 単件同期挿入を5エンジン・6構成で再比較

[測定コード e9840bc](https://github.com/YoshiakiNishimura/persist-collections/commit/e9840bc5ae910d5050131fd5ae9c289561b5ceca)・[180試行](measurements/segment288.csv)・[全11520応答](measurements/segment288.puts.csv)。286節で同期時間が大きく変動したため、Claudeと相談して短い試行を交互に繰り返した。287節のログ1区間に合わせた64件を1件ずつ同期確定。WSL2 ext4、CPU 3、release、1クライアント。毎回新しいDBに偶数キー10万件を入れ、1万件を読んでから同一の未使用奇数キー列を挿入。6構成の順序を巡回し、6周ごとに正逆を切り替え、各位置に各構成が5回ずつ登場する。再オープン後に100064件の値を全照合した。

`taskset -c 3 python3 segment.py RUST NATIVE OUT.csv --keys 64 --blocks 5` で計測し `python3 segment_plot.py OUT.csv` で集計。各構成30試行の件/秒の中央値。範囲は全試行を含む。p99は各構成1920件の応答をまとめた値。右端は同じ周でRedoTreeの件/秒を対象構成の件/秒で割った比の中央値。

|構成|件/秒|中央50%|最小〜最大|応答p99 ms|RedoTreeとの周別比|
|---|---:|---:|---:|---:|---:|
|LMDB|965|868–1007|431–1222|3.26|0.902|
|RocksDB|845|759–986|440–1080|3.34|0.921|
|自作RedoTree|835|753–898|450–1151|3.18|1.000|
|redb|657|557–750|438–895|4.37|1.262|
|自作COW Full|419|382–456|217–519|8.28|2.045|
|SQLite DELETE/FULL|315|273–342|180–370|9.81|2.647|

![同一キー列の同期挿入比較](measurements/segment288.svg)

RedoTreeは直接COWとSQLiteを各30周、redbを23周、RocksDBを12周、LMDBを7周で上回った。RocksDBとの速度中央値は近いが、差が小さいことだけで同等性能とは判断できない。RedoTreeはLinux単一所有者の無条件put専用。複数ライターや任意のトランザクションに一般化できない。

各エンジンで同期確定が終わるまで測り、自作RedoTreeのみ最後の本体反映（中央値4.27 ms）も総時間に算入。これは個別の応答時間には含まない。他方式では追加の強制フラッシュや圧縮は行っていない。終了と再オープン、照合は時間外。短い負荷のため長期のバックグラウンド処理コストは分からない。ホスト側キャッシュは未制御で、遅い試行も除外していない。

Rust対象203件成功、18件ignore、Clippy、Leanの挿入列単射性・ログ上限・チェックポイント・再適用、既存Aeneasカーネル再抽出一致を確認。ベンチの計時コードは抽出対象外。

### 289. Linuxの先読みヒントとOSページ境界の調査

[実装 46b51b2](https://github.com/YoshiakiNishimura/persist-collections/commit/46b51b23d95840b5e9b6270b810db2f93d1c0cd1)。Claudeの提案から先読みとページ配置の影響を切り分けた。Linuxの読み取りセッションで `view.advise_access(AccessPattern::Random)?` を指定すると、保持しているファイル記述に POSIX_FADV_RANDOM を適用する。物理的に連続した走査向けの Sequential、通常に戻す Normal も選べる。未指定時はOS既定。ヒントは同じセッションの範囲走査にも及び、OSによっては効果がない。デコード済みキャッシュとファイル形式は変更しない。

[環境](measurements/cold289.csv.host.json) はWSL2 ext4、CPU 3、release。285節と同様、OSが報告した4096 Bを葉の目標に設定。262144件×1 KiB、2048件の点検索を全値照合。 `cold.py RUST NATIVE OUT --advice` で7組交互。初回の対象ファイルの残留ページは全試行0、ホストキャッシュは未制御。

|初回|通常|Random|
|---|---:|---:|
|合計 ms 中央値（最小–最大）|472.41 (389–585)|441.12 (377–454)|
|件/秒|4335|4643|
|p50 / p99 µs|184.46 / 911.39|184.56 / 738.25|
|read_bytes MiB|22.72|12.88|
|同じ列の再読合計 ms|7.92|7.38|

初回のプロセス読み込み量は43.3%減、時間の中央値は6.6%減。7組とも初回時間は短縮したがp50はほぼ同じ。再読時は両方式ともread_bytesがゼロ。再読時間の差を先読みの効果とは断定できない。

![初回](measurements/advice289-cold.svg)
![反復](measurements/advice289-repeat.svg)

[初回CSV](measurements/advice289-cold.csv)・[再読CSV](measurements/advice289-repeat.csv)。別途 `cold_trace.py RUST OUT` でstraceのpread64を最初の2048葉まで集計。[オフセット列](measurements/trace289.csv) の分岐2353回はOSページ263枚、葉2048回は3035枚、合計3298枚に要求が及んだ。葉のうち1044回が境界をまたいだ。これは要求バイト範囲から求めたページ数でディスクの物理I/O回数ではない。境界に揃える場合はファイル増加との比較が必要になる。

Rust対象204件成功、18件ignore。読み手の固定版、空の木、点・範囲検索、ヒント切り替えをテスト。Clippy、Leanの hit_or_miss・seekMember・scanDescentExact、既存Aeneasカーネル再抽出一致を確認。OSヒントそのものは抽出対象外。

### 290. OSページ境界をまたぐ葉だけ配置をずらす

[実装 010317e](https://github.com/YoshiakiNishimura/persist-collections/commit/010317e3dcde6b69e674b2ebcfea8020cd055c9f)。`tree.with_leaf_boundary(Some(unit))` で新しく書く葉の配置を選べる。unit は実行環境から得た非ゼロのバイト数。長さ欄を含めて1単位に収まる葉が境界をまたぐ場合だけ次の境界に進む。単位を超える葉はそのまま書く。葉の目標サイズ・件数・論理順序とは独立。Noneまたは再オープンで以降の書き込みは密配置に戻る。既存の葉は再配置まで変わらない。

Claudeから旧版の連続読み取りと互換性への指摘があり、絶対アドレスのリンクをたどることを確認した。空隙は参照されず、追加レコードや形式変更は不要。289節の旧バイナリでも新配置の2048件を2回照合できた。異なるOSページサイズの環境に移すと境界の効果は保証されない。

[環境](measurements/cold290.csv.host.json) はWSL2 ext4、CPU 3、release。 `cold.py RUST NATIVE OUT --align` で7組交互。どちらもOSページから取得した4096 Bを葉の目標に使い、二分割・Random指定、262144件×1 KiB、ランダム2048件を全値照合。初回の対象ファイルの残留ページは全試行0、ホストキャッシュは未制御。

|指標|密配置|境界を考慮|
|---|---:|---:|
|初回 ms 中央値（最小–最大）|455.88 (348–577)|335.78 (268–517)|
|初回 件/秒|4492|6099|
|初回 p50 / p99 µs|191.02 / 835.78|135.52 / 496.05|
|初回 read_bytes MiB|12.88|9.04|
|再読 ms 中央値|6.88|6.38|
|ファイル合計 B|272246628|538008778|

初回は7組中6組で短縮。中央値で時間26.3%減、読み込み量29.8%減、ファイル長97.6%増。2行の葉が半ページを少し超えるため空隙が大きい。実ディスク割当量は未計測。容量との交換条件があるので既定は密配置を維持した。

![初回](measurements/alignment290-cold.svg)
![反復](measurements/alignment290-repeat.svg)

[初回CSV](measurements/alignment290-cold.csv)・[再読CSV](measurements/alignment290-repeat.csv)・[別実行のpread64集計](measurements/trace290.csv)。後者は `PC_LEAF_BOUNDARY=$(getconf PAGESIZE) python3 cold_trace.py RUST OUT` で測定。289節の境界またぎ1044回が0回になり、要求範囲のOSページ数は3298→2314枚。

Rust対象205件成功、18件ignore。非2冪境界、単位超過、更新・再配置と旧版参照を検査。Clippy通過。Lean leafContained は任意の正の単位での境界内配置と空隙上限、gappedRecord は既存バイト列の保存と絶対位置での読み戻しを証明。既存Aeneasカーネル再抽出一致。新しいRustの配置処理とOSのファイル操作は直接抽出していない。

### 291. 葉幅予測とOSページ境界を組み合わせる

[実装と証明 986302b](https://github.com/YoshiakiNishimura/persist-collections/commit/986302b1a162da241c0d10711439d94e6e94b2f6)。Claudeと相談し、既存の二つの選択肢を独立に切り替えた。WSL2 ext4、CPU 3固定、release。葉の目標と配置境界はOSの報告値4096 B、全方式でLinuxのRandomを指定。値1 KiB×262144件、同じ2048キーを全値照合。各方式が全順番に現れるよう巡回した。初回の対象ファイル残留ページは全試行0、ホスト側キャッシュは未制御。

|分割・配置|ファイル MiB|初回 ms 中央値（範囲）|件/秒|初回 p99 µs|読み込み MiB|再読 ms|
|---|---:|---:|---:|---:|---:|---:|
|二分割・密配置|259.63|406.26 (316–624)|5041|597|12.88|6.81|
|二分割・境界内|513.09|279.27 (212–399)|7334|348|9.04|6.27|
|予測・密配置|258.83|489.70 (376–877)|4182|758|14.52|8.81|
|予測・境界内|342.04|287.82 (215–466)|7115|429|8.61|7.76|

境界内配置同士では、予測を併用するとファイル長が33.3%減り、初回時間の中央値は3.1%増えた。二分割・密配置と比べるとファイル長は31.7%増、初回時間は29.2%減。再読ではデコードする行の多さが不利になり得る。今回の固定幅データで最速だったのは二分割・境界内。既定設定は変更しない。

![4方式の比較](measurements/cold291.svg)

別試験で従来の16行単位の木から4096件を一括更新し、再配置後に全件照合した。更新／コンパクションの中央値（ms）は表の順に244／1021、315／1180、246／979、279／1036。各4回で範囲が重なり、優劣の断定には不足する。単件同期insertの測定ではない。

[読取12周](measurements/cold291.csv)・[環境](measurements/cold291.csv.host.json)・[更新4周](measurements/rep291.csv)・[環境](measurements/rep291.csv.host.json)。`cold.py RUST NATIVE OUT --layout-matrix` と同じ引数に `--repack` を追加した試験。反復行の更新欄は初回と同じ測定。[予測・境界内の別トレース](measurements/trace291.csv) では初回の葉2048件は3092〜3098 Bで境界またぎ0件。対象ファイルのpread64は6182回。実際のディスク命令数は不明。

利用例は `tree.with_predicted_leaf_budget(budget).with_leaf_boundary(Some(unit))`。予測は符号化後の実サイズを毎回検査する。単独で目標を超える行は境界内に収まらない場合がある。Leanの paddingBound と predictedLayout は、正の長さの葉列で空隙合計と葉数の和が符号化済み葉サイズの合計以下であること、行の復元と単一行例外を示す。分岐・旧世代を含む総ファイル長の上限ではない。Rust対象205件成功、18件ignore、Clippy、既存Aeneasカーネル再抽出一致を確認。Rustの予測器そのものは未抽出。

### 292. 5エンジンで初回点検索・再読・再オープンを再比較

[測定コード 2af1f6f](https://github.com/YoshiakiNishimura/persist-collections/commit/2af1f6f6d8faadd377d1425ad2b5d0c4c0e8bb35)・[全162試行](measurements/cold292.csv)・[環境記録](measurements/cold292.csv.host.json)。Claudeと比較条件を検討し、291節の容量と速度を両立した配置、比較用の従来配置、LMDBの先読み有無を同一試験に含めた。WSL2 ext4、CPU 3固定、release。262144件×1 KiBを各構成で一度投入。毎回対象ファイルのOSキャッシュを排除し、mincoreで残留0を確認。新プロセスで再オープンし、同じ2048キーを2回読み全値を照合。9構成を正逆に巡回し、各構成が全位置に2回ずつ現れる18周。ホスト側や装置のキャッシュは未制御。

|構成|初回 件/秒（中央50%）|初回p99 µs|初回読み込み MiB|再読 ms|開く ms|ファイル MiB|
|---|---:|---:|---:|---:|---:|---:|
|LMDB 通常|9745 (9219–10907)|4159|342.71|1.76|0.76|342.88|
|自作 予測＋境界内|7207 (5434–7964)|367|8.61|8.05|0.51|342.04|
|SQLite|6918 (5890–7545)|375|8.87|3.87|0.62|342.20|
|自作 二分割＋境界内|6438 (5252–7728)|475|9.04|6.30|0.56|513.09|
|LMDB MDB_NORDAHEAD|6162 (4664–6730)|481|9.46|1.83|0.72|342.88|
|RocksDB|6006 (5178–6957)|388|15.75|8.49|12.39|262.01|
|自作 二分割＋密配置|4418 (3399–4937)|651|12.88|6.77|0.55|259.63|
|redb|4392 (4201–5174)|647|12.15|6.07|2.38|538.68|
|自作 件数基準|2881 (2403–3158)|984|124.69|35.08|0.66|257.53|

各列は試行別の中央値。初回の件/秒は個々の取得時間の合計から算出。開く時間には読み取り準備を含め、初回検索と分けた。CSVの再読行のopen列は同じ試行の再掲。read_bytesはLinuxのプロセスI/Oで、物理装置の読み込み量と一致するとは限らない。

![初回検索と再読の比較](measurements/cold292.svg)

予測＋境界内は件数基準より全18周で高速。SQLiteとは9勝9敗で、同じ周での速度比の中央値は0.987倍。初回速度の中央値は近く、再読時間はSQLiteの約2.1倍かかった。通常のLMDBには1勝17敗で、LMDBは大きい先読み量と高いp99を伴った。今回の負荷で先読みを抑えるとLMDBは初回速度が低下した。再読の課題を調べるため、次は葉の読み込み回数とデコードの負担を分けて測る。

自作の件数基準のみ通常の先読み、他の自作構成はRandom指定でOSページ由来の4096 Bを葉の目標に使用。SQLiteはmmap無効、RocksDBは無圧縮。自作の分岐キャッシュ、redb・SQLiteのキャッシュ、RocksDBのブロックキャッシュは各4 MiBを目安としたが対象と管理方式が異なる。LMDBはmmap利用。総メモリ上限の統一や各方式の最適設定探索はしていない。

再現は `taskset -c 3 python3 cold.py RUST NATIVE OUT.csv --compare-layouts` と `python3 cold_compare.py OUT.csv`。Rust対象205件成功、18件ignore。Clippy、C++警告のエラー化、Leanの配置・探索証明、Aeneas既存カーネル再抽出一致を確認。比較アダプター自体は証明対象外。

### 293. OSページの残り幅で点検索の最初の読み取り量を決める

[実装 6ce3c10](https://github.com/YoshiakiNishimura/persist-collections/commit/6ce3c105d85b5ccc7b9ce1e0ae9abf3c3e07571e)。Claudeと検討し、Unixで `view.get_with_page_prefix(&key, levels, unit)?` を追加した。呼び出し側が実測したOSページ幅を非ゼロ値として渡す。読み取り位置から次の境界までを最初に要求し、長さ欄の4 Bだけは境界をまたげる。固定版の末尾と従来のスタック上限4 KiBを超えない。長いレコードや短い読み取りでは既存の検証・追加読み取りを使う。既定の512 Bと定数指定の経路も維持した。

[環境](measurements/cold293.csv.host.json) はWSL2 ext4、CPU 3、release、OSページ4096 B。292節の予測＋境界内、Random、1 KiB×262144件を固定し、`cold.py RUST NATIVE OUT --prefixes` で20組交互。2048件を2回全値照合。対象ファイルの初回残留ページは0、ホストキャッシュは未制御。

|条件|2048件 ms 中央値（範囲）|件/秒|p50 / p99 µs|read_bytes MiB|
|---|---:|---:|---:|---:|
|初回 固定|348.11 (243–488)|5883|138.44 / 637.07|8.61|
|初回 境界まで|343.09 (257–412)|5969|125.36 / 694.31|8.61|
|再読 固定|8.81 (7.72–12.67)|232465|3.64 / 6.32|0|
|再読 境界まで|8.05 (7.23–10.74)|254416|3.41 / 5.67|0|

再読は20組中18組で短縮し、時間の中央値は8.6%減。初回は10勝10敗でp99は悪化した。別実行のstraceでページファイルへのpread64は初回6182→4194回、再読4096→2048回。初回の要求範囲はどちらもOSページ2206枚だが、返されたバイト合計は7410388→12599995 Bに増えた。システムコール削減だけでは292節で観測した再読の差は埋まらない。

![初回](measurements/prefix293-cold.svg)
![再読](measurements/prefix293-repeat.svg)

[初回CSV](measurements/prefix293-cold.csv)・[再読CSV](measurements/prefix293-repeat.csv)・[固定の初回トレース](measurements/trace293-fixed.csv)・[境界の初回トレース](measurements/trace293-boundary.csv)。後者は `PC_PREDICT=1 PC_LEAF_BOUNDARY=$(getconf PAGESIZE) PC_PAGE_PREFIX=$(getconf PAGESIZE) python3 cold_trace.py RUST OUT`。固定ではPC_PAGE_PREFIXを外す。

Rust対象206件成功、18件ignore、Clippy通過。境界端・EOF・非2冪幅・64 KiB・キャッシュ統計の一致を検査。Lean SessionRead の pagePrefixBound と pagePrefixExact は要求上限と短い読み取り時のデコード・計上サイズの一致を示す。既存Aeneasカーネル再抽出一致。OSの実際の読み取り動作と新規Rust関数自体は抽出対象外。計時後のClippy対応で剰余演算の非ゼロ型を直接使用した。

### 294. バイト列を要素単位から一括デコードへ

[実装 91910a4](https://github.com/YoshiakiNishimura/persist-collections/commit/91910a48c11913c3aa7a65fa6b1effc8fbb88c7f)。Claudeと検討し、Serdeのバイト列専用経路を使う `BinaryValue(pub Vec<u8>)` を追加した。キャッシュと読み取り結果が一時バッファより長生きできるよう、所有権を持つ値を返す。借用バッファからは一括コピーがあり、ゼロコピーではない。通常のVecの実装や既定設定は維持した。

Postcardでは同じスキーマの `DurableBPlusTree<u64, Vec<u8>, Postcard>` を `DurableBPlusTree<u64, BinaryValue, Postcard>` として開ける。取得値の .0 がVec。空列、長さの可変長整数境界、全バイト値、切り詰め、末尾余分、更新・再配置後の逆方向の読み取りを検査。JSONとMessagePackは各形式での往復のみ検査した。整数列とバイナリを区別する形式では別スキーマで扱う。

[環境](measurements/cold294.csv.host.json) はWSL2 ext4、CPU 3、release。 `cold.py RUST NATIVE OUT --binary-values`。両方ともVecで投入、予測＋境界内配置、Random、OSページ境界までの読み取り、262144件×1 KiB、2048件全値照合。20組交互。初回の対象ファイル残留ページは0、ホストキャッシュ未制御。

|条件|2048件 ms 中央値（範囲）|件/秒|p50 / p99 µs|read_bytes MiB|
|---|---:|---:|---:|---:|
|初回 Vec|352.51 (270–430)|5810|135.95 / 706.95|8.61|
|初回 BinaryValue|352.56 (318–483)|5809|138.03 / 736.35|8.61|
|再読 Vec|8.01 (7.16–9.05)|255727|3.40 / 6.16|0|
|再読 BinaryValue|3.45 (2.87–4.01)|594205|1.34 / 3.52|0|

再読は20組すべてで短縮し、中央値の比で2.32倍。初回は7勝13敗で改善を確認できない。値の取得と照合に同じ操作列を使い、照合時間は除外した。アロケーションとコピーの寄与は個別に測っていない。

![初回](measurements/binary294-cold.svg)
![再読](measurements/binary294-repeat.svg)

[初回CSV](measurements/binary294-cold.csv)・[再読CSV](measurements/binary294-repeat.csv)。Rustライブラリ268件と対象統合110件成功、計20件ignore。Clippy通過。Lean SessionRead の bulkEquivalent と bulkFrame は、同じ長さを復号し各u8が1バイトである前提で、逐次版と一括版の値・未消費部分・短い入力時の失敗が一致することを示す。既存Aeneasカーネル再抽出一致。SerdeやPostcard本体の直接証明は含まない。

### 295. 一括デコード後の5エンジン比較

[測定コード 48098fc](https://github.com/YoshiakiNishimura/persist-collections/commit/48098fc55f0001c918c5b780b3e37cf40bc1bd81)・[全162試行](measurements/cold295.csv)・[周別比の集計](measurements/cold295.ratios.csv)・[環境](measurements/cold295.csv.host.json)。Claudeと協議し、初回と再読を分けて292節の条件で再比較。WSL2 ext4、CPU 3、release、単一クライアント。262144件×1 KiB。新プロセスごとに対象ファイルのOSキャッシュ残留0を確認して開き、同じ2048キーを2回読み全値照合。9構成を正逆に巡回し、構成ごとに18試行。ホスト側キャッシュは未制御。

|構成|初回 件/秒|再読 件/秒|再読 p99 µs|初回読み込み MiB|
|---|---:|---:|---:|---:|
|LMDB 通常|11015|1346349|1.54|342.71|
|LMDB MDB_NORDAHEAD|6541|1106268|1.84|9.46|
|自作 ページ幅＋BinaryValue|7268|767231|3.22|8.61|
|SQLite|7445|531692|4.36|8.87|
|redb|5329|368358|5.64|12.15|
|自作 ページ幅＋Vec|7032|272965|8.03|8.61|
|自作 512 B＋Vec|7502|257394|6.32|8.61|
|RocksDB|7290|252774|7.50|15.75|
|自作 件数基準|3333|56305|39.27|124.69|

各列は試行別の中央値。読み取り中のread_bytesを使い、再オープン・読み取り準備と照合を時間外にした。自作の件数基準以外は幅予測・境界内配置・Randomを共通化し、同じVec形式で保存。ページ幅には実測したOSページ4096 Bを指定。キャッシュの対象と管理方式は292節と同じで、全プロセスのメモリ量を揃えた試験ではない。

![再読結果](measurements/cold295.repeat.svg)
![初回結果](measurements/cold295.svg)

再読はBinaryValueがSQLiteを18周中17周で上回った。同じ周の速度比の中央値は1.43倍（区間1.27〜1.56）。LMDB通常に対しては0.54倍（0.50〜0.61）。初回のSQLite比は1.02倍（0.89〜1.12）、RocksDB比は1.02倍（0.95〜1.18）で、優劣は判定できない。区間は18個の周別比を昇順にした第5〜14順位。各周が独立かつ共通の連続分布なら母中央値に対する被覆率は約96.9%。ホスト負荷の時間変動や多重比較は補正していない。

`taskset -c 3 python3 cold.py RUST NATIVE OUT.csv --compare-binary` と `python3 cold_compare.py OUT.csv` で再現できる。別途両ページ幅構成をstraceで検査し、初回4194回・再読2048回のpread64と[初回オフセット列](measurements/trace293-boundary.csv)が一致した。デコード比較の差をシステムコール数の違いでは説明できない。

Rust対象378件成功、20件ignore。Clippy、既存Leanの配置・探索証明、Aeneasカーネル再抽出一致を確認。実測比やベンチマーク自体は証明対象外。

### 296. 葉のバイト列を借用してヒットした値だけをコピー

[実装 922f432](https://github.com/YoshiakiNishimura/persist-collections/commit/922f432d276a9dc68370e3da13932d0f2f6386cd)。Claudeと検討し、PostcardとBinaryValueの読み取りセッションに `view.get_binary(&key, unit)?` を追加。unitは293節のページ境界幅。分岐だけをキャッシュする場合とキャッシュ無効時に、葉の値を読み取りバッファから借用する。ヘッダー、末尾余分、キー順、境界キー、子アドレスは既存の検証を共用。二分探索で見つけた値だけを所有するBinaryValueへコピーする。葉の行リストとキーのデコードは残る。全ページキャッシュでは葉を保存するため通常経路を使う。

[環境](measurements/cold296.csv.host.json) はWSL2 ext4、CPU 3、release。 `cold.py RUST NATIVE OUT --borrow-leaf`。予測＋境界内配置、OSページ幅、Random、分岐キャッシュを共通にし、262144件×1 KiBから2048件を全値照合。20組交互。対象ファイルの初回残留ページ0、ホスト側キャッシュは未制御。

|条件|2048件 ms 中央値（範囲）|件/秒|p50 / p99 µs|
|---|---:|---:|---:|
|初回 所有|337.24 (254–624)|6073|140.06 / 481.52|
|初回 借用|323.18 (269–645)|6337|127.07 / 475.97|
|再読 所有|3.27 (2.76–6.34)|626302|1.39 / 3.64|
|再読 借用|3.04 (2.60–6.09)|673352|1.33 / 3.38|

再読は20組中14組で短縮、速度中央値の比は1.08倍、各組内の速度比の中央値は1.05倍。初回は13組で短縮。両方式のread_bytesは初回8.61 MiB、再読0。別実行のstraceで初回4194回、再読2048回のpread64と[初回オフセット列](measurements/trace293-boundary.csv)の一致を確認。メモリ割り当て回数自体は未計測。

![初回](measurements/borrow296-cold.svg)
![再読](measurements/borrow296-repeat.svg)

[初回CSV](measurements/borrow296-cold.csv)・[再読CSV](measurements/borrow296-repeat.csv)。Rust対象379件成功、20件ignore。空の木、ヒットと欠落、長い値、全キャッシュ方針の統計、旧版を保持した更新を検査。Clippy通過。Lean SessionRead.copySelected は検証後のキー列だけから位置を選ぶ場合、選択と所有値への変換の順序を入れ替えても結果が一致することを示す。既存Aeneasカーネル再抽出一致。新しい借用経路のRustコード自体は抽出対象外。

### 297. 同じ確定版の物理アクセスを選ぶ

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/d45b10dc51a932dc911c9e53dea0f4dc318d59cf)。Linux の任意機能 `mmap` を有効にすると、COW の ReadSession で `unsafe { view.map_committed(AccessPattern::Random)? }` と `view.use_positioned_reads()` を切り替えられる。対象は read_prefix を通るページ取得。既定は従来の位置指定読み取り。論理木・ファイル形式・確定方法は共通。マップの長さは公開済み末尾まで。マップを解放してから arena の保護を解除する。外部の書き換え・切り詰め・穴開けを防げる環境に限る。ページフォルト時の I/O 障害で SIGBUS が起き得る。

第296節と同じ借用デコーダ、ホスト由来の4 KiB境界、ランダムアクセスのヒントを使用。`cold.py RUST NATIVE OUTPUT --mapped`。WSL、release、CPU 3、262144件、1 KiB値、20組交互実行。[環境](measurements/cold297.csv.host.json)。対象ファイルの常駐ゼロを確認し、各回2048件を同じプロセスで2周。各値を照合。オープン・マップ作成・結果照合は時間外。

|検索|合計ms 中央値 (最小–最大)|件/秒|p50 / p99 µs|
|---|---:|---:|---:|
|初回 pread|288.36 (231.37–470.12)|7102|120.78 / 359.22|
|初回 mmap|290.59 (228.48–384.99)|7048|111.88 / 413.19|
|再読 pread|2.95 (2.71–5.35)|694040|1.26 / 3.56|
|再読 mmap|1.57 (1.28–2.17)|1306519|0.67 / 1.59|

再読は全20組で短縮、組内速度比の中央値1.88倍。初回は9組で短縮、中央値0.96倍で改善は確認できない。両方式の read_bytes 中央値は初回8.61 MiB、再読0。ホスト側のキャッシュは制御していない。

![初回](measurements/mapping297-cold.svg)
![再読](measurements/mapping297-repeat.svg)

[初回CSV](measurements/mapping297-cold.csv)・[再読CSV](measurements/mapping297-repeat.csv)。Lean 4 の SessionRead.mappedPinned は不変な公開済みバイト列に任意の末尾を追記しても、公開長に制限したマップのレコード解釈と任意の先読み幅による旧版の読み取りが一致することを証明。既存Aeneasカーネルの再抽出一致。新規のRust経路、OSのマッピング、ロック実装自体は証明対象外。
Rust対象380件成功、20件ignore。更新後の旧版参照と位置指定読み取りへの復帰を検査。Clippy通過。

### 298. 版ごとの検索結果キャッシュと並行読み取り

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/a82e176932940f29a166e7331f9304c2167b2689)。既存のページキャッシュとは独立に、点検索結果の保存先（なし、読み手専用、グループ共有）と追い出し（FIFO、LRU）を選ぶ。グループは一つの版を固定し、別の版と共有しない。正常な該当なしも保存する。エラーは保存しない。キーの順序と値の複製は不変とする。共有の順序は一つで、LRUを選んだ読み手のヒットだけが順序を更新する。clear_shared は全件追い出しであり、並行中の検索で再充填され得る。共有ロックは読み取り元へのアクセス前に解放する。

```rust
use persist_collections::{CachePolicy, result_cache::{Group, Plan, Replacement}};
let group = Group::parallel(&db, CachePolicy::Disabled, workers, shared_entries)?;
let mut reader = group.reader_on(worker_id, Plan::Local(Replacement::Fifo), local_entries);
let start = std::time::Instant::now();
for key in &keys { let value = reader.get(key)?; }
let next = reader.adapt_latency(start.elapsed(), switch_penalty_ns);
```

workers は NonZeroUsize。読み取り元は worker_id を本数で割った余りで決まる。各読み取り元が個別に版とページキャッシュを保持する。長寿命のグループは回収を遅らせる。結果の上限は共有枠＋各読み手の専用枠の合計件数で、ヒープのバイト上限ではない。Group::new は既存セッションを一つ使う。

adapt_latency は各候補を一窓ずつ試し、直近の実測 ns/件と切り替えペナルティを既存 adaptive::Controller に渡す。有効な現行戦略からは同じ候補が2回連続で勝つと切り替える。負荷変化時は switch で再探索可能。optimize では独自の費用推定関数と目的関数を渡せる。全期間の最適性や固定戦略に対する優位は保証しない。

WSL ネイティブ領域、release、CPU 2,3。2読み手が各8192回、同じ65536件の木で値を全件照合。hot は256キー、wide は全域、両者は読み手間で同じ検索列。independent は全域でシードを変更。各条件32回、順方向と逆方向の巡回で順番を均等化。OSキャッシュは排出しない。合計時間は検算・探索を含み、p99はget単体。初期化は時間外。serial は一つの読み取り元を共有、direct は各スレッドで直接 ReadSession、bypass は2本の読み取り元で結果保存なし。全方式ともページキャッシュは各セッションで分岐のみ4096ページ・4 MiB上限。local_fifo と local は各512件の専用FIFOとLRU、fifo と shared は1024件の共有FIFOとLRU。auto は各512件の観測窓で切り替えペナルティ0。共有・専用の両枠が存在するので総メモリは固定方式と同一とは限らない。

|負荷|戦略|百万件/秒 中央値 (最小–最大)|p99 µs 中央値|ヒット数 中央値|
|---|---|---:|---:|---:|
|hot|serial|1.25 (1.01–1.51)|22.99|0|
|hot|direct|4.40 (2.50–4.98)|0.72|0|
|hot|bypass|4.26 (2.80–4.52)|0.53|0|
|hot|local_fifo|22.06 (12.35–24.55)|0.59|15872|
|hot|local|10.55 (6.31–11.35)|0.61|15872|
|hot|fifo|10.97 (9.03–15.53)|0.88|15902|
|hot|shared|2.00 (1.49–3.10)|16.08|16040.5|
|hot|auto|6.28 (4.22–7.36)|1.10|13577|
|wide|serial|0.98 (0.81–1.23)|23.80|0|
|wide|direct|3.68 (1.58–4.27)|0.93|0|
|wide|bypass|3.39 (2.72–3.98)|0.98|0|
|wide|local_fifo|2.23 (1.64–2.61)|1.34|140|
|wide|local|2.23 (1.32–2.60)|1.36|138|
|wide|fifo|1.62 (1.49–1.74)|2.05|1876.5|
|wide|shared|1.49 (1.00–1.66)|4.37|2372|
|wide|auto|2.41 (1.20–2.77)|1.54|485.5|
|independent|serial|0.97 (0.66–1.22)|23.98|0|
|independent|direct|4.04 (2.63–4.31)|0.94|0|
|independent|bypass|3.73 (2.42–4.00)|0.96|0|
|independent|local_fifo|2.34 (1.75–2.63)|1.52|140|
|independent|local|2.27 (1.45–2.60)|1.38|139|
|independent|fifo|1.08 (0.86–1.17)|8.09|267|
|independent|shared|1.08 (0.78–1.21)|6.42|264|
|independent|auto|2.28 (1.34–2.59)|2.10|91|

![検索結果キャッシュ](measurements/result298.svg)

[生データ](measurements/result298.csv)・[測定コード](examples/result_cache.rs)・[描画](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_cache.py)。独立検索列の結果保存なしで、読み取り元を1本から2本に増やすと0.97から3.73百万件/秒。hot では専用FIFOが direct の約5倍。共有LRUは専用FIFOよりヒットが多いが低速。ロックや順序更新の費用は個別には測っていない。auto は探索込みで hot では direct を上回るが、全域では下回る。短い負荷では試行費用が無視できない。

Lean 4 の SessionRead.Results.arbitraryTrace は、読み手を任意の保存先へ向ける操作、共有、バイパス、同じ版からの充填、任意の追い出しを任意の有限列で実行した後の点検索が元の写像と一致することを示す。途中の任意の接頭列にも適用できる。前提は読み取り元が同じ不変の写像を返すこと。Rust の並行処理を原子的な操作列として扱い、ロック実装、Rustコード全体との対応や速度予測の精度は証明していない。既存Aeneasカーネルの再抽出一致。

#### HW構成検討への応用案（未実装）

同じ測定モデルを順方向と逆方向から使う。入力は読み書き比率、キー・値幅、アクセス分布、作業集合、並行数、同期・複製条件、目標件数/秒とp99、候補機の実測特性。各戦略について目標件数/秒に実測CPU秒/件、転送バイト/件、物理I/O回数/件をそれぞれ掛け、必要なコア相当数、帯域、IOPSの下限を求める。メモリは同時常駐量から別に求める。逆に各資源の容量を単位需要で割った値の最小値は理想化した処理量上限。競合する直列区間も独立の制約にする。p99は平均需要だけでは決まらず、負荷別遅延分布がなければ未知と表示する。未計測の機種への外挿と検証済みの値は区別する。この節の結果のみで必要HWを断定できない。

将来の移植先は機種を固定せず、現行機の匿名化した負荷記録を保存し、候補機の仕様と校正値を後から差し替える。SSDは実効容量、持続書込、同期遅延、ランダム読取、書込耐久量を分ける。DRAMは容量とチャネル構成、実効帯域、遅延を分け、DDR世代だけで速度を決めない。GPUは対応する実行経路があり、転送・起動時間込みでCPUに勝つ負荷に限りVRAM・実効帯域・転送帯域を比較する。購入後は同じ負荷を再生して誤差を記録する。

### 299. mmap の先読みと5エンジンの比較

[測定コード](https://github.com/YoshiakiNishimura/persist-collections/commit/0b6f002e756eb3b3dc303c6a1027e9baf1a3cc92)。第295節と同じWSLネイティブ領域・release・CPU 3。Claudeの助言に沿って初回と再読を分離。第297節の借用経路に通常の先読み設定を追加。COWの物理配置は共通。262144キー、値1 KiB、単一クライアント。9構成を正逆の巡回で各18回、各回2048件の同じ検索列を2周。初回のオープン前に対象ファイルのゲスト常駐ゼロを確認。全663552件の値を照合。オープンと検算は時間外。エンジンごとの内部キャッシュ、圧縮、検査、ホスト側キャッシュは統一していない。

|方式|初回 件/秒|再読 件/秒|初回 p99 µs|初回 read_bytes MiB|
|---|---:|---:|---:|---:|
|COW mmap 通常|10463|1509971|3937|341.91|
|LMDB 通常|9578|1275603|4279|342.71|
|COW mmap Random|7482|1292324|389|8.61|
|COW pread 借用|6940|784041|425|8.61|
|LMDB NORDAHEAD|6137|1097158|499|9.46|
|SQLite|6833|536710|435|8.87|
|RocksDB|6336|244900|368|15.75|
|redb|4989|361051|529|12.15|

中央値。通常設定同士でCOW mmapがLMDBより速かったのは初回14/18組、再読15/18組。組内速度比中央値1.08倍と1.19倍。この負荷での比較に限る。通常設定ではCOWのプロセス読取量がRandomの約40倍、初回p99が約10倍。ピーク件数だけで既定値を変えない。実SSD転送量や実機での再現性は未確認。

![初回](measurements/cold299.svg)
![再読](measurements/cold299.repeat.svg)

[生データ](measurements/cold299.csv)・[環境](measurements/cold299.csv.host.json)・[Random基準の組内比](measurements/cold299.ratios.csv)・[移植先との比較用プロファイル](measurements/cold299.profile.json)。再現は `cold.py RUST NATIVE OUTPUT --compare-mapped`、続いて `python3 cold_compare.py OUTPUT` と `python3 point_profile.py OUTPUT`。プロファイルv1は合成負荷の生成条件と実測中央値を保持する。CPU需要、必要メモリ、GPU性能の推定は含まない。測定ツールのみ変更。Clippyと既存の版保持テスト通過。前節のLean証明・抽出対象に変更なし。

### 300. 既知の分岐から次に必要なページだけを先読みする

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/cf979a3fe33a1d00ba3a9b5866bd4197385c264f)。Claudeとの検討から、LinuxのReadSessionに `prefetch_keys(keys, unit)` を追加。キャッシュ済み分岐だけをたどり、最初の未登録ページについて1キーあたり最大1回、公開済み末尾と指定境界で切った範囲をWillNeedで通知する。unitはホストのページサイズ。空の木と既にキャッシュされた葉は通知しない。通常の検索経路で順に読み直すため、通知失敗時も検索できる。OSの実際の先読み量・完了・常駐量は保証しない。

`cold.py RUST NATIVE OUTPUT --prefetch`。WSL、release、CPU 3。第299節と同じ262144キー・1 KiB値で、64件ずつ32バッチ。5条件を正逆巡回で各10回、初回と再読の全204800件照合。各初回の開始前に対象ファイルのゲスト常駐ゼロを確認。時間はオープンと検算を除き、ヒント発行と結果配列生成を含む。バッチの最大時間は32標本の最大値を各回で求めた中央値（CSVのbatch_p99_nsとbatch_p999_nsはともに最大値）。単件p99とは比較できない。

|mmap設定|初回 件/秒 中央値 (最小–最大)|最大バッチ ms|初回 read_bytes MiB|再読 件/秒|
|---|---:|---:|---:|---:|
|通常|7794 (6145–9162)|183.56|341.91|1178494|
|Random|5068 (3267–6953)|26.54|8.61|1288643|
|Random + 4件先読み|6010 (4500–6879)|23.05|8.61|722602|
|Random + 16件先読み|6433 (4918–8797)|24.97|8.61|770957|
|Random + 64件先読み|7071 (3723–8318)|21.12|8.61|874893|

64件の窓はRandom単独に対して初回10組中9組で短縮（組内速度比中央値1.48倍）。再読は全組で低下（同0.70倍）。通常設定の初回処理量には届かない。先読みは明示選択のままとする。ホスト側の常駐、無駄な先読み量、実SSD負荷は未測定。

![初回と再読](measurements/cold300.svg)

[CSV](measurements/cold300.csv)・[環境](measurements/cold300.csv.host.json)・[作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_prefetch.py)。Lean 4 SessionRead.hintExtent はヒント範囲の上限、hintOrder は任意の常駐状態変化が固定版の検索写像を変えない前提で、窓ごとの検索が入力順と重複を保つことを証明。既存Aeneasカーネル再抽出一致。OSや新規Rust経路自体は抽出していない。
Rust対象383件成功、20件ignore。Clippy通過。

### 301. 先読みの費用を隣接バッチで測り、自動で切り替える

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/36cf9d2bcc69303ae2bdc35003f61e9f751a0ee9)。Claudeとの検討に基づき、`adaptive::AdaptivePrefetch` を追加。呼び出し側が初期状態、観測周期（3バッチ以上）、切り替え費用（ns/件）を指定する。周期の先頭2バッチで先読みあり・なしを試し、次の周期は順番を逆転する。先読み費用込みの1件あたり時間を共通Controllerで比較。連続2回の提案で採用し、採用後も再観測する。観測バッチも実際の要求を処理する。試行の結果を捨てて同じ要求をやり直す処理はない。既定の読み取りは変更しない。

```rust
let mut gate = AdaptivePrefetch::new(initial, period, penalty_ns_per_key).unwrap();
for keys in batches {
    let Some(n) = std::num::NonZeroUsize::new(keys.len()) else { continue };
    let start = std::time::Instant::now();
    if gate.should_hint() { session.prefetch_keys(keys, host_page_size); }
    for key in keys { let value = session.get_binary(key, host_page_size)?; }
    gate.observe(n, start.elapsed());
}
```

`cold.py RUST NATIVE OUTPUT --adaptive-prefetch`。第300節と同じWSLネイティブ領域、release、CPU 3、Random指定のmmap。5条件を正逆巡回で各20回。1周64件×32バッチ、初回と再読の計409600件を照合。各初回はオープン前の対象ファイル常駐ゼロを確認。時間はオープンと検算を除き、観測と制御を含む。自動は先読みありで開始し、費用加算0、再読時にも状態を引き継ぐ。phaseだけが周回境界を知って初回のみ先読みする参考条件。

|戦略|初回 件/秒 (最小–最大)|再読 件/秒 (最小–最大)|先読みバッチ数 初回/再読|初回 minor/major faults|
|---|---:|---:|---:|---:|
|なし|6715 (4600–9250)|1194422 (701985–1476190)|0/0|250/2205|
|常時|7769 (4085–10808)|840319 (538902–975825)|32/32|550/1900|
|4バッチ周期|8080 (4563–9811)|1113476 (933144–1238389)|24/10|473/1979|
|8バッチ周期|7790 (5861–9527)|1074079 (833150–1236823)|28/10|518/1933|
|phase|8554 (5548–9404)|1233790 (865130–1401224)|32/0|550/1900|

中央値。4バッチ周期の組内速度比は初回で先読みなしの1.20倍（16/20組で短縮）、常時の0.99倍（9/20組）。再読は常時の1.34倍（20/20組）、なしの0.89倍（5/20組）。探索には費用があり、既知の負荷では固定方式にも利点がある。全方式のread_bytes中央値は初回8.61 MiB、再読0。faultsは/proc/self/statによるプロセス単位の各周差分で制御入力には使わない。隣接バッチの負荷差は推定誤差になり得る。ホスト側常駐と物理I/Oは未測定。

![自動先読み](measurements/cold301.svg)

[CSV](measurements/cold301.csv)・[環境](measurements/cold301.csv.host.json)・[作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_prefetch.py)。遅延は64件単位。各周32標本のためp99とp999は最大値。Lean 4 SessionRead.adaptiveHintEquivalent は、固定版の検索写像が同じなら、異なる制御状態と分割であっても同じキー列から同じ順序の結果を得ることを証明。制御の最適性やRust全体との対応は証明対象外。
Rust対象384件成功、20件ignore。Clippy通過。既存Aeneasカーネル再抽出一致。

### 302. 単件同期挿入を8区間継続し、同期回数と書き込み量を分離する

[測定コード](https://github.com/YoshiakiNishimura/persist-collections/commit/bbc5bee289ad8ea0ace837ed808d4585c118354d)。Claudeと相談し第288節の試行長とRedoTreeの区間容量を独立化。WSL2 ext4、CPU 3、release、1クライアント。10万件を投入し1万件を読んだ後、未使用の奇数キー512件を1件ずつ同期確定。6構成を正逆巡回して12回ずつ、全36864応答。毎回再オープンして100512件を全照合。タイミングにはRedoTreeの最終チェックポイントを含め、再オープンを除く。512件は境界を7回またぐ比較で、長時間の定常性能は未確認。

|構成|件/秒 中央値 (最小–最大)|前半6回 / 後半6回 中央値|応答p99 ms|
|---|---:|---:|---:|
|LMDB|980 (189–1043)|1030 / 195|11.45|
|RedoTree|755 (176–939)|855 / 179|14.07|
|RocksDB|748 (171–926)|838 / 186|12.41|
|redb|592 (200–943)|772 / 202|11.07|
|COW|316 (89–453)|428 / 94|21.18|
|SQLite|263 (57–327)|315 / 63|33.38|

後半は全構成で大幅に低下。原因は未特定。各構成の全体中央値の比は不安定。同じ周で比較したRedoTreeの件/秒はLMDBの中央値0.899倍（12周とも下回る）、RocksDBの0.998倍（6勝）。p99は各構成6144応答をプールした値。

[区間別集計](measurements/segment302.phases.csv)。RedoTreeの64件上限を超える挿入84件の中央値は6.34 ms、通常6060件は1.32 ms、最終チェックポイント12回は5.59 ms。境界応答と最終処理の合計は全応答と最終処理の合計の約6.2%。境界の改善だけでは定常的な同期費用が残る。

[別実行のstrace](measurements/segment302.trace.csv)。セットアップと再オープンを除く。COWはfsync 1024回、RedoTreeはfdatasync 512回とfsync 24回、LMDBはfdatasync 512回に加えて同期書き込み用のファイルオープンを観測。対象ファイルのwrite系システムコールの戻り値合計はそれぞれ356935、189390、8450048バイト。物理SSDへの書き込み量ではない。同期回数だけで耐久性や速度差は説明できない。

![単件確定](measurements/segment302.svg)

[72試行](measurements/segment302.csv)・[全応答](measurements/segment302.puts.csv)。再現は `taskset -c 3 python3 segment.py RUST NATIVE OUT.csv --keys 512 --redo-keys 64 --blocks 2`、`python3 segment_plot.py OUT.csv`、`taskset -c 3 python3 segment_trace.py RUST NATIVE --keys 512 --redo-keys 64`。NATIVEは第288節と同じバイナリ。Rust測定例のClippy通過。今回は比較ツールだけを変更し、Rustの確定経路・Leanモデル・抽出対象に変更なし。

### 303. RedoTree のローカル同期方法を選択する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/2b677c1d1eb34587e95ad06b3d756e6db5d2d36d)。Claudeと短い書き込み、ログ末尾、チェックポイントの順序を検討した。Linuxの単一所有者向け `RedoTree::open_with_sync(dir, schema, limits, policy)` を追加。既定の `RedoSync::Data` は1フレームをwrite_allした後にsync_data、`RedoSync::FileOnWrite` はO_SYNCを指定し実フラグを確認してから使用する。後者は各writeの完了時にファイルのメタデータも含む同期を要求する。短い書き込みでは複数の同期が発生し得る。成功応答は全フレーム完了後。I/O失敗は結果不明で停止し、自動再試行しない。公開後の切り詰めと同期、起動時検査、ファイル形式、PipelinedRedoの設定は従来通り。ローカル確定のみを扱う。

第302節と同じWSL2 ext4、CPU 3、release。10万件から未使用キーを1件ずつ128件同期挿入、上限64件、最終チェックポイント込み。16組交互実行、毎回再オープンし100128件の値を照合。応答遅延は方式ごとの2048件をプール、最終処理を除く。

|方式|件/秒 中央値 (最小–最大)|応答p50 / p99 ms|最終処理中央値 ms|
|---|---:|---:|---:|
|Data|179 (139–961)|3.99 / 20.80|13.78|
|FileOnWrite|186 (166–943)|3.68 / 16.89|13.43|

FileOnWriteの組内速度比中央値は1.071倍、16組中10組で短縮。両方式とも後半に大幅な変動があり、安定した優位は未確認。既定はDataを維持する。別実行のstraceで両方式とも1394書き込み・45191バイト・6回のfsyncを観測。明示的なfdatasyncは128回から0回。O_SYNCで同期自体はwrite内に残る。

![同期方法の比較](measurements/sync303.svg)

[試行](measurements/sync303.csv)・[応答](measurements/sync303.puts.csv)・[別実行のシステムコール](measurements/sync303.trace.csv)。再現は `taskset -c 3 python3 segment.py RUST NATIVE OUT.csv --keys 128 --redo-keys 64 --blocks 8 --barriers`。segment_trace.pyにも同じキー数と --barriers を指定する。

Lean 4 の syncedPrefix と redoBarrier は、成功した同期書き込みが永続バイト列を延長するという前提で、分割書き込みの連結と既存のチェックポイント再生結果を検証した。Rustでは両方式で63・64・65・128件目の成功直後にデストラクタを経ず子プロセスを終了し、既定方式で復旧した。実電源断、OSや装置の同期実装、Rust新規経路そのものの抽出証明は含まない。
Rust対象384件成功、20件ignore。Clippy通過。既存Aeneasカーネル再抽出一致。

### 304. 独立した挿入をまとめて同期する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/75c72e436a10af553e68b28d85838a083aebf6ba)。Claudeとの検討を反映し、LinuxのRedoTreeに `put_group(Vec<(K,V)>)` を追加。呼び出し側が既に持つ独立した更新を入力順に記録し、既定のDataでは最後に1回だけsync_dataする。重複キーも順序を保つ。1区間に入らない組は事前拒否。必要な場合だけ開始前にチェックポイントを取る。既存の単件put、ログ形式、復旧方式は共通。

**組全体の原子性はない。** 途中で停止すると、組の先頭から完全なフレームまで復旧し得る。書き込み結果不明ならハンドルを停止し、全体の再試行は行わない。同期完了後だけ成功を返す。自動的な要求の取りまとめや待ち行列の時間は含まない。

WSL2 ext4、CPU 3、release、10万件の木に128件の未使用キーを挿入。上限128件、最終チェックポイント込み、1件ごとと128件一括を16組交互実行。全件を再オープン後に照合。単件同期は中央値882件/秒（723–1021）、一括は20388件/秒（6356–24989）。組内速度比中央値23.67倍、16組全てで短縮。各要求が直ちに応答を要する場合には適用できない。

![単件と一括](measurements/barrier304.svg)

次に128件×8組、上限256件で5エンジン・6構成を正逆巡回、各12試行。毎回再オープンし101024件の値を全照合。RedoTreeは最終処理込み。各エンジンの原子性、バックグラウンド処理や永続化範囲は異なる。p99は96組の応答時間の最大値。

|構成|件/秒 中央値 (最小–最大)|組のp99 ms|
|---|---:|---:|
|RocksDB|76635 (38733–87931)|6.39|
|LMDB|40686 (30199–46778)|10.42|
|COW|33726 (22508–38524)|14.39|
|RedoTree|31468 (18110–36439)|18.90|
|redb|29196 (25750–33914)|7.17|
|SQLite|21373 (17895–25029)|9.98|

![5エンジンの比較](measurements/group304.svg)

[交互比較](measurements/barrier304.csv)・[試行](measurements/group304.csv)・[組別応答](measurements/group304.puts.csv)・[区間別集計](measurements/group304.phases.csv)。RedoTreeの境界応答と最終処理は合計時間の約80%。通常組の中央値1.31 msに対し境界組は6.63 ms。単件時の第302節と異なり、まとめて同期するとチェックポイントの寄与が大きい。再現は `redo_barrier_pairs.py RUST OUT.csv` と `segment.py RUST NATIVE OUT.csv --keys 1024 --redo-keys 256 --width 128 --blocks 2`。

Rustで単件列とのバイト一致、重複キー、各バイトで末尾を切った復旧、上限超過の事前拒否、両同期方式の区間切り替えを検査。対象386件成功、20件ignore、Clippy通過。Lean 4 の redoGroupPrefix は復号済みの任意の先頭部分が、区間公開と退役の順序条件下で順次適用と一致することを証明。物理破損全般や新規Rust経路自体の同値性までは含まない。既存Aeneasカーネル再抽出一致。

### 305. グループ同期中に直前の区間を並行公開する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/be7fca9c5c9873f17a421167a8b225ca1d0aaf21)。第304節で時間の約80%を占めた境界応答と最終処理を調べた。Claudeとの検討に基づき、PipelinedRedoにも `put_group` を追加。既定のRedoTreeとサイズ検査・フレーム構築・追記を共通化。新しい組が収まらない場合、切り替え後の先頭位置からオフセットを計算し、切り替え前に全件を検査する。前区間の公開は最大1件。次の切り替えで必要なら完了を待つ。新しい組の成功応答は現行ログの同期を保証し、前区間の公開完了や遠隔複製は保証しない。ワーカーのエラーは切り替え時か明示的なcheckpointで確認する。組全体は非原子的で、障害時に完全な先頭部分まで復旧し得る。

WSL2 ext4、release、CPU 2,3、送信元1本。10万件から128件×8組の独立した挿入を同期。上限256キー・64 KiB、最終checkpoint込み。各24試行、順逆巡回。再オープン後に毎回101024件を全照合。応答p99は各方式192組をプールし、最終処理は含めない。

|方式|件/秒 中央値 (最小–最大)|組のp99 ms|境界組 中央値 ms|最終処理 中央値 ms|
|---|---:|---:|---:|---:|
|直列|30910 (11972–38096)|17.44|6.90|5.76|
|並行公開|34186 (9470–37554)|16.81|5.33|8.27|
|並行公開＋次区間の事前準備|32472 (18892–36926)|8.62|5.06|9.58|

並行公開は直列より24組中17組、事前準備ありは19組で短縮した。境界応答を短縮できても、最終処理でワーカーを待つ時間が増える。p99は少数の遅い試行に敏感で、既定方式を変える判断には使っていない。

![グループ同期の並行公開](measurements/pipe305.svg)

[試行](measurements/pipe305.csv)・[応答](measurements/pipe305.puts.csv)・[区間別](measurements/pipe305.phases.csv)。再現は `taskset -c 2,3 python3 segment.py RUST NATIVE OUT.csv --keys 1024 --redo-keys 256 --width 128 --blocks 8 --pipeline`。全条件でRustバイナリを使用。

Lean 4 pipelineGroupPrefix は、旧区間の公開後に削除し、削除後に予備を作る前提で、新しい組の復号済み先頭部分と後続更新が入力順の適用結果に一致することを示す。Rustで重複、上限超過、区間内追記、異なる区間にまたがる同じキー、成功直後のプロセス終了、2回の再起動を検査。実電源断やワーカースケジューリング、Rust全体の同値性は証明していない。
Rust対象387件成功、20件ignore。Clippy通過。既存Aeneasカーネル再抽出一致。

### 306. チェックポイント間隔と再起動の費用を比較する

[測定コード](https://github.com/YoshiakiNishimura/persist-collections/commit/e8cf9220f8b6cd71b70cad85a544f7ba7a85b296)。Claudeとの検討から、1回の同期にまとめる件数を128件に固定し、RedoTreeの保留上限だけを1・2・4・8組に変更。全構成で各組の応答前にローカル同期。RedoTreeは独立した更新の組であり、組全体の原子性はない。既定値は変更しない。

WSL2 ext4、CPU 3、release、1クライアント。10万件に1024件挿入、RedoTreeの最終処理込み。第304節の5エンジンを9構成で正逆巡回、各18試行、計162回。毎回再オープン後に101024件の値を照合。p99は144組の応答をプールし、最終処理は含めない。各エンジンの内部同期・回収・原子性は異なる。

|構成|件/秒 中央値 (最小–最大)|組のp99 ms|
|---|---:|---:|
|RocksDB|78358 (41365–91948)|7.10|
|RedoTree 1024|55002 (32090–64059)|1.97|
|RedoTree 512|44460 (34091–46654)|8.64|
|LMDB|41933 (33390–45777)|5.36|
|COW|34478 (20860–42937)|6.53|
|redb|31105 (16523–34432)|8.76|
|RedoTree 256|30816 (24611–38025)|9.46|
|SQLite|22124 (17858–24967)|9.17|
|RedoTree 128|20474 (10765–24840)|18.57|

1024上限は256上限より18組全てで速く、組内速度比中央値1.79倍。LMDB比1.30倍、RocksDB比0.74倍。1024上限では全チェックポイント費用が最後に移り、応答p99だけでは判断できない。

![5エンジンと再起動](measurements/sweep306.svg)

別実行で8192件・64組まで継続し、全件照合。さらに別の試行で1024件の応答直後、最終処理の前にプロセスを終了し、別プロセスで同じ版を復旧。いずれも各16回、正逆巡回。再起動はプロセス起動後のopen時間でOSキャッシュを保持。直後に既存・新規キー交互の2048件を検索し、元の10万件も確認した。実電源断やSSDコールド起動は未測定。

|保留上限|8192件の件/秒 中央値 (最小–最大)|組のp99 ms|別試行の再生バイト|open中央値 ms|復旧後get p50 / p99 µs|
|---:|---:|---:|---:|---:|---:|
|128|19563 (12521–23702)|17.56|5532|1.646|0.55 / 3.69|
|256|29654 (20388–33164)|14.62|11068|2.385|0.75 / 3.75|
|512|41682 (29406–48404)|12.55|22136|1.605|0.50 / 2.38|
|1024|54212 (46237–59633)|11.89|44268|1.926|0.14 / 2.38|

保留量を増やすと再生バイト数とメモリ上の保留キーが増える。open時間は単調に増えず、復旧の上限保証は推定できない。検索対象が保留中のキーを含む割合も変わる。長期運用や大きい値には別の検証が必要。

![連続64組](measurements/cycles306.svg)

[5エンジン](measurements/sweep306.csv)・[応答](measurements/sweep306.puts.csv)・[連続試行](measurements/cycles306.csv)・[再起動](measurements/replay306.csv)。再現は `segment.py RUST NATIVE OUT.csv --keys 1024 --width 128 --blocks 2 --sweep`、`redo_replay.py REPLAY RESTART.csv` と `redo_replay.py REPLAY CYCLES.csv --cycles`。描画は `plot_checkpoint.py OUT.csv RESTART.csv` と `plot_redo_cycles.py CYCLES.csv`。再起動測定例のClippyと既存RedoTreeテスト6件通過。測定のみで、ライブラリ・Leanモデル・Aeneas抽出対象に変更なし。

### 307. COWの連続ページを書き込み前にまとめる

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/0f65c7541289fef2604cc66c0fbb487613beddc3)。Claudeと検討し、ソート済みの更新列を各葉へ一度だけ振り分ける既存の経路を調査した。第306節の1024件上限で、更新と最終処理中に5777回のwrite系呼び出しを観測。既存の一括構築用バッファを流用し、`WriteBatch::commit_buffered(bytes)` と `RedoTree::with_checkpoint_buffer(bytes)` を追加した。bytes は NonZeroUsize。既定は従来通り。旧版のリンクだけを読む処理に限定し、書き込み先の連続するレコードを指定した符号化バイト数までまとめる。隙間を含めて上限を超える単独レコードは直接書く。保留量の上限はヒープ全体の上限ではない。履歴の確定前にバッファを空にし、ページ同期とルート公開の順序を維持。

WSL2 ext4、CPU 3、release。10万件から128件×8組の新規挿入。各上限で直接とバッファ利用を24組ずつ交互に実行。既存の一括構築と同じ64 KiBを比較用に選択。ハードウェアの固定要件ではない。最終処理込み、再オープン後に毎回101024件を照合。応答p99は各条件192組をプール、最後のチェックポイントは別計上。

|保留キー上限|出力|件/秒 中央値 (最小–最大)|応答p99 ms|最終処理中央値 ms|
|---|---|---:|---:|---:|
|256|直接|30096 (15310–37752)|17.54|5.66|
|256|まとめる|34541 (17163–40152)|17.93|5.22|
|1024|直接|54493 (17882–63696)|9.01|8.45|
|1024|まとめる|62593 (28475–75356)|6.23|6.00|

256上限で21/24組、1024上限で19/24組の時間が短縮。組内速度比中央値は1.13倍と1.15倍。256上限の応答p99は改善しなかった。[別実行のstrace](measurements/buf307.trace.csv)では1024上限でwrite系呼び出しが5777回から14回へ減少。どちらも書き込み232339バイト、fsync 3回、fdatasync 8回。物理SSDへの転送回数や寿命は未測定。

![256キー](measurements/buf307-256.svg)
![1024キー](measurements/buf307-1024.svg)

[上限256の試行](measurements/buf307-256.csv)・[上限256の応答](measurements/buf307-256.puts.csv)・[上限1024の試行](measurements/buf307-1024.csv)・[上限1024の応答](measurements/buf307-1024.puts.csv)。再現は `segment.py RUST NATIVE OUT.csv --keys 1024 --redo-keys CAP --width 128 --blocks 12 --checkpoint-buffer 65536`。segment_trace.py では --width と --blocks を省略。

Lean 4 stagedBytes と stageBound は、整列用の隙間を含む各レコードを入力とし、途中の排出や大きいレコードの直接書き込みを含む成功時のバイト列一致と保留量の上限を検証。Rustでは1〜65536バイトの5設定で、挿入・削除・更新後のページファイルを直接書き込みと全バイト比較し、旧版の読み取りと履歴による競合検出を検査した。OSの障害挙動や新しいRust経路全体の同値性までは証明していない。
Rust対象388件成功、20件ignore。Clippy通過。既存Aeneasカーネル再抽出一致。

### 308. チェックポイントで同じファイルを位置指定で読む

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/8be1b5c15ab0ff85a478a83a557af2188580deb8)。Claudeとの検討から、古い木をたどる際のページごとのファイル記述子複製を調査。Unixのバッファ付き構築では開いているFileを借用し、点検索と共通の位置指定読み取りで旧版だけを読む。ファイルの現在位置に依存せず、末尾に未公開の出力があっても確定済みの長さで打ち切る。短いヘッダーも同じ位置指定経路で補う。新しく書いたページを読み返す非バッファ経路は従来通り。

第307節の1024キー上限、出力バッファ64 KiB、128件×8組。WSL2 ext4、CPU 3、release。第307節のバイナリと変更後を32組交互に実行。各回10万件から開始し、最終処理を含めた後に再オープンして101024件の値を照合。各組でpages.0の全バイト一致も確認。

|方式|件/秒 中央値|最終処理 ms 中央値 (最小–最大)|全体 ms 中央値 (最小–最大)|組応答p99 ms|
|---|---:|---:|---:|---:|
|複製とseek|59680|6.40 (5.01–19.00)|17.16 (13.53–40.65)|7.63|
|位置指定|63394|5.58 (4.45–13.26)|16.15 (12.56–46.73)|4.45|

最終処理は26/32組で短縮し、組内速度比中央値1.12倍。全体は25/32組で1.06倍。応答p99は各256組の集計であり、変更箇所は最後の応答後なのでp99差を改善効果に含めない。

![最終処理](measurements/read308.svg)

[別実行のstrace](measurements/read308.trace.csv)。対象ファイルのfcntlは1443→0、lseekは1450→7、read＋pread64は2890→1447。writeは14回、fsyncは3回、fdatasyncは8回で同じ。点検索で使う既存の512バイト窓を流用したため、読み取り呼び出しの返却バイト合計は157400→737376に増えた。実SSDの読み取り量とは異なる。OSキャッシュが冷えた状態で同じ効果が出るかは未確認。

[全試行](measurements/read308.csv)・[実行](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/checkpoint_pairs.py)・[追跡](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/checkpoint_reads.py)。実行引数は旧・新のfiveバイナリ、比較時のみ出力CSVを追加。Lean 4 SessionRead.checkpointPositioned と checkpointSuffix は公開長に制限した読み取りの値と不足部分の連結を検証。Rustでは境界長・長い値・公開長不足・読み取り前後のカーソル位置を検査。OSの実装や新しいRust経路そのものの抽出証明は含まない。
Rust対象389件成功、20件ignore。Clippy通過。既存Aeneasカーネル再抽出一致。

### 309. 128件同期の直後に読み取る混合負荷

[測定コード](https://github.com/YoshiakiNishimura/persist-collections/commit/dd22cffccfeffbde1ad2a860bad5866dbfab7456)。Claudeとの検討を踏まえ、第308節の位置指定読み取りを含むバッファ付きチェックポイントと直接出力を5エンジンで比較。WSL2 ext4、CPU 3、release、1クライアント。10万件を投入し1万件を読んでから、128件挿入と同期を8組実行。各組の直後に新しい読み取りビューを開き、新規キーを全件照合。9読では各新規キーに対して既存キー8件も同じ順序で照合した。各構成14回、正逆巡回で全196試行。毎回再オープン後に101024件を検証した。

指標は読み取りを含む全体時間あたりの挿入件数。ビュー取得、値照合、RedoTreeの最終処理を含み、再オープンは除く。読み取りp99は各112組の応答時間で単件値ではない。RedoTreeは1024キー上限、バッファ利用時は64 KiB。全挿入が最後まで保留マップ内にあるため、新規キーだけを読む負荷で有利。組全体の原子性はなく、他エンジンとの内部同期・整合性条件は一律ではない。

|構成|1読 件/秒 中央値 (最小–最大)|9読 件/秒 中央値 (最小–最大)|読み取り組p99 ms 1読 / 9読|
|---|---:|---:|---:|
|Redoバッファ|68646 (50169–76393)|46035 (30079–50489)|0.093 / 1.447|
|Redo直接|55753 (40893–68052)|40282 (34364–43789)|0.085 / 1.428|
|RocksDB|70926 (41669–82924)|35812 (27345–40203)|0.353 / 2.667|
|LMDB|41613 (28190–47741)|35855 (31159–40847)|0.118 / 0.736|
|COW|33397 (21271–36671)|28128 (17155–31336)|0.470 / 1.788|
|redb|30533 (17800–32914)|27887 (20127–29824)|0.188 / 1.072|
|SQLite|21081 (11886–25181)|20067 (15629–22034)|0.432 / 0.994|

Redoバッファの直接出力に対する組内速度比中央値は1読で1.21倍、9読で1.12倍。差は主に最終処理。9読の読み取り合計中央値はRedoバッファ6.48 ms、LMDB 3.84 msで、既存キー検索に改善余地がある。異なる区間にまたがる読み取りや同時更新は含まない。

![混合負荷](measurements/mixed309.svg)

[CSV](measurements/mixed309.csv)・[測定](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/mixed_groups.py)・[集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_mixed_groups.py)。再現は `taskset -c 3 python3 mixed_groups.py RUST NATIVE OUT.csv`。今回ライブラリとLean・抽出対象は変更なし。

並行テストで再オープンがWouldBlockになる事象を確認。従来のRedoテスト6件は単一スレッドで15回中0回、6スレッドで15回中4回の試行が失敗。プロセス生成時の一時的なロック継承を疑い、子プロセス終了テストを独立したテストバイナリに隔離した。修正後に6スレッドで関連テストを30回反復して全成功。原因の断定はしていない。ライブラリの排他制御や再試行条件は変更していない。durable_sessionsとredo_exitで110件成功、4件ignore、Clippy通過。

### 310. RedoTreeの確定済みの木を読み取りグループ間で再利用する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/a966de3531cc5ec83abfe793c6608e01716b5b30)。第309節で残った既存キーの探索費用をClaudeと検討。通常のlookupに加え、`lookup_reused(policy)` は保留マップで見つからなかった時点で初めて固定版を開く。その版とページキャッシュは次の読み取りにも使える。常に最新の保留値を優先する。基底の木の更新前、方針変更時、世代不一致時に解放し、明示的な `release_lookup()` と `retained_stats()` も提供する。読み取り中は所有者を可変借用する。既定のlookupは従来通り。

第309節と同じWSL2 ext4、CPU 3、release、1クライアント。128件の同期挿入を8組、10万件から開始。各組直後に全新規キーを確認し、9読では新規1件あたり既存キー8件も検索する。8構成各16回、正逆巡回で計256試行。再オープン後101024件を全照合。再利用はウォームアップの1万件読み取りから有効。分岐キャッシュ上限4096ページ・4 MiB。保留上限1024キーで、全新規キーが最終処理まで保留マップに残る。Redoの組は非原子的。挿入件数/秒は読み取りと最終処理を含む。読み取りp99は各128組の値。

|構成|1読 件/秒 中央値 (最小–最大)|9読 件/秒 中央値 (最小–最大)|9読の検索合計中央値 ms|9読の組p99 ms|
|---|---:|---:|---:|---:|
|Redoバッファ＋再利用|66178 (51538–72308)|49811 (42594–56924)|5.01|1.14|
|Redoバッファ|66381 (41056–81601)|45929 (40589–55821)|6.35|1.42|
|Redo直接|55842 (47445–63796)|40090 (21257–44944)|6.94|1.56|
|RocksDB|66212 (49851–81439)|36215 (26253–39307)|14.67|2.69|
|LMDB|40444 (25039–47740)|35399 (22343–44084)|3.89|1.28|
|redb|31110 (15592–35431)|28075 (19045–31528)|4.37|1.13|
|COW|34524 (26821–38111)|27289 (16668–31430)|9.21|1.79|
|SQLite|21201 (14432–24160)|19682 (8938–21872)|4.87|1.14|

9読では再利用によって16組中12組で全体が短縮（組内速度比中央値1.07倍）。1読では8組のみで全体の改善は確認できない。9読の読み取り単独ではLMDBの方が短い。[別実行のstrace](measurements/mixed310.trace.csv)では9読の更新開始から最終処理までのpages.0のopenatは10→2、pread64は12988→9636。同期回数は同じ。ウォームアップを含む全期間の呼び出し数ではない。

![読み取り再利用](measurements/mixed310.svg)

[全試行](measurements/mixed310.csv)・[比較](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/mixed_groups.py)・[追跡](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/mixed_trace.py)。再現は `taskset -c 3 python3 mixed_groups.py RUST NATIVE OUT.csv --retain`。Lean 4 Retained.trace は保持・解放・追記・チェックポイントを任意回組み合わせた後、保留優先の検索結果と逐次更新結果が一致することを検証。固定版が正しい写像を返す前提で、ファイルロックやRust全体の同値性は対象外。Rustでは各更新後に新規セッションと比較し、存在しなかったキーの挿入、上書き、発行、ポリシー変更も検査。
Rust対象390件成功、20件ignore。Clippy通過。既存Aeneasカーネル再抽出一致。

### 311. Redo の確定済みファイルを読み取り専用でマップする

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/f45e3720adcc0c38bab3503d604b79ab76656dc3)。Linux の RedoTree に mmap 機能限定の unsafe map_lookup を追加。Claude と検討した借用制約により検索中の公開を禁止した。ログを優先して所有値を返し、公開前にマップを解放する。再設定までは位置指定読み取りに戻る。外部からの変更・切り詰めを防げる場合に限る。マップの読み取り障害でプロセスが終了し得る。

WSL2 の Linux ファイルシステム、release、CPU 3、単一クライアント。10万件で1万回の予熱後、128件ずつ8組を同期、各組の直後に新規キーと指定数の既存キーを照合。最終チェックポイント込み。初期ロード・マップ・予熱・再起動後の全101,024件照合は計時外。9構成を順序交替で各18回、計324試行。Redo の組は一括原子性を保証しない。

|更新あたりの読み取り|方式|更新/秒 最小・中央値・最大|全検索時間中央値 ms|組ごとの検索 p99 ms|
|---|---|---:|---:|---:|
|新規1|位置指定|59,069 / 67,984 / 78,084|0.066|0.017|
|新規1|mmap|28,682 / 69,122 / 83,515|0.060|0.014|
|新規1＋既存8|位置指定|40,284 / 49,970 / 59,204|5.036|1.206|
|新規1＋既存8|mmap|42,267 / 56,360 / 70,024|2.549|0.626|

既存キーも読む場合は18回中16回で改善。別計測でページの pread が9,636回から1,444回に減り、fsync 3回・fdatasync 8回は同数。新規のみはログで完結し差は小さい。常駐可能なデータでの結果で、SSD の実読み出し回数や大容量時の速度は推定できない。

Lean 4 の Retained.independent は同じ更新列で保持・解放・チェックポイントの挿入位置によらず検索値が一致することを証明。SessionRead.mappedPinned も再検証。Aeneas 再抽出は既存カーネルの一致を確認し、OS のマップや新規 unsafe 本体は対象外。Rust 391件成功、20件除外、借用違反のコンパイル失敗テストも成功。

![5エンジンと読み取り戦略](measurements/mixed311.svg)

[全試行](measurements/mixed311.csv)・[システムコール](measurements/mixed311.trace.csv)

### 312. 同期カウンター更新の競合と並行度

[比較実装](https://github.com/YoshiakiNishimura/persist-collections/commit/e41bfee)・[384試行](measurements/count312.csv)。Claude と検討した固定仕事量で、WSL2 の Linux 領域、CPU 0–7、release、各条件8回。第275節のバイナリを更新し、scale_counts.py に Rust 実行ファイル、C++ 実行ファイル、CSV 出力先の順で渡す。各回は別の DB を作り、全員で合計256回の読み取り・加算・同期確定を行う。全クライアントが同じキーを更新する hot と各自の専用キーを更新する split を比較し、再オープン後に全キーを照合した。1人では双方が同じ処理。各回でエンジン順を巡回し、並行度と負荷順を反転した。

数値は成功更新/秒の中央値。末尾2列は8人 hot の各試行内 p99 の中央値と、256更新あたりのアプリ側再試行数の中央値。待機・バックオフを含む。内部のロック待ちは再試行に数えない。

|方式|hot 1人|4人|8人|split 1人|4人|8人|p99 ms|再試行|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|COW refresh|123|126|126|124|128|126|379.4|551.0|
|COW 最新版取得|124|125|126|129|128|127|347.6|487.5|
|変更履歴|53|53|52|54|52|54|795.2|640.5|
|COW グループ|125|420|1005|127|413|855|19.7|0.0|
|SQLite DELETE|64|62|59|64|63|63|2718.5|0.0|
|redb|355|381|374|371|367|374|342.7|0.0|
|RocksDB 楽観制御|191|187|186|189|508|830|812.7|378.5|
|LMDB|195|199|196|194|205|205|638.0|0.0|

![更新速度と最小最大](measurements/count312.svg)

COW 最新版取得ではスナップショット取得と固定を一度のロックで行う。変更履歴もこの取得方式を使う。COW グループは単一の書き手がキュー順に加算し、最大16要求で同期を共有する。汎用 MVCC と異なり、中間値ごとに独立した版は公開しない。比較対象もロック・同期の実装は異なる。

キーは最大8個で、専用キーも同じ小さな木を共有する。ページが分離した場合や大容量データへの外挿はできない。試行中に複数エンジンの同期遅延が大きく変動したため、図には全試行の最小・最大を併記した。

8人の専用キーでは COW 最新版取得の再試行中央値は0回でも127更新/秒で、1人の129更新/秒から伸びなかった。グループ化すると256更新の公開回数は中央値36回、855更新/秒。競合の削減だけでは足りず、公開と同期をまとめる効果が大きい。次は同じ加算を Redo で処理し、チェックポイントを含めて比較する。

### 313. Redo の読み取り・変換・グループ確定

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/0965ef351f31d52b1bcab14f51ad2a80c82c8882)。Linux の RedoUpdates は単一の書き手が純粋な変換を受信順に適用する。Claude のレビューを受け、同じキーの中間値も全件を順に記録し、検索用の索引だけが最新位置を持つようにした。同期後に各結果を返す。複製の応答や自動再試行は含まない。失敗時は処理を停止し、書き込みを試みた組は結果不明、未投入分は BrokenPipe とする。グループは原子的ではなく、障害時には先頭からの一部だけが復旧する場合がある。

第312節の256加算を CPU 0–7 で各8組、順序交替で実測した。両方式とも最大16要求、追加待機なし、ページキャッシュ無効。Redo のログ上限は回転を発生させる試験条件として4 KiB。最終チェックポイントを含めた更新/秒、リクエスト p99、同期グループあたり件数は各試行の中央値。倍率は同じ回の速度比の中央値で、各方式の中央値の比とは異なる。

|キーと人数|COW 更新/秒|Redo 更新/秒|倍率|Redo 勝数|p99 ms COW → Redo|件数 COW → Redo|
|---|---:|---:|---:|---:|---:|---:|
|共有 1|588|806|1.48|8/8|6.68 → 3.91|1 → 1|
|共有 4|1,896|1,943|1.08|7/8|4.46 → 6.98|3.39 → 2.63|
|共有 8|3,592|3,644|1.17|6/8|4.45 → 5.93|6.92 → 6.10|
|専用 1|588|856|1.46|8/8|3.66 → 3.68|1 → 1|
|専用 4|1,965|2,142|1.08|6/8|4.13 → 8.77|3.39 → 2.75|
|専用 8|4,105|4,029|1.06|6/8|3.88 → 5.88|7.21 → 6.17|

![同じ回の速度比](measurements/count313.svg)

[全96試行](measurements/count313.csv)。別計測した共有8人の同期呼び出しは初期化と再オープンも含めて [COW 70回](measurements/count313.cow-group.txt)、[Redo 52回](measurements/count313.redo-group.txt)。追跡自体がキューのまとまり方を変え得る。共有8人の更新/秒は COW 714–4,622、Redo 861–5,203 と振れが大きい。再オープンは計時を分け、同条件で中央値0.039 → 1.349 ms。全回で再オープン後の値を照合した。4・8人では p99 が悪化しており、一律に切り替える根拠はない。

Lean 4 の redoUpdatesPrefix は完全なフレームの先頭部分を再生する前提で、途中のチェックポイントを含めて直列実行の対応する先頭部分と値・計算結果が一致することを示す。応答の配信や OS 自体は証明対象外。Rust 394件成功・20件除外。重複キー、回転、容量超過、/dev/full による書き込み失敗を確認した。既存カーネルの Aeneas 再抽出も一致。新規チャネル本体は直接抽出していない。

### 314. Redo の更新とチェックポイントの並行実行

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/072c51097cfa1a219013aac7a523b82da6fd219e)。Claude と検討した非公開の共通インターフェースで更新ロジックを共有し、RedoUpdateInbox に serve_pipelined を追加した。更新中のキー、現行ログ、確定処理中の旧ログ、固定した木の順に値を探す。応答は現行ログのローカル同期後。旧ログの公開と削除、次の空ログの準備は並行する。終了時には checkpoint で公開エラーも確認する。

第313節と同じ WSL2 Linux、release、CPU 0–7、256加算、4 KiB 上限、最大16要求、追加待機なし。compare313.py の末尾に pipeline-group を指定し、通常の Redo と事前準備ありの並行版を各条件8組、順序交替で実測した。全96試行で再オープン後の値を照合。速度は最終チェックポイント込み、p99 は各試行の応答時間から算出。矢印は通常版から並行版への中央値の変化。

|キーと人数|更新/秒|p99 ms|同じ回の p99 比の中央値|p99 改善回数|
|---|---:|---:|---:|---:|
|共有 1|804 → 845|4.26 → 2.43|0.90|5/8|
|共有 4|2,060 → 2,125|5.64 → 7.20|0.81|5/8|
|共有 8|4,202 → 4,093|5.89 → 4.31|0.71|8/8|
|専用 1|901 → 801|3.23 → 2.77|1.09|4/8|
|専用 4|2,162 → 2,111|5.38 → 4.10|0.81|6/8|
|専用 8|4,397 → 4,623|5.59 → 3.95|0.71|7/8|

![対応する試行の更新速度比](measurements/count314.svg)

[生データ](measurements/count314.csv)。共有8人の p99 比は0.62–0.90、専用8人は0.50–2.06。共有8人の最終チェックポイントは3.41 → 3.68 ms、別計測した再オープンは1.13 → 3.48 ms。短時間の試験で並行版の速度向上は一貫せず、既定は変更しない。4人のように個別の中央値と対応する比が異なる場合もある。

Lean 4 の pipelineUpdatesPrefix は旧ログの公開・削除・次ログ準備の順序を仮定し、完全なフレームの先頭部分から復元した状態と計算結果が直列実行に一致することを示す。Rust 395件成功、20件除外。回転をまたぐ旧ログと現行ログの優先順、再オープンも検査。Aeneas 再抽出は既存カーネルの一致を確認した。新しい非公開インターフェースやスレッド自体の直接検証は含まない。

### 315. メモリ上限64 MiBでの5エンジン比較

[比較実装](https://github.com/YoshiakiNishimura/persist-collections/commit/c0624b0)・[全36試行、72区間](measurements/pressure315.csv)。Claude と検討し、各読み取りプロセスを個別の Linux ユーザーサービスに分離した。WSL2 6.18.58.1、ext4、OS ページ4 KiB、CPU 3、release。pressure.py に Rust と C++ の cold 実行ファイル、CSV 出力先、64、32768、3 を順に渡す。TMPDIR は Linux 側の ext4。セットアップは上限外で、試行ごとに専用 DB のみキャッシュを解放し、開始直前の常駐ページ数が0であることを確認した。全試行で memory.max に達し、スワップと OOM kill は0。CSV の peak_bytes 以降はサービス単位で両区間に同じ値を記録している。

262,144件 × 1 KiB の値を格納し、同じ擬似乱数列で32,768件ずつ連続2周、全件の値を照合。6通りの実行順を巡回した。PC は同じファイルでページ境界に葉を配置し、分岐キャッシュ上限4 MiB、ランダム読み取り指定。LMDB は先読み無効。エンジン内部のキャッシュ方式・物理ファイルサイズは異なる。速度は取得時間の合計から算出し、オープンと値の照合を除外した。表は各6試行の中央値。

|方式|検索/秒 初回 → 2周目|p99 µs 初回 → 2周目|読み込み MiB 初回 → 2周目|
|---|---:|---:|---:|
|PC pread|9,645 → 11,257|286 → 280|111.9 → 87.9|
|PC mmap|9,443 → 9,495|282 → 320|112.7 → 108.0|
|LMDB|9,110 → 9,579|311 → 288|114.2 → 109.7|
|redb|8,732 → 11,230|319 → 260|123.6 → 98.7|
|SQLite|8,751 → 10,996|315 → 285|125.0 → 99.8|
|RocksDB|8,152 → 8,592|294 → 278|210.1 → 194.5|

![メモリ上限制約下の検索速度・最小最大・読み込み量](measurements/pressure315.svg)

2周目の PC pread は mmap より検索速度が約19%高く、読み込み量は約19%少なかった。redb との差は試行の振れに比べて小さい。読み込み量は Linux のプロセス別 read_bytes であり、ホスト SSD への実アクセスや購入すべき RAM 容量はこの値だけでは決められない。今回の変更は計測コードに限定した。Rust 395件成功、20件除外。既存の Lean 4 検索証明と Aeneas カーネル再抽出の一致を確認した。

### 316. 繰り返し読むキーがメモリに収まるときの変化

[計測コード](https://github.com/YoshiakiNishimura/persist-collections/commit/90ae980)・[全72試行、144区間](measurements/pressure316.csv)。第315節で初回に読み込んだ約112 MiBを目安に、その0.5、0.75、1、1.25、1.5、2倍をサービスのメモリ上限に設定した。これは実験点を選ぶ基準で、必要なRAMの理論値ではない。Claude と検討し、容量順を巡回しながら pread と mmap の順を交替した。第315節の pressure.py の容量引数を 56,84,112,140,168,224 に変更し、CPU 3 で同じ release バイナリを使用した。

256 MiB の値を持つ同一ファイルから、32,768件（異なるキーは30,753件）を同じ順序で2回取得して照合した。各試行の開始直前に対象ファイルの常駐ページが0であることを確認した。表は2周目の各6試行の中央値。左右の順は pread / mmap。

|上限 MiB|検索/秒|p99 µs|Linux 読み込み MiB|
|---:|---:|---:|---:|
|56|12,067 / 9,020|234 / 314|91.15 / 109.31|
|84|10,871 / 10,099|301 / 266|87.82 / 107.34|
|112|668,511 / 998,752|3.46 / 2.02|0 / 0.072|
|140|634,047 / 1,303,613|3.89 / 1.63|0 / 0|
|168|662,160 / 1,360,557|3.43 / 1.62|0 / 0|
|224|675,688 / 1,310,855|3.51 / 1.61|0 / 0|

![容量別の速度・p99・読み込み量。縦棒は最小から最大](measurements/pressure316.svg)

84から112 MiBの間で2周目の読み込みが急減し、速度の優劣も入れ替わった。112 MiBで読み込みが0だったのは pread で6回、mmap で3回。140 MiB以上では両方式の全試行で0だった。メモリ上限にはカーネルのファイルキャッシュや実行プロセスも含む。SSDへの物理アクセスは測っていない。

この結果から判断できるのは、このマシンで同じキー列を再利用する場合の傾向に限られる。DB全体を保持する容量、毎回異なるキーを読む場合の性能、DDR世代別の速度は別途評価が必要。測定用の変更のみで、Rust 395件成功・20件除外、既存のLean 4証明とAeneasカーネルの再抽出を確認した。

### 317. 次の検索でキーが変わる場合のメモリ容量比較

[計測コード](https://github.com/YoshiakiNishimura/persist-collections/commit/307ffb5)・[全72試行、144区間](measurements/pressure317.csv)。第316節の引数に --fresh を追加した。Claude の提案を受け、2周目の乱数シードを試行ごとに変更し、同じ回の容量・方式間では同じキー列を使った。1周目は第316節と同じ。各周32,768件を全件照合し、2周間で共通の異なるキーは3,496～3,692個だった。これはキーの数で、同じ葉にある別キーは含まない。各上限で方式順を交替した。表は2周目の各6試行の中央値で、左右は pread / mmap。

|上限 MiB|検索/秒|p99 µs|Linux 読み込み MiB|
|---:|---:|---:|---:|
|56|7,003 / 6,744|360 / 411|108.7 / 110.1|
|84|7,909 / 8,152|329 / 305|98.2 / 99.2|
|112|8,357 / 8,598|372 / 327|87.9 / 88.8|
|140|9,965 / 9,754|314 / 316|79.2 / 80.1|
|168|10,706 / 10,789|281 / 271|74.3 / 75.1|
|224|10,421 / 10,817|321 / 300|73.5 / 73.5|

![キー列を変更した2周目の中央値と最小・最大](measurements/pressure317.svg)

140 MiB 上限の mmap は同じキー列の再読で約130万件/秒だったが、キー列を変えると約9,800件/秒で、80.1 MiB の読み込みが残った。別の測定時刻なので差の全てをキー列だけには帰属できない。今回は224 MiBでも両方式で約73.5 MiB の読み込みが発生し、168 MiB から増やしても速度の差は試行間の振れに比べて小さかった。2周だけの実験で長時間運転時の定常性能は判断できない。

機材選定では、同じキーの繰り返し率を実負荷に合わせる必要がある。今回の数値は WSL2 の Linux プロセスで観測したもので、新しいマシンの RAM や SSD の購入仕様を直接示さない。次は待ち時間を減らすため、複数のキーが事前に分かる場合の読み取りを測る。

### 318. キーの入力順を保った一括検索と先読み

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/e8addb7a65e036be97643e4d04c6f3de59729b4d)。Linux + Postcard の ReadSession に get_binary_batch を追加した。BinaryBatch::Direct は順番に読み、Ahead は最初の区間と次の区間のページを先に要求する。Adaptive は既存の AdaptivePrefetch に成功した空でないバッチの時間を渡し、先読みを切り替える。Claude のレビューを受け、先読み要求だけをページ順に整列して重複を省いた。取得は同じ固定版で元のキー順に行い、重複と欠損を保持する。先読みの失敗は無視し、本読みのエラーは返す。各区間の要求数はキー数とバイト予算の両方で制限する。OSの実際のキャッシュ容量や出力ベクトルはこの制限の対象外。

第317節の Linux ext4、CPU 3、release、256 MiB の値、64 MiB のサービス上限。pressure.py に cold の両実行ファイル、出力CSV、64 32768 3 --batch 64 32 8 を渡した。1周512バッチ、各64キー、先読み1区間32キー、最大32 OSページ。適応型は8バッチごとに2バッチを比較に使う。3方式の全順列で計18試行。2周目は回ごとにシードを変更し、同じ回は同じキー列で全値を照合した。以下は6試行の中央値。p99は64キー全体の時間。

|区間|方式|検索/秒|バッチ p50 / p99 ms|Linux 読み込み MiB|同じ回の通常比|
|---|---|---:|---:|---:|---:|
|初回|通常|8,892|6.83 / 15.66|111.9|1.00|
|初回|先読み|18,563|2.93 / 10.03|111.9|2.17|
|初回|適応型|14,973|3.31 / 12.69|111.9|1.75|
|キー変更|通常|9,872|6.13 / 16.03|105.8|1.00|
|キー変更|先読み|22,643|2.67 / 5.52|105.9|2.19|
|キー変更|適応型|18,813|2.80 / 8.93|105.8|1.98|

![一括検索の中央値と最小最大](measurements/pressure318.svg)

[全試行](measurements/pressure318.csv)。キー変更時の先読みは全6組で通常より高速だった。読み込み量の差は小さく、複数の読み込みを重ねられる場合の改善と考えられる。事前にキーをまとめられる条件の数値で、単件検索のレイテンシーには適用できない。

Lean 4 の aheadBatch は同一版の検索関数と任意の先読み状態遷移を分け、正の区間幅なら入力順の検索結果に一致することを示す。OSの挙動や新規Rustコードの直接抽出は対象外。既存カーネルの Aeneas 再抽出は一致。Rust 396件成功、20件除外。測定後に Clippy に従い非ゼロ整数の除算表記を整理した。

### 319. 5エンジンで64キーずつ取得する

[比較実装](https://github.com/YoshiakiNishimura/persist-collections/commit/3cdea86)・[49試行の全記録](measurements/pressure319.csv)。第318節と同じ WSL2 ext4、CPU 3、release、サービス上限64 MiB、スワップ無効、値の総量256 MiB。pressure.py に cold の Rust・C++ 実行ファイル、出力先、64 32768 3 --five-batch 64 32 8 を渡す。7構成の順番を巡回し、毎回対象ファイルの常駐ページ数0から開始した。初回は固定のキー列、2周目は回ごとにシードを変更。各回の全方式に同じ順序で64キーずつ512組を渡し、取得した値を計時外で照合した。

Claude と比較条件を検討し、RocksDB では未整列のキーを MultiGet に渡した。LMDB は先読み無効、SQLite は準備済み問い合わせ、redb は読み取りトランザクションを使い、それぞれ64回の点検索をまとめて計時した。PC は第318節の3方式。全方式で所有する値の取得までを含む。キーの生成、DB のオープンは除外。表は各7試行の中央値、p99 と読み込み量は2周目。

|方式|初回 検索/秒|キー変更後 検索/秒|64件 p99 ms|Linux 読み込み MiB|
|---|---:|---:|---:|---:|
|PC 通常|9,341|9,923|17.37|105.8|
|PC 先読み|19,213|24,260|5.63|105.9|
|PC 適応型|18,213|19,005|8.50|105.8|
|LMDB|8,822|9,372|16.49|108.8|
|redb|8,472|9,299|14.26|117.5|
|SQLite|9,817|9,753|13.85|117.0|
|RocksDB MultiGet|7,822|8,076|18.67|201.7|

![各方式の中央値と最小最大](measurements/pressure319.svg)

2周目の PC 先読みは20,091～25,357件/秒。PC 通常に対し7組すべてで改善し、同じ回での速度比の中央値は2.30倍だった。通常版と先読み版で読み込み量はほぼ同じだった。事前にキー列を渡せる負荷での結果で、エンジンごとに物理配置、利用可能な一括取得API、先読み設定は異なる。単件リクエストや他の機材での順位は判断できない。

今回の変更は計測コードのみ。Rust 396件成功、20件除外。Lean 4 の aheadBatch などを再検証し、既存カーネルの Aeneas 再抽出が一致した。

### 320. 読み手の交代をまたぐMVCC履歴の回収

[実装と証明](https://github.com/YoshiakiNishimura/persist-collections/commit/dde49cc7faf93ad94aadf1bb13921745e9f6c30f)・[16試行](measurements/rolling320.csv)・[更新別CSV gzip](measurements/rolling320.raw.csv.gz)。Claude の提案に沿って、読み手の交代時に次の版を先に固定した。1人の書き手が同じキーを128回同期確定する間、読み手は旧値を保持する。次の読み手を開始後、旧値を読んだトランザクションの確定が競合で拒否されることを確認する。周期間で履歴を空にせず、32周期を連続実行する。各試行の最後に全4,096件の回収、履歴ディレクトリが空であること、再オープン時の最新値を照合した。

WSL2 ext4 の TMPDIR で release の history_latency テスト実行ファイルを指定し、taskset -c 2,3 python3 rolling_pins.py BIN OUT.csv を実行。各方式4回、順番を巡回した。Watermark方式で回収対象を毎回再判定し、回収上限は1回16ファイル。eager は毎更新後に回収、throttle は同じ読み手のため回収できなかった場合に最大16回延期する。worker は別スレッドで実行し、待機枠1件に重複した起動要求をまとめる。defer は最後まで全回収を延期する。

|方式|全回収込み更新/秒 中央値（最小–最大）|更新ステップ p99 ms|途中の回収呼び出し|未回収件数ピーク|終了処理 ms|
|---|---:|---:|---:|---:|---:|
|eager|37.0（36.2–168.2）|53.09|4096|128|75.01|
|throttle|44.2（42.2–217.9）|47.24|860|144|84.95|
|worker|38.8（38.0–44.0）|54.60|3381.5|132|82.76|
|defer|45.8（45.0–46.1）|45.69|0|4096|1643.54|

![実行速度と遅延、滞留と終了時の回収負荷](measurements/rolling320.svg)

表の各列は試行ごとの値の中央値。更新ステップには確定直後の回収または起動要求の送信までを含む。未回収件数は各ステップでの確定件数から報告済みの回収件数を引いた値で、保護中の履歴を含む。終了処理はワーカーの合流と残りの全回収。競合検証は全体時間に含め、再オープン時の照合は別に行った。

最初の2試行は他の試行より短く、特に eager と throttle は実行時間が大きく振れた。全試行を残し、速度差の解釈には注意が必要。throttle は呼び出しを4,096回から860回に減らし、未回収ピークは128件から144件に増えた。defer は4,096件を全て残すため、更新ステップ単独の比較では終了時の負担を見落とす。

Lean 4 の rolling_safe と rolling_iff_scan は、新しい読み手が同じ版以降を固定して保護を引き継ぎ、回収時の生存情報と履歴の連鎖が正しいという前提で、必要な履歴が残り、全履歴による競合判定と一致することを示す。スレッドの実際のスケジューリングや遅延は証明対象外。

Rust 396件成功、21件除外。除外対象の rolling_pins は別途 release で16試行、計65,536更新を実行した。Clippy、Lean 4、既存カーネルの Aeneas 再抽出一致を確認した。

### 321. 読み手の解放通知で次の回収を早める

[実装・証明](https://github.com/YoshiakiNishimura/persist-collections/commit/1159010)・[16試行](measurements/rolling321.csv)・[更新ごとの記録 gzip](measurements/rolling321.raw.csv.gz)。Claude と検討した HistoryReleaseGate は呼び出し側でストアごとに保持する。回収量が指定数に届かなければ次の呼び出しを最大 max_skips 回延期する。満額の回収後やエラー後は次の tick で再試行する。読み手の解放後に wake を呼ぶと、延期中でも次の tick で回収する。複数の通知はまとめられる。通知が失われても tick を続ければ再試行するが、実時間の上限は保証しない。削除の可否は従来の回収器が実行時点で再判定する。

第320節と同じ WSL2 ext4、CPU 2・3、release。GC_CYCLES=8 GC_HOLD=128 GC_CAP=16 で rolling_pins.py の末尾に --release-gate を付け、4方式の順序を巡回した。各試行で1,024更新、履歴37,447バイトを回収し、競合判定・全回収・再オープン後の値を確認した。全方式の終了時回収は同じ条件。

|方式|途中の回収呼び出し|削除0件|未回収ピーク|交代後の旧履歴解消までの最大更新数|全回収込み更新/秒 中央値|更新 p99 ms 中央値|
|---|---:|---:|---:|---:|---:|---:|
|従来の延期 throttle|203|84|144|33|126.8|25.88|
|従来の延期＋最大16件ずつ回収 full|144|88|143|23|150.0|25.47|
|固定延期＋最大16件ずつ回収 gate|113|57|136|16|229.4|9.09|
|gate＋解放通知 wake|120|64|128|8|226.1|7.46|

![回収方式ごとの中央値と範囲](measurements/rolling321.svg)

回数・件数の4列は各方式で4試行とも同じだった。通知ありでは通知なしより回収呼び出しが7回増え、交代後の最大待ちは16更新から8更新に短縮された。8更新は128件を1回16件ずつ回収する今回の条件での下限。従来方式からの改善には1回の回収量を変えた効果も含む。実行時間には大きな変動があり、例えば gate で4.29～22.58秒だった。速度の中央値を他の環境での改善率としては使えない。

Lean 4 の gateWake、gateProgress は通知による延期の解除と、通知列を問わず上限回数の延期後までに実行機会が来ることを示す。gateDelaySafe は第320節の履歴保護と結び付けた。再試行の成功や OS の待ち時間は対象外。

Rust 397件成功、21件除外。長時間比較は別途 release で実行した。Clippy と既存カーネルの Aeneas 再抽出一致も確認した。新しいスケジューラ本体の直接抽出は含まない。

### 322. 小さな変更履歴を木と同じファイルに書く

[実装・証明](https://github.com/YoshiakiNishimura/persist-collections/commit/1ac66b46ab6af14cf54fc980cc9ae914fa1e794e)。Claude と設計を検討し、WriteBatch::commit_inline_history に呼び出し側がバイト上限を渡せるようにした。変更履歴を必要とする読み手がいる場合、1ブロックの変更と索引が上限内ならページファイルの末尾に履歴、固定長フッター、マニフェストを順に書き、木と同時に同期してからルートを公開する。通常の commit、上限超過、複数ブロック、コンパクションの橋渡しには従来の別ファイルを使う。

**互換性**　新しい読み手は従来の PCDELTA1 と埋め込み用 PCDELTA2 が混在した履歴を検証できる。古い読み手は PCDELTA2 を含む区間を検証できないため、全プロセスを更新してから有効にする。埋め込んだ履歴の領域は履歴GCでは個別に解放できず、アリーナの回収まで残る。

第320節の release 版 history_latency を CPU 3、WSL2 ext4 で inline_history.py に渡し、1件のキーを監視する読み手を固定したまま128回の同期更新を実行した。8組交互、埋め込み上限はこの環境の OS ページサイズ4,096バイト。読み手の旧値、競合による確定拒否、回収とコンパクション後の再オープン結果を照合した。

|中央値|別ファイル|埋め込み|
|---|---:|---:|
|更新/秒（更新時間のみ）|228.2|458.8|
|更新/秒（競合検証・GC・コンパクション込み）|223.1|450.5|
|確定 p50 / p99 ms|4.25 / 7.12|2.09 / 3.28|
|競合検証 ms|0.423|0.189|
|履歴GC ms|1.89|1.12|
|コンパクション ms|3.94|3.88|
|回収前ページファイルのバイト数|10,137|14,492|
|回収した別ファイルの数|128|0|

![更新速度・遅延・検証・回収](measurements/inline322.svg)

[全16試行](measurements/inline322.csv)。全工程の速度比の中央値は2.03倍で、8組すべてで改善した。別計測で初期化から終了までの fsync は[別ファイル652回](measurements/inline322.0.txt)から[埋め込み268回](measurements/inline322.4096.txt)に減った。差は1更新あたり3回。同期済みの履歴を別途設置する処理が不要になる。単一書き手・小さな値での実測で、複数書き手の競合や大きな変更での改善幅は未測定。

Lean 4 の inlineBounds、inlineExact、inlineTail はレイアウトの境界、本文と索引の読み戻し、未公開追記による旧領域の不変性を示す。inlineRolling は検証済みフッターとコーデックの往復を前提に、格納場所の選択と読み手の交代をまたぐ競合判定を結び付けた。Rust 401件成功、22件除外。混在履歴、3種のGC、範囲競合、値が戻る更新、破損、追記とルートの途中で切ったファイルからの再開も検査した。Clippy と既存カーネルの Aeneas 再抽出一致を確認した。新規I/O処理の直接抽出や実機の電源断試験は含まない。

### 323. MVCC の競合下で履歴の配置を変える

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/f06ab5688d86a62c6e80028a6f4f27457b287007)。Transaction::commit_inline_history で §322 と同じ格納先を選べる。既定は別ファイル。上限は今回の OS ページサイズ 4096 B とし、32 キーまたはバイト上限を超える場合は別ファイルへ戻す。PCDELTA2 対応版への全読者更新が必要。

WSL2 ext4、release、CPU 0–7。VersionHistory、PC_CAPTURE=one、AnchorSync::Data。各試行は合計256件の同期 read-modify-write。split は各クライアント専用キー、hot は共有1キー。再試行込みで6組交互実行し、再オープンして全キーの値を照合。更新/秒は中央値（最小–最大）、倍率は組ごとの比の中央値、p99 と再試行総数は試行間中央値。

|負荷 × 人数|別ファイル/秒|同居/秒|倍率 (勝数)|p99 ms|再試行|
|---|---:|---:|---:|---:|---:|
|split × 1|282 (193–290)|619 (520–728)|2.25× (6/6)|6.5 → 2.8|0.0 → 0.0|
|split × 4|274 (239–292)|642 (622–677)|2.42× (6/6)|41.8 → 17.9|0.0 → 0.0|
|split × 8|276 (261–291)|626 (583–687)|2.27× (6/6)|102.9 → 46.6|0.0 → 0.0|
|hot × 1|275 (224–293)|643 (507–681)|2.30× (6/6)|6.0 → 2.7|0.0 → 0.0|
|hot × 4|263 (241–280)|594 (554–624)|2.28× (6/6)|110.9 → 50.8|283.5 → 252.5|
|hot × 8|264 (239–277)|572 (371–627)|2.16× (6/6)|153.2 → 102.9|581.5 → 542.0|

![同期更新の比較](measurements/count323.svg)・[全試行](measurements/count323.csv)・[測定](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/history_counts.py)・[作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_history_counts.py)

別ファイルは毎回256個から0個に減った。例えば初回 split 1人では本体20,426 B＋履歴9,081 B が本体29,570 B になる。ファイル長は SSD 書込量を示さない。小さな木で GC・圧縮を含まず、同居分の領域回収はアリーナ更新まで遅れる。8人の同一キー競合ではなお p99 が100 msを超える。

Claude と検討し、3種の競合判定で不在キー、範囲、盲目的書き込み、独立キーを両配置でテスト。Lean の inlineReplay は符号化の往復等を仮定し、履歴検証に通った操作列を最新版で再実行しても同じ観測になることを示す。Aeneas 再抽出の一致は既存カーネルに限る。Rust 対象テスト402成功、22除外。

### 324. 長寿命の読者がいるグループ確定

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/0f2bc89393d5db74e1d24229ef7c9799f0e4a14a)。CowUpdateInbox::serve_inline_history で履歴配置を選べる。既定の serve は従来通り。履歴は葉と別の追記領域に置く。同一キーの途中結果も順に保持し、グループのローカル確定後に応答する。確定エラー時は試行済みの結果を不明として停止する。自動再試行や複製先の応答は含めない。

Claude と検討し、§323 と同じ環境・件数・交互6組で、全更新中に別の VersionHistory 読者が初版を保持する条件を追加。各クライアントは応答後に次の加算を送る。最大16件、追加待ちなし。旧読者が値0を読み続けて確定時に競合すること、再起動後の全キー、履歴ファイル数を確認。単独トランザクションの§323とは異なり、サーバー定義のキー別操作をまとめる。更新/秒の中央値（最小–最大）、組別倍率の中央値、試行ごとの p99 と確定グループ数の中央値。

|負荷 × 人数|別ファイル/秒|同居/秒|倍率 (勝数)|p99 ms|グループ数|
|---|---:|---:|---:|---:|---:|
|split × 1|259 (233–283)|620 (561–660)|2.44× (6/6)|9.8 → 2.6|256.0 → 256.0|
|split × 4|973 (646–1063)|2064 (1855–2249)|2.23× (6/6)|9.3 → 4.0|73.5 → 79.0|
|split × 8|1687 (891–1763)|4316 (3511–4674)|2.53× (6/6)|9.3 → 4.0|35.5 → 35.5|
|hot × 1|253 (215–270)|569 (427–613)|2.31× (6/6)|8.5 → 3.7|256.0 → 256.0|
|hot × 4|890 (803–1121)|1844 (1422–2201)|2.05× (6/6)|8.4 → 4.2|78.5 → 79.5|
|hot × 8|1569 (1047–2028)|3676 (2772–4127)|2.39× (6/6)|9.9 → 4.2|37.0 → 38.0|

![グループ確定比較](measurements/count324.svg)・[全試行](measurements/count324.csv)・[測定](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/history_counts.py)・[作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_history_counts.py)

測定は history_counts.py に release 版 contend、出力 CSV、pinned-group を渡す。作図は plot_history_counts.py に CSV を渡す。実行時の到着順でグループ数は変動する。小規模な木での短期測定であり、領域回収と長時間の履歴参照コストは含めない。

Lean の publicationSerial は任意のグループ列について最終状態と途中応答列が逐次実行に一致することを示す。inlinePublication は各グループの変更列が履歴に対応し符号化が往復する等の前提で、検証に通った読者の再実行も接続する。Aeneas は既存カーネルの再抽出一致を確認。Rust 対象テスト403成功、22除外。全 I/O 障害点の網羅検証は含まない。

### 325. 初版を保持したまま4人が更新する5エンジン比較

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/565dd10cd3d5b3266752807e1af98b22a539ef1d)。WSL2 ext4、CPU 0–7、release / C++20 -O3。4人が各64回、独立キー（split）または共有1キー（hot）を読み、1加算し、1件ずつ同期確定。Claude の指摘に沿って全エンジンで初版保持時は計測前に全キーを読み、終了後も同じ読者から全て0と確認した。保持なしとありを交互に6組、エンジン順を巡回。書き手の待ちと再試行は含み、初期化・初版確認・終了後の再オープンと全キー照合は含まない。

persist は VersionHistory、最新世代の一括取得、履歴上限4096 B、AnchorSync::Data。SQLite は両条件で WAL + FULL、書き手は BEGIN IMMEDIATE。LMDB は標準同期、redb は Immediate、RocksDB は OptimisticTransactionDB + sync。各実装の内部同期共有やロック待ちは許容し、アプリ側でのグループ化なし。保持時の更新/秒は中央値（最小–最大）。倍率は各組の保持あり÷なしの中央値。p99 と外部再試行数は保持時の試行間中央値。

|負荷 / 実装|保持なし/秒|保持あり/秒|倍率|p99 ms|再試行|
|---|---:|---:|---:|---:|---:|
|split / persist|530|557 (516–613)|1.03×|24.1|0|
|split / sqlite-wal|618|609 (495–642)|0.98×|105.3|0|
|split / lmdb|890|544 (390–610)|0.55×|128.9|0|
|split / redb|1580|718 (498–809)|0.40×|68.2|0|
|split / rocksdb|2181|2064 (1729–2269)|0.94×|3.8|0|
|hot / persist|545|526 (368–624)|0.99×|47.8|259|
|hot / sqlite-wal|624|618 (362–634)|0.99×|105.4|0|
|hot / lmdb|950|545 (349–686)|0.61×|147.1|0|
|hot / redb|1491|713 (461–791)|0.46×|69.0|0|
|hot / rocksdb|824|906 (773–910)|1.08×|87.9|119.5|

![初版保持中の速度と遅延](measurements/pin325.svg)・[120試行](measurements/pin325.csv)・[別試行の同期と書込](measurements/trace325.csv)

独立キーで persist の p99 は SQLite、LMDB、redb より短いが、RocksDB は約3.7倍の処理量。別途 strace で初期化から再オープンまで測ると、persist は約47 KBの書込と518回の fsync/fdatasync、RocksDB は約71 KBと128回。共有キーでは RocksDB も274回に増えた。次の検証対象は独立した更新の同期共有。呼出回数だけで性能差の原因は確定できない。O_DSYNC 等の同期書込は別扱いで、書込バイト数は SSD の物理書込量ではない。

小さな木の短期測定で、強制コンパクション、長期 GC、停電試験は含まない。エンジンの待ち方やキャッシュも異なるため、購入予定の SSD への外挿には実機での再測定が必要。今回は比較用コードのみ変更。Rust 対象403成功、22除外。既存 Lean 証明を再ビルドし Aeneas カーネル再抽出が一致。外部エンジンの形式検証は対象外。

再現時は Linux のネイティブ領域に TMPDIR を設定し、tools/bench で実行する。LMDB と RocksDB の開発ライブラリ、strace を使用。

```sh
cargo build --release --locked --example contend
g++ -std=c++20 -O3 -pthread contend.cc -llmdb -lrocksdb -o /tmp/contend-native
rust=${CARGO_TARGET_DIR:-target}/release/examples/contend
taskset -c 0-7 python3 pin_engines.py "$rust" /tmp/contend-native measurements/pin325.csv
taskset -c 0-7 python3 pin_trace.py "$rust" /tmp/contend-native > measurements/trace325.csv
python3 plot_pin_engines.py
```

### 326. 独立した MVCC トランザクションの同期を共有する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/f2763ab51cfcbbccfd56159e2df28e8264036f70)。§325 の同期回数の差を受け、Claude と検討して CowTransactions::channel と Transaction::commit_grouped を追加。各クライアントが独立に読み、計算してから提出する。VersionHistory の点操作が対象。通常の commit は変更なし。キューの受信側を別スレッドで serve し、受信側の同期設定を使用する。同じ絶対パス・スキーマ・型のハンドルを使い、ディレクトリを交換しない。

ロック前に要求を集め、一つの最新ルートに対して各履歴を検証する。同じ組の先行書込と読み書きするキーが重なれば保守的に拒否する。盲目的書込と不在キーも対象。採用した変更は一度に公開し、ローカル同期後に同じ世代を返す。提出者は応答まで旧版を保持する。WouldBlock は新しい版から再試行。公開失敗時は停止し、結果不明の操作は再送前に照合する。レプリカ確認は含めない。

§325 と同じ初版保持、合計256件、WSL2 ext4、release、CPU 0–7。直接確定、即時キュー排出、最大180 µs待機の全6順列を実行。180 µs は§325 の独立キーで1件あたり約1.8 msの1割を探索値とした。上限件数は人数と同じ。初版と再オープン後の値、応答世代別の件数を照合。更新/秒は中央値（最小–最大）、倍率は同一周の直接確定に対する比の中央値。他列は試行間中央値。

|負荷 × 人数|待機 µs|更新/秒|倍率|p99 ms|再試行|公開回数|
|---|---|---:|---:|---:|---:|---:|
|split × 1|direct|595 (121–637)|1.00×|3.2|0|256|
|split × 1|0|598 (118–659)|1.01×|3.0|0|256|
|split × 1|180|553 (123–629)|0.94×|3.2|0|256|
|split × 4|direct|536 (121–612)|1.00×|20.9|0|256|
|split × 4|0|1280 (266–1972)|2.30×|5.8|0|120.5|
|split × 4|180|2116 (447–2574)|4.14×|6.0|0|64|
|split × 8|direct|544 (120–600)|1.00×|53.3|0|256|
|split × 8|0|1802 (407–2470)|3.68×|16.1|0|66.5|
|split × 8|180|3577 (888–4157)|6.94×|6.0|0|33|
|hot × 1|direct|637 (127–691)|1.00×|2.5|0|256|
|hot × 1|0|566 (130–608)|0.92×|5.7|0|256|
|hot × 1|180|513 (132–581)|0.84×|5.4|0|256|
|hot × 4|direct|533 (125–577)|1.00×|60.5|283|256|
|hot × 4|0|523 (109–594)|1.00×|70.0|457.5|256|
|hot × 4|180|440 (119–531)|0.90×|100.1|571|256|
|hot × 8|direct|463 (117–555)|1.00×|134.9|612.5|256|
|hot × 8|0|454 (111–567)|1.00×|116.0|951|256|
|hot × 8|180|375 (119–513)|0.93×|144.0|1101.5|256|

![同期共有の効果](measurements/cert326.svg)・[全108試行と世代別の組サイズ分布](measurements/cert326.csv)・[測定](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/certify.py)・[作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_certify.py)

独立キー8人では公開回数が256から33に減り、p99 も53.3から6.0 msに短縮。一方、共有キーでは同時採用できず8人の再試行が612.5から1101.5に増加した。待機を既定にはしない。ホスト負荷による時間変動が大きく、別試行の§325との絶対値の比較から優劣は決められない。

Lean の certifiedHistory と certifiedSerial は共通ルートに対する検証成功と先行書込との非交差を前提に、採用列の一括反映が逐次実行と同じ状態になることを証明。Rust は書込競合、Write Skew、不在キー、古い版、異なる DB 等を含む対象405件成功、22除外。既存 Aeneas カーネルの再抽出一致を確認。チャネルや OS の障害処理自体は証明対象外。

### 327. 競合時の再試行とグループ待機を分ける

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/9bab607857a684f9ed1bdeafc152ce2f1bed9de5)。CowTransactionInbox::serve_with で2軸を選択する。fixed は従来の固定待機・即時通知。defer は ConflictReply::AfterPublication で拒否通知を公開処理後まで保留する。adaptive は CertificationWindow::ConflictAware で競合を検出した次の組だけ待ち時間をゼロにし、競合のない組の後に設定値へ戻す。both は両方。既存の serve は fixed のまま。

Claude の提案を受けて拒否通知の時点を比較した。最新スナップショット取得にも共有ロックが必要なので、早期通知でも公開ロック中に旧版を再取得できない。通知時点は再試行の待ち時間と公開処理の重なり方を変える。公開失敗時も拒否済み要求は WouldBlock で、公開を試行した要求のみ結果不明として停止する。

§326 と同じ初版保持・合計256件、WSL2 ext4、CPU 0–7、release、最大待機180 µs。4方式の巡回順と逆順で8組。更新/秒は中央値（最小–最大）、倍率は同一周の fixed に対する比の中央値。他列は試行間中央値。再オープン後の値、保持した初版、応答世代別の件数を確認。

|負荷 × 人数|方式|更新/秒|倍率|p99 ms|再試行|公開回数|
|---|---|---:|---:|---:|---:|---:|
|split × 4|fixed|2040 (968–2204)|1.00×|12.6|0|64|
|split × 4|defer|2218 (1901–2449)|1.13×|3.0|0|64|
|split × 4|adaptive|2195 (1515–2396)|1.04×|4.5|0|64|
|split × 4|both|2165 (1700–2355)|1.05×|4.0|0|64|
|split × 8|fixed|4167 (3327–4536)|1.00×|2.7|0|32|
|split × 8|defer|3964 (2233–4467)|0.98×|3.2|0|32.5|
|split × 8|adaptive|3991 (2243–4421)|0.96×|3.3|0|33|
|split × 8|both|4009 (2933–4879)|0.97×|2.8|0|33|
|hot × 4|fixed|524 (291–534)|1.00×|79.3|545|256|
|hot × 4|defer|477 (412–516)|0.94×|35.9|517.5|256|
|hot × 4|adaptive|508 (470–601)|1.04×|55.3|425.5|256|
|hot × 4|both|522 (444–558)|1.04×|41.6|328|256|
|hot × 8|fixed|457 (416–508)|1.00×|128.5|1027.5|256|
|hot × 8|defer|500 (388–553)|1.07×|81.1|923|256|
|hot × 8|adaptive|500 (338–543)|1.05×|94.4|911.5|256|
|hot × 8|both|496 (424–605)|1.07×|85.8|670.5|256|

![競合通知と待機による変化](measurements/cert327.svg)・[128試行](measurements/cert327.csv)・[測定](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/certify.py)・[作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_certify.py)。両スクリプトの末尾引数に policies を指定。

共有キー8人で both は再試行が約35%減り、p99 が128.5から85.8 msに短縮した。p99 単独では defer が81.1 msで最短。独立キーでは競合がなく4方式の動作は実質同じなので、そこでの差は測定変動を含む。共有キーでは依然256回公開が必要であり、全負荷への一律適用は避ける。

Lean の batchesSerial は各組の検証条件が成立する限り、任意の組分けを繰り返しても採用順の逐次実行と最終状態が一致することを証明。rejectedRetry と confirmedOnly は結果分類のモデルに限る。Rust では履歴ファイル作成を妨げて両通知方式のエラー区別と停止を確認。対象407成功、22除外。既存 Aeneas カーネルの再抽出一致を確認。スレッドの公平性や待ち時間の上限は保証しない。

### 328. 範囲を読み、異なるキーを更新する MVCC グループ確定

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/17dad70c636bcf866436b798150c6c041ec48743)。VersionHistory に Transaction::commit_grouped_ranges を追加。従来の commit_grouped は点操作専用のまま。Claude と検討し、古い世代は既存の履歴でスナップショットとの正味の差を検査する。同じ組では採用済み変更の BTreeMap を閉区間で検索し、削除や空き位置への挿入も競合に含める。逆転した区間は空として読み取り記録から外す。

§327 と同じ WSL2 ext4、release、CPU 0–7、初版保持、合計256件。人数を n とし n² 行を初期化。各人が連続 n 行を読み、自分専用の1行を加算する。partition は別々の区間、shared は同じ区間。全確定の観測合計を世代順に逐次実行と照合し、初版と再オープン後の全キーも検査した。direct は単独確定、fixed は最大180 µs待ち、both は競合後の待機省略と拒否通知の保留。全6順列で更新/秒の中央値（最小–最大）、同一周の direct に対する比の中央値、p99 と再試行数、公開回数の中央値を示す。

|負荷 × 人数|方式|更新/秒|倍率|p99 ms|再試行|公開回数|
|---|---|---:|---:|---:|---:|---:|
|partition × 4|direct|593 (539–638)|1.00×|20.9|0|256|
|partition × 4|fixed|2161 (1840–2434)|3.57×|2.9|0|64|
|partition × 4|both|2235 (1731–2717)|3.69×|2.9|0|64|
|partition × 8|direct|562 (522–609)|1.00×|45.8|0|256|
|partition × 8|fixed|4034 (3439–4559)|7.35×|2.8|0|32|
|partition × 8|both|3933 (3296–4590)|6.76×|2.9|0|32|
|shared × 4|direct|566 (515–584)|1.00×|52.3|271|256|
|shared × 4|fixed|489 (319–552)|0.87×|65.9|523|256|
|shared × 4|both|516 (415–591)|0.92×|46.2|334|256|
|shared × 8|direct|527 (481–560)|1.00×|92.2|557.5|256|
|shared × 8|fixed|471 (307–498)|0.88×|128.1|985.5|256|
|shared × 8|both|519 (431–547)|1.01×|89.2|660.5|256|

![範囲読み取りと確定](measurements/cert328.svg)・[全72試行](measurements/cert328.csv)・[測定](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/certify.py)・[作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_certify.py)。両スクリプトの末尾引数に ranges を指定。

独立区間8人では fixed の公開回数が256から32になり、p99 が45.8から2.8 msに短縮した。同じ区間を読む場合は書込先が別でも各更新が他の観測を変えるため全256回の公開が必要だった。小さな連続区間の実測であり、長い範囲や多数の区間のコストは含まない。

Lean の pendingKeys、rangeHitExact、certifyIntervals は重複をまとめても削除を含むキーが残り、区間と書込の交差判定が既存の逐次実行証明の条件を満たすことを示す。Rust 標準 BTreeMap の実装自体は証明範囲外。両端、空区間への挿入、削除、独立区間、旧版からの検証を含む Rust 対象409件成功、22除外。既存 Aeneas カーネルの再抽出一致を確認。

### 329. 4行読み取りと1行更新の5エンジン比較

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/983554f94b6415cfc8e3f9c41fb268579d93631b)。§328 の4人条件を全エンジンで実行した。WSL2 ext4、CPU 0–7、Rust release / C++20 -O3、16行を初期化し初版を保持。4人が各64回、連続4キーを読み、自分のキーを1増やして同期確定。partition は互いに独立した4区間、shared は全員が先頭4キーを読む。書込先は両方とも4人で異なる。各行を巡回順で6回、区間の順序は交互に実行。外部再試行を含む更新/秒の中央値（最小–最大）、p99 と再試行総数の中央値。

Claude の指摘に沿って初版保持と各更新のスナップショットを区別した。RocksDB は OptimisticTransactionDB で毎回 SetSnapshot し、同一版の GetForUpdate を4キー全てに使う。Busy のみ再試行し TryAgain は測定失敗とする。LMDB は書込トランザクション内で4キーを取得。SQLite WAL + FULL は BEGIN IMMEDIATE と BETWEEN、redb は Immediate と range。persist は VersionHistory と履歴同居で直接確定し、grouped は同じライブラリの §328 both を表す。挿入・削除がない固定領域で、キー列挙はこの条件に限り同じ読み取り集合となる。一般のファントム検出能力は比較していない。

|区間 / 実装|更新/秒|p99 ms|再試行|
|---|---:|---:|---:|
|partition / persist|620 (529–703)|19.8|0|
|partition / grouped|2169 (1397–2303)|3.2|0|
|partition / sqlite-wal|624 (414–639)|105.7|0|
|partition / lmdb|570 (498–610)|103.2|0|
|partition / redb|704 (662–838)|55.8|0|
|partition / rocksdb|1841 (1598–2316)|4.1|0|
|shared / persist|552 (388–607)|52.9|260|
|shared / grouped|543 (358–568)|46.6|324|
|shared / sqlite-wal|615 (479–638)|80.0|0|
|shared / lmdb|578 (536–663)|107.3|0|
|shared / redb|721 (446–795)|79.1|0|
|shared / rocksdb|845 (806–891)|79.2|139.5|

![5エンジン範囲更新比較](measurements/range329.svg)・[72試行](measurements/range329.csv)・[同期呼出の別試行](measurements/trace329.csv)

独立区間で grouped が中央値2,169件/秒、RocksDB は1,841件/秒。試行の幅は重なる。共有区間では grouped が543件/秒、RocksDB が845件/秒。別試行の fsync と fdatasync の合計は grouped が独立262回・共有518回、RocksDB が128回・274回。初期化と再オープンを含む呼出数で、同期単価や SSD への物理書込量は示さない。共有区間では全員が同じ観測を更新するため、楽観的な一括確定だけでは改善が難しい。

全確定の読取合計が shared で0〜255を各1回、partition で各人0〜63となること、旧読者の全値が0のまま、再オープン後の全値が期待通りであることを検査。合計の検査だけで一般の直列化可能性は証明できない。既存の単一点負荷も5実装で再確認。Rust 対象409件成功、22除外。Lean の範囲証明を再ビルドし既存 Aeneas カーネルの再抽出が一致。外部実装の証明は含まない。

§325 のビルド手順でバイナリを作成し、tools/bench で実行する。

```sh
taskset -c 0-7 python3 range_engines.py "$rust" /tmp/contend-native measurements/range329.csv
taskset -c 0-7 python3 pin_trace.py "$rust" /tmp/contend-native ranges > measurements/trace329.csv
python3 plot_pin_engines.py ranges
```

### 330. 範囲を読んで1件を更新する処理を受信順に実行する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/ea64205a7a530db410731ac4a48b295c051895d9)。§329 で共有区間の再試行が多かったため、Claude と検討して CowRangeUpdates::channel と CowRangeUpdateInbox::serve を追加。点更新とは窓口を分け、グループ形成・同期・応答処理を共有する。依頼側は apply(lo, hi, target, arg) を呼び、受信側が指定した純粋関数で閉区間の整列済み行から対象キーの新しい値と返答を求める。同じ組の先行変更も参照する。区間外の対象は投入前に拒否し、区間内の欠損キーには挿入できる。

ローカル同期後に各操作の結果と共通世代を返す。途中状態は単独では公開しない。公開エラーなら試行済み要求は結果不明として停止する。外部副作用のある関数には使えない。キューの容量と別に、区間の全行をメモリに展開できる必要がある。

§329 と同じ WSL2 ext4、CPU 0–7、release、4人、初版保持、計256件。7構成を巡回して各7回測定。ordered は受信側で最大4件・180 µs待機、grouped は§328 の both。各確定での読取合計、旧読者の値、再オープン後の全値を確認。更新/秒の中央値（最小–最大）、p99 と外部再試行総数の中央値。

|区間 / 実装|更新/秒|p99 ms|再試行|
|---|---:|---:|---:|
|partition / persist|525 (501–707)|25.9|0|
|partition / grouped|2232 (1852–2607)|3.4|0|
|partition / ordered|2389 (2089–2754)|2.5|0|
|partition / sqlite-wal|612 (487–634)|105.7|0|
|partition / lmdb|599 (495–673)|133.4|0|
|partition / redb|712 (615–809)|79.1|0|
|partition / rocksdb|1938 (1532–2138)|3.5|0|
|shared / persist|576 (285–635)|55.7|269|
|shared / grouped|574 (494–596)|43.6|311|
|shared / ordered|2387 (2049–2736)|2.7|0|
|shared / sqlite-wal|617 (614–643)|80.1|0|
|shared / lmdb|605 (565–674)|99.6|0|
|shared / redb|791 (683–838)|62.5|0|
|shared / rocksdb|874 (808–901)|93.4|138|

![範囲更新の比較](measurements/range330.svg)・[全98試行](measurements/range330.csv)・[点更新の回帰確認](measurements/core330.csv)

共有区間で grouped の574件/秒から ordered の2,387件/秒へ。事前に読んだ結果を検証する処理を、受信側が順番に実行できる場合の比較である。任意の対話型トランザクションには適用できない。全エンジンが同じ16行を使う小規模測定で、順序実行の利点が大きい条件。共通処理への変更前後で点更新も4人・共有キー・初版保持で交互8組比較し、中央値は1,742から1,802件/秒、p99 は4.82から4.56 ms。小差なので速度向上とは判断しない。

Lean の orderedRanges と rangeBatchesSerial で、任意のグループ分割でも最終状態と中間応答列が逐次実行に一致することを示した。範囲を制限した部分写像を用い、Rust の Vec への列挙や関数の純粋性は前提。既存 Aeneas カーネル再抽出一致。Rust 対象411成功、22除外。欠損・上書き・同一キー・初版保持・公開失敗・停止を確認した。

§329 の range_engines.py の出力先を measurements/range330.csv にし、末尾に ordered を付けて測定する。作図は plot_pin_engines.py ordered。point_core.py は変更前後の contend と出力 CSV を受け取る。

### 331. 範囲読み取りで一時 BTreeMap の構築を省く

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/3a0e6b86449433c3701ede722112227782fd019c)。Claude と検討し、WriteBatch::range 内で整列済みのスナップショット行と保留変更を先頭から突き合わせるようにした。区間内に変更がなければ元の Vec を返す。削除は出力せず、同じキーの置換では元のキーオブジェクトを残す。Transaction::range と順次範囲更新にも適用。呼び出し側の操作と競合判定は同じ。

WSL2 ext4、release、CPU 2 固定。65,536件の偶数キーを作成し、事前に1回読み取った後で同じ閉区間を100回取得。clean は変更なし、sparse は64件ごと、dense は各行に対し、削除・置換・隣の奇数キーへの挿入を順番に適用。全14,400回で結果全体を独立した BTreeMap と照合。照合と結果の破棄は計時外。変更前（6386935）と変更後を交互に8組。件数は元の区間幅、速度は範囲取得回数/秒の中央値。倍率は組ごとの比の中央値（最小–最大）。

|幅 / 変更密度|旧/秒|新/秒|倍率|p99 µs|
|---|---:|---:|---:|---:|
|64 / clean|165,840|181,246|1.11× (1.03–1.18)|8.6 → 10.0|
|64 / sparse|160,478|174,893|1.08× (1.00–1.19)|12.1 → 13.8|
|64 / dense|134,687|174,581|1.27× (1.13–1.44)|13.5 → 7.6|
|4,096 / clean|5,182|6,184|1.20× (1.15–1.23)|275.6 → 223.2|
|4,096 / sparse|4,997|5,939|1.17× (1.12–1.26)|299.2 → 236.6|
|4,096 / dense|2,480|5,736|2.31× (2.11–2.37)|510.7 → 231.2|
|65,536 / clean|330|392|1.20× (1.14–1.31)|3869.0 → 3078.6|
|65,536 / sparse|273|322|1.20× (1.12–1.37)|4741.4 → 3883.2|
|65,536 / dense|131|284|2.14× (1.57–2.26)|9879.3 → 4464.6|

![範囲読み取りの改善倍率](measurements/overlay331.svg)・[144試行](measurements/overlay331.csv)・[比較](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/overlay_range.py)・[作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_overlay.py)

高密度変更では4,096件で2.31倍、65,536件で2.14倍。64件の clean と sparse では p99 が増えた。通常の範囲走査は点検索キャッシュを経由しない。OS キャッシュが温まった条件であり、低温時の I/O や同期確定は含まない。出力の Vec は依然として全件分必要。

Lean の Overlay.rangeMerge は両入力のキーが厳密な昇順という条件で、出力も厳密な昇順であり、元の写像に保留変更を適用した結果と一致することを示す。Rust では4キーの有無・変更・全閉区間の40,960通りと、比較に使わない属性を持つキーを検査した。対象413成功、22除外。Aeneas は既存カーネルの再抽出一致で、マージ処理本体の自動抽出は含まない。

再現時は新旧のライブラリに同じ examples/overlay_range.rs を置いて release ビルドし、overlay_range.py に旧バイナリ・新バイナリ・出力 CSV の順で渡す。

### 332. 未確定の編集を含む範囲を逐次処理する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/8cb21378889bff608fb9a8e1b89d8429e4923c41)。WriteBatch と Transaction に try_visit_range と try_visit_range_with_window を追加。既存の range も選べる。Claude と検討し、スナップショット走査に保留中の挿入・置換・削除をキー順に反映し、その場でコールバックに渡す。等しいキーは元のキーを残す。先読みは既存 ReadSession と同じ既定16 KiB、明示値0で無効。コールバックや読み取りのエラーで即時停止し、先行する副作用は残る。KeyRange と VersionHistory は途中で止めても区間全体を記録する。

§331 と同じ65,536件、WSL2 ext4、CPU 2固定、release。全方式でキーと値の順序依存チェック値と行数を計算し、生成規則から求めた期待値に照合。事前走査1回後、各100回を6順列、計16,200回測定した。Vec は§331 の結果を消費、direct は先読みなしの逐次処理、stream は16 KiB先読み付き。速度は範囲全体の処理回数/秒の中央値。倍率は各周の stream / Vec の中央値（最小–最大）。p99 と Linux VmHWM はプロセスごとの値の中央値。

|幅 / 変更密度|Vec/秒|direct/秒|stream/秒|倍率|p99 µs|ピーク RSS MiB|
|---|---:|---:|---:|---:|---:|---:|
|64 / clean|174,443|276,225|295,481|1.64× (1.54–2.03)|7.6 → 4.4|2.59 → 2.62|
|64 / sparse|172,439|273,681|324,773|1.89× (1.41–2.65)|11.3 → 4.3|2.65 → 2.68|
|64 / dense|172,275|265,815|286,090|1.62× (1.47–1.90)|6.9 → 4.8|5.77 → 5.77|
|4,096 / clean|5,850|7,377|23,006|3.82× (2.43–4.18)|286.9 → 71.6|2.64 → 2.62|
|4,096 / sparse|5,921|7,370|23,119|3.87× (3.76–4.20)|228.6 → 72.2|2.78 → 2.67|
|4,096 / dense|5,555|6,716|20,362|3.59× (3.42–3.86)|238.8 → 77.8|5.86 → 5.77|
|65,536 / clean|381|463|1,510|4.03× (3.87–4.22)|4056.9 → 802.1|3.60 → 2.64|
|65,536 / sparse|314|451|1,463|4.72× (4.57–4.84)|4610.2 → 816.6|4.64 → 2.68|
|65,536 / dense|278|409|1,191|4.27× (3.60–5.11)|4665.9 → 1295.7|7.67 → 5.76|

![範囲処理のピークRSS](measurements/overlay332.svg)・[162試行](measurements/overlay332.csv)・[測定](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/overlay_range.py)・[作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_stream.py)

65,536件の sparse で314→451→1,463回/秒。改善には先読みの寄与も大きい。ピーク RSS は4.64→2.68 MiB。これはプロセス全体の実測で、ページキャッシュを含むマシンの必要 RAM ではない。保留変更、走査経路、ページのデコード、利用者の集計状態には別途メモリを使う。

Lean の streamExact・streamComplete・streamPrefix・streamOrdered で、正常走査は§331 の全結果と一致し、コールバック失敗時は失敗した呼出しまでの順序付き先頭部分になることを示した。実際のファイル I/O はモデル外。Rust は全出力位置での中断、再走査、未訪問位置への挿入競合など対象415件成功、22除外。既存 Aeneas カーネル再抽出一致。

再現は overlay_range.py のバイナリ引数2つに同一の release 版 overlay_range を渡し、出力先 measurements/overlay332.csv の後に stream を指定する。

### 333. 範囲集計から更新までを逐次処理する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/1b3b13c3f527d835fa7b42744434bedd53f3faf6)。Claude と検討して RangeFold と CowRangeUpdateInbox::serve_fold を追加した。依頼ごとに seed で集計状態を初期化し、step が同じ組の先行変更を含む行をキー昇順に受け取る。finish は対象キーの新しい値と返答を作る。空区間でも呼ばれる。加算のような可換演算に限らず、順序に依存する処理にも使える。全行が必要なら従来の serve を選ぶ。逐次処理のメモリ使用量には利用者の集計状態と保留変更も含む。

WSL2 ext4、CPU 0–7、release、初版を保持した4人が同じ全区間を読み、各自のキーを64回ずつ加算。最大4件、180 µs、履歴同居。区間のキー順、各操作の合計が0〜255となること、旧版と再オープン後の全値を照合。同じ集計を Vec 経由、先読みなしの逐次処理、16 KiB先読み付きで全6順列測定。更新/秒は中央値（最小–最大）、倍率は同一周の Vec に対する比の中央値。p99 と公開回数は試行間中央値。

|行数|方式|更新/秒|倍率|p99 ms|公開回数|
|---|---|---:|---:|---:|---:|
|4|vec|2457 (1982–2529)|1.00×|3.40|64|
|4|direct|2565 (2271–2641)|1.04×|2.48|64|
|4|ahead|2497 (2351–2683)|1.06×|2.25|64|
|4,096|vec|553 (279–577)|1.00×|12.90|256|
|4,096|direct|987 (741–1142)|1.77×|8.06|138|
|4,096|ahead|2023 (1903–2289)|3.90×|4.41|67.5|
|65,536|vec|209 (202–213)|1.00×|26.17|256|
|65,536|direct|236 (230–241)|1.13×|31.12|256|
|65,536|ahead|425 (389–437)|2.04×|15.23|256|

![集計更新の速度と公開回数](measurements/fold333.svg)・[全54試行](measurements/fold333.csv)・[測定と作図](examples/range_fold.rs)

4,096行の先読み付きは3.90倍。走査が速くなって同じ組に入りやすくなり、公開回数も減った。65,536行では全方式で256回公開し、先読み付きが2.04倍。先読みなしではこの幅の p99 が悪化した。現在は先頭の依頼を処理中も待機時間を消費するため、長い走査では同期を共有できない。

Lean の foldStream と foldGroups で逐次集計と全行を列挙してからの左畳み込みが一致し、組分けによらず同じ最終状態と返答列を得ることを示した。入力の区間表現と純粋な関数が前提。Rust は順序依存の集計、空区間、先行挿入の観測、パニック時の未公開確認を含む対象417件成功、22除外。既存 Aeneas カーネルの再抽出一致。再現は [Rust 版の手順](README.md#ordered-range-folds) の fold を使う。

### 334. 範囲処理の前にグループを形成する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/e7ae5fda58ab98a487ab02c64238616c5023dd98)。§333 で長い走査が待機時間を使い切ったため、Claude と検討して CowUpdateInbox と CowRangeUpdateInbox に with_gathering を追加した。既定の UpdateGathering::DuringStaging は受信直後に処理を始める。BeforeStaging は先頭受信からの待機時間と件数上限の範囲で依頼を集め、それからスナップショットを取得する。受信順、先行変更の参照、同期後の成功応答は共通。受信キューとは別に最大1組の引数を保持する。

§333 の先読み16 KiB付き集計と同じ WSL2 ext4、CPU 0–7、release、初版を保持した4人、全256件、最大4件の組。during は従来の180 µs、drain は処理前に待ち時間ゼロで受信、before は処理前に最大180 µs。6順列で全観測合計、初版と再オープン後の全値を照合。更新/秒の中央値（最小–最大）、同じ周の during に対する倍率の中央値、p99 と公開回数の中央値。

|行数|方式|更新/秒|倍率|p99 ms|公開回数|
|---|---|---:|---:|---:|---:|
|4|during|2485 (1673–2731)|1.00×|3.05|64|
|4|drain|1369 (1177–1671)|0.58×|4.74|110.5|
|4|before|2305 (2095–2733)|1.01×|3.06|64|
|4,096|during|1859 (1407–2236)|1.00×|5.80|70.5|
|4,096|drain|1303 (1229–1488)|0.79×|5.07|111.5|
|4,096|before|2135 (1933–2392)|1.20×|4.31|64|
|65,536|during|418 (357–433)|1.00×|17.57|256|
|65,536|drain|676 (633–727)|1.68×|8.77|117|
|65,536|before|892 (767–913)|2.16×|8.71|64|

![グループ形成時点と公開回数](measurements/fold334.svg)・[54試行](measurements/fold334.csv)・[測定と作図](examples/range_fold.rs)。§333 の手順の fold を gather に変更する。

65,536行では before が公開回数を256から64に減らし、p99 を17.57から8.71 msに短縮。4行では drain が小さな組に分かれて低速だった。先に集める場合、先頭の依頼も後続の処理を待つ。180 µs は収集用の設定値で、応答時間の保証ではない。

Lean の gatherFIFO・gatherBound・gatherFoldSerial で、到着数を任意に変えた有限列について順序保存、各組の件数上限、逐次集計との状態・返答列の一致を示した。OS のスケジューリングや実時間の上限は対象外。Rust は途中の処理失敗、公開時の競合、最後の未充足グループを含む対象420件成功、22除外。既存 Aeneas カーネルの再抽出一致。

### 335. 同じ区間の集計をグループ内だけ増分更新する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/cbe7d84158fa1c40b81d9180f492740ebeb35c5d)。Claude と検討して IntervalSummary と CowRangeUpdateInbox::serve_summary を追加。直前と両端が一致する区間の集計を1件だけ保持する。初回と区間変更時は保留変更を含む全区間を走査する。各操作では対象キーの旧値を取得し、更新前の集計から新値と応答を計算し、旧値の寄与を除いて新値を加える。組をまたいだ再利用やディスク保存はしない。

順序によらず、削除と追加の結果が再集計と一致することが利用条件。例えば整数の折り返し加算に使える。順序依存の計算、単純な減算で元に戻らない浮動小数点和などには従来の RangeFold を使う。

§334 の before と同じ WSL2 ext4、CPU 0–7、release、4人・256件、事前収集180 µs、先読み16 KiB、初版保持。各操作で全区間の合計を返し、各自のカウンターを1増やす。合計0〜255、旧版と再オープン後の全値を照合した。summary は走査開始回数が公開回数と一致することも検査。8組交互実行、更新/秒の中央値（最小–最大）、同一周の before に対する倍率の中央値、p99 と各回数の中央値。

|行数|方式|更新/秒|倍率|p99 ms|公開回数|全走査回数|
|---|---|---:|---:|---:|---:|---:|
|4|before|2324 (2185–2649)|1.00×|2.70|64|256|
|4|summary|2020 (1676–2596)|0.89×|5.23|64|64|
|4,096|before|2157 (1929–2462)|1.00×|3.35|64|256|
|4,096|summary|2451 (2016–2532)|1.08×|2.68|64|64|
|65,536|before|867 (758–921)|1.00×|6.00|64|256|
|65,536|summary|1569 (1467–1809)|1.86×|4.17|64|64|

![集計再利用と走査回数](measurements/fold335.svg)・[48試行](measurements/fold335.csv)・[測定と作図](examples/range_fold.rs)。§333 の手順の fold を summary に変更する。

65,536行で全走査が256回から64回に減り、更新速度は1.86倍。4行では0.89倍で p99 も悪化した。対象の点検索と増分更新にもコストがあり、短い区間への一律適用は避ける。今回の負荷は同じ区間が連続するため、区間が頻繁に変わる場合の効果は未測定。

Lean の incrementalRangeExact と summaryGroup は置換則の成立を仮定し、区間の切替・挿入・置換を含む組内の最終状態と全応答列が毎回再計算する場合に一致することを示す。利用者の実装が置換則を満たすかは型だけでは検査できない。Rust では重複区間、上下端の変更、同一キーの再更新、組境界、折り返し演算を含む対象421件成功、22除外。既存 Aeneas カーネルの再抽出一致。

### 336. 実測時間から区間の再集計と増分更新を選ぶ

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/16c90777d1f77b464b1a0bf6b707e1215197c6ab)。Claude と検討し、serve_planned_summary と SummaryPlanner を追加。対象キーが閉区間内であることは投入時に検査済みなので、全走査時はその場で旧値も取得し、追加の点検索を省く。全方式が同じ IntervalSummary を使用する。scan は毎回再集計、delta は同一組の連続同一区間で増分更新、auto は両方を試してから共通 Controller に各方式の直近の組での1件平均処理時間を渡す。計測範囲は走査・点検索・集計・返答値の計算で、待機や同期は除く。

選択は組の先頭で行い、集計値は組をまたがない。反対方式の試行間隔は呼び出し側が指定する。今回は通常約64組の処理中に複数回再観測できるよう16組とした。試行は制御器の採用変更と区別する。

§335 と同じ WSL2 ext4、CPU 0–7、release、初版保持、4人、256件、先読み16 KiB、処理前に最大180 µs収集。全6順列を2巡し、各観測合計、旧版、再オープン後の全値と方式別の組数を確認。更新/秒の中央値（最小–最大）、同一周の scan に対する倍率の中央値、他列も試行間中央値。

|行数|方式|更新/秒|倍率|p99 ms|公開回数|全走査|増分の組数|採用変更|
|---|---|---:|---:|---:|---:|---:|---:|---:|
|4|scan|2293 (1100–2719)|1.00×|3.58|64|256|0|0|
|4|delta|2245 (1531–2685)|1.00×|2.60|64|64|64|0|
|4|auto|2287 (2037–2651)|1.07×|2.80|64|151|35|5|
|4,096|scan|2085 (1361–2377)|1.00×|3.12|64|256|0|0|
|4,096|delta|2190 (919–2445)|1.03×|2.95|64|64|64|0|
|4,096|auto|2295 (1264–2531)|1.08×|2.97|64|79|59|1|
|65,536|scan|883 (781–932)|1.00×|6.79|64|256|0|0|
|65,536|delta|1551 (1285–1703)|1.70×|4.49|64|64|64|0|
|65,536|auto|1486 (1198–1617)|1.74×|5.03|64|79|59|1|

![集計方式と全走査回数](measurements/fold336.svg)・[108試行](measurements/fold336.csv)・[測定と作図](examples/range_fold.rs)。§333 の手順の fold を plan に変更する。

65,536行では auto が scan の883件/秒から1,486件/秒に改善。固定 delta の1,551件/秒には届かなかった。4行は各方式の変動幅が重なり、auto は採用変更が中央値5回で、小さな時間差に反応している可能性がある。今回は一定の区間を繰り返した測定。負荷変化への追従時間や選択の最適性は保証しない。

Lean の plannedSerial は置換則の前提で任意の方式列を選んだ場合の最終状態・応答列と逐次再計算の一致を示す。Rust はコスト逆転時の切り替え、定期試行、固定・自動選択の結果照合を含む対象422件成功、22除外。既存 Aeneas カーネルの再抽出一致。

### 337. 負荷変化と集計方式の切り替え

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/4c904149bb0d1086f53a4beb29abbf1dde50bb6b)。Claude と検討し、SummaryPlanner::stable を追加。方式ごとの直近の組の処理時間から中央50%の範囲を求め、重なれば現方式を優先する。統計的な信頼区間ではない。BeforeStaging で全依頼が既知なら、同一区間の連続がない組は再計算し、方式比較の標本に入れない。標本数と試行間隔は呼出側が選ぶ。§336 の表は更新/秒なので、大区間で速かったのは delta。Claude のレビューにあった逆の解釈は採用しなかった。

WSL2 ext4、CPU 0–7、release。初版を保持し、4人が各32回ずつ更新する負荷を5段階で連続実行。各回4人の開始を揃えた。最初は全員4行、次は全員65,536行、changing では各自が先頭から65,533〜65,536行の異なる区間を読み、その後65,536行、4行に戻る。段階ごとに受信側を再起動し、制御器は持ち越す。全640件の読取合計と最終状態、旧版を検査した。

先読み16 KiB、収集180 µs、試行間隔16組、stable は上下の四分位点を別の標本で比較できるよう各方式5組を保持。4方式を巡回・逆順で8回測定。更新/秒は中央値（最小–最大）、p99、全走査、増分処理を選んだ組数、採用変更回数も中央値。

|段階|方式|更新/秒|p99 ms|全走査|増分の組数|採用変更|
|---|---|---:|---:|---:|---:|---:|
|small|scan|2223 (1487–2516)|3.03|128|0|0|
|small|delta|2194 (1931–2340)|2.47|32|32|0|
|small|auto|2128 (1990–2537)|2.54|69.5|19.5|3.5|
|small|stable|2113 (1109–2644)|2.25|102.5|8.5|0.5|
|wide|scan|812 (724–858)|5.90|128|0|0|
|wide|delta|1524 (1284–1647)|3.57|32|32|0|
|wide|auto|1388 (1331–1632)|4.78|38|30|0|
|wide|stable|1251 (879–1449)|5.40|53|25|1|
|changing|scan|814 (776–873)|6.28|128|0|0|
|changing|delta|793 (648–883)|8.47|128|32|0|
|changing|auto|790 (674–876)|6.67|128|19|3|
|changing|stable|823 (670–881)|6.42|128|0|0|
|wide_again|scan|857 (775–884)|5.88|128|0|0|
|wide_again|delta|1547 (674–1655)|3.57|32|32|0|
|wide_again|auto|1419 (1121–1483)|5.60|39.5|29.5|1|
|wide_again|stable|1367 (1047–1574)|5.53|38|30|0|
|small_again|scan|2187 (1856–2488)|2.86|128|0|0|
|small_again|delta|2369 (1792–2653)|2.39|32|32|0|
|small_again|auto|2206 (1475–2586)|2.42|68|20|1.5|
|small_again|stable|2053 (1655–2482)|2.68|38|30|0|

![負荷変化と集計速度](measurements/phases337.svg)・[160区間の生データ](measurements/phases337.csv)・[測定](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/summary_phases.py)・[作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_summary_phases.py)

最初の4行では auto の採用変更3.5回に対して stable は0.5回。changing では全試行で増分処理を省けたが、毎回全区間を走査した。最初の大区間で stable は1,251件/秒で auto の1,388件/秒を下回った。最後の小区間でも増分の選択が残った。切り替え抑制と追従性にはトレードオフがあり、stable を既定にはしていない。

Lean の noIntervalHits と chooseByReuse で、隣接一致のない列では前回の集計を使えず、再計算へ変更しても結果が一致することを示した。速度予測の正しさは証明対象外。Rust 対象423件成功、22除外。既存 Aeneas カーネルの再抽出一致。再現時は release 版 summary_phases と出力 CSV を summary_phases.py に渡す。

### 338. 重なる範囲の両端だけを再集計する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/3930484bcf6db52a1854de7bccd9c062dd98deb3)。Claude と検討し、SummaryPlanner::with_sliding() を選択制で追加した。同一公開内の直前の区間と重なる場合、現在の未確定更新を含む木で、外れる両端を引いてから加わる両端を足す。境界の重複を除き、キーの加減算は不要。削除だけでも残りの集計が正しくなる演算に限定する。非交差なら全区間を再走査する。

§337 と同条件の WSL release、4クライアント、各段階128更新、順序を回転・反転して8反復。changing は65,536行の右端を0〜3行短縮。以下は中央値、括弧内は最小〜最大。全区間走査回数には端の部分走査と点検索を含めない。

|段階|方式|件/秒|p99 ms|全区間走査|増分グループ|切替|
|---|---|---:|---:|---:|---:|---:|
|changing|delta|800 (738–830)|6.47|128|32|0|
|changing|stable|815 (689–885)|5.99|128|0|0|
|changing|slide|1416 (1160–1547)|3.76|32|32|0|
|changing|stable-slide|1358 (843–1524)|5.55|38|30|0|

![5段階の更新性能](measurements/phases338.svg)・[全試行](measurements/phases338.csv)

固定増分で1.77倍。適応型でも1.67倍だが、最初の大区間では stable の1,275件/秒に対し stable-slide は1,182件/秒。重なりが小さいと端の処理が全走査を超え得る。機器一般の性能や他エンジンとの比較には外挿できない。測定・作図スクリプトの末尾に slide を指定して再現する。

Lean 4 の splitEdges・slideExact は分割と消去の法則、直前の集計の正しさを仮定して更新直前の再走査との一致を証明。Rust のループ全体の直接証明は対象外。既存 Aeneas カーネルの再抽出一致。Rust 対象423件成功、22除外。両端の移動、端点のみの交差、非交差、再オープンを検査した。

### 339. 重なり率と差分集計の損益分岐点

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/c0b9531568e115cc4b2217bb490de89cc494ec8c)。Claude と相談し、幅を65,536行に固定して両端を移動した。WSL release、密な131,072行、2クライアントが共通部分の別々のキーを各32回更新。初期版を保持し、各段階64応答の合計値の列と初期版、再オープン後の全行を照合した。方式の順序を反転して8反復。重なり率は概数で各実行内の段階順は固定。中央値と最小〜最大を示す。

|重なり%|方式|件/秒|p99 ms|全区間走査|増分グループ|切替|
|---|---|---:|---:|---:|---:|---:|
|95|delta|638 (398–675)|4.32|64|32|0|
|95|slide|760 (602–812)|3.60|32|32|0|
|75|delta|618 (316–696)|4.50|64|32|0|
|75|slide|665 (517–767)|4.52|32|32|0|
|60|delta|614 (397–679)|4.59|64|32|0|
|60|slide|590 (476–714)|4.97|32|32|0|
|50|delta|597 (410–650)|5.79|64|32|0|
|50|slide|609 (341–647)|5.58|32|32|0|
|40|delta|554 (473–633)|5.07|64|32|0|
|40|slide|568 (467–641)|4.59|32|32|0|
|25|delta|566 (472–626)|4.66|64|32|0|
|25|slide|557 (458–573)|4.74|32|32|0|
|5|delta|551 (408–628)|4.68|64|32|0|
|5|slide|518 (434–544)|5.01|32|32|0|

![重なり率別の更新性能](measurements/overlap339.svg)・[生データ](measurements/overlap339.csv)。§338の測定と作図の引数 slide を overlap に替える。

95%で約19%向上、5%で約6%低下。中間では優劣が反転し、試行間のばらつきも大きい。Lean 4 の fringeWork で、同幅の密な区間では重なりが半分を超えると差分の寄与行数が再集計より少なくなることを証明した。端点確認、ページ読み込み、点検索、同期の時間はこの式に含まれない。実測の境界は特定できず、50%での自動切り替えは導入しない。Rust 対象423件成功、22除外。既存 Aeneas カーネルの再抽出一致。

### 340. 5エンジン比較、初期版を保持した1,024行の範囲集計と更新

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/fa9adc0d56ff7eb53e8df742e6f9c2de59302349)。Claude と相談し、範囲幅をクライアント数から分離。全4,096行、4クライアントが各64回、1,024行の合計を読み自分のキーを1増やす。partition は連続した別々の区間、shared は先頭の同一区間。初期版を保持して同期確定応答まで計測し、合計値の列、初期版と再オープン後の全行を照合。WSL ネイティブ領域、CPU 0〜7、Rust release と C++ -O3。7構成の実行順を巡回し、負荷順を反転して各7反復。中央値と最小〜最大。再試行はアプリ側で数えた回数。

|負荷 / 構成|件/秒|p99 ms|再試行/256件|
|---|---:|---:|---:|
|partition / persist|555 (534–629)|15.7|0|
|partition / grouped|2254 (1548–2323)|2.8|0|
|partition / ordered|2081 (1676–2360)|3.2|0|
|partition / sqlite-wal|614 (374–633)|105.9|0|
|partition / lmdb|595 (523–639)|125.9|0|
|partition / redb|742 (677–789)|59.2|0|
|partition / rocksdb|400 (372–549)|18.1|0|
|shared / persist|496 (338–617)|60.5|303|
|shared / grouped|533 (499–562)|38.4|352|
|shared / ordered|2041 (1599–2714)|3.6|0|
|shared / sqlite-wal|559 (321–723)|105.8|0|
|shared / lmdb|568 (508–655)|152.1|0|
|shared / redb|739 (658–844)|71.6|0|
|shared / rocksdb|234 (210–261)|307.6|357|

![初期版保持下の範囲更新](measurements/range340.svg)・[98試行](measurements/range340.csv)。range_engines.py の Rust・C++ 実行ファイルと出力先の後、plot_pin_engines.py の引数にそれぞれ wide を指定。

persist は履歴検証、grouped はグループ検証と確定、ordered はサーバー内で順序付けた更新専用命令。ordered は最大180µsの事前収集と同一区間の差分集計、OSページ4枚分の先読みを使用。共有時は grouped の再試行352回が ordered で0回になり、観測した速度は約3.83倍。分割時は grouped が最高。共有時の通常の履歴検証は redb を下回る。

各方式の同期回数、ロック待機、集計の実装は異なる。SQLite と redb は行を一時配列に取り出し、LMDB は点読みの反復、RocksDB は全対象キーを GetForUpdate で検証する。密な既存キー限定で挿入なし。専用命令の性能を一般の対話型トランザクションに適用できない。単一機での短期測定で、個々の最適化の因果効果は分離していない。

Lean 4 の sharedCoverage と laneSeparation で共有範囲の対象包含と分割範囲の非交差・上限を証明。既存の順序実行・グループ確定証明を再検査。各DB実装の同値性は証明対象外。Rust 対象423件成功、22除外。既存 Aeneas カーネルの再抽出一致。

### 341. 更新区間だけの同期呼び出しを比較

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/88e9aefff66d28078c33cd3abbd063dc20c07228)。Claude の提案で§340と同じ初期版保持・4クライアント・幅1,024行・256更新について、初期化と再オープンを除外した。WSL release、CPU 0–7、strace --seccomp-bpf -ff -ttt で全スレッドを追跡。開始バリア解放直前から全クライアントの終了までに呼び出した明示的同期を集計。各3試行の中央値と合計の最小–最大。観測した同期はすべて成功し、msync と sync_file_range は0回。全試行で結果、保持した初期版、再オープン後の内容を照合。

|負荷 / 構成|fsync|fdatasync|合計|
|---|---:|---:|---:|
|partition / history|256|256|512 (512–512)|
|partition / grouped|128|128|256 (246–256)|
|partition / ordered-range|67|67|134 (132–144)|
|partition / sqlite-wal|261|0|261 (261–261)|
|partition / lmdb|0|256|256 (256–256)|
|partition / redb|0|261|261 (261–261)|
|partition / rocksdb|0|256|256 (256–256)|
|shared / history|256|256|512 (512–512)|
|shared / grouped|256|256|512 (512–512)|
|shared / ordered-range|65|65|130 (130–138)|
|shared / sqlite-wal|261|0|261 (261–261)|
|shared / lmdb|0|256|256 (256–256)|
|shared / redb|0|261|261 (261–261)|
|shared / rocksdb|0|256|256 (256–256)|

![更新中の明示的同期](measurements/sync341.svg)・[42試行](measurements/sync341.csv)。strace を PATH に置いて range_engines.py の wide を audit に替え、plot_sync.py で作図。

共有時の grouped は履歴検証単独と同じ512回。順序実行は130回で、同じ確定に複数更新をまとめる効果が見える。分割時の grouped は246〜256回。追跡が待ち時間とグループ形成を変えるため、§340の非追跡試行の同期回数や速度差の内訳としては使えない。

LMDB では同期フラグ付きの openat も観測した。CSV の sync_opens は準備・再オープンを含む O_SYNC または O_DSYNC 指定の呼び出し数で、pwrite64 は更新区間内の全ファイルへの呼び出し数。両者の対応は未特定。表は同期書き込みやデバイスの実フラッシュ回数、停電耐性の順位を示さない。耐久性設定の変更なし。Rust 対象423件成功、22除外。既存の Lean 4 同期・確定証明と Aeneas カーネルの再抽出一致を確認。トレース自体は形式証明の対象外。

### 342. 集計方法を変えた5エンジン比較

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/52cf9946f4d28a7e44e2df58a5565e06f4f7ae56)。Claude と検討し、§340 と同じ4,096行、初期版保持、4クライアント、幅1,024行、256件の同期更新を再測定した。WSL ネイティブ領域、CPU 0–7、Rust release、C++ -O3。各8反復でエンジン順を巡回し、共有・分割の順を交互に、比較ペアの順を2反復ごとに反転した。中央値と最小〜最大。全試行で集計応答、初期版、再オープン後の全行を検査した。

末尾 stream は LMDB の連続カーソル、SQLite の SQL 内集計、redb の逐次集計。SQLite は BEGIN IMMEDIATE 内で行数・合計・対象値をまとめて取得する。RocksDB は既存キーへの競合検出を維持するため GetForUpdate を継続。同期設定の変更なし。

|負荷 / 構成|件/秒|p99 ms|外部再試行/256件|
|---|---:|---:|---:|
|partition / persist|535 (352–620)|25.2|0|
|partition / grouped|2076 (456–2386)|3.0|0|
|partition / ordered|2181 (415–2524)|2.7|0|
|partition / sqlite-wal|603 (503–636)|105.4|0|
|partition / sqlite-wal-stream|623 (459–632)|105.5|0|
|partition / lmdb|564 (107–661)|126.7|0|
|partition / lmdb-stream|606 (123–675)|103.0|0|
|partition / redb|669 (157–786)|62.8|0|
|partition / redb-stream|654 (151–749)|81.7|0|
|partition / rocksdb|442 (157–482)|17.5|0|
|shared / persist|504 (319–595)|59.9|287.5|
|shared / grouped|522 (120–585)|41.0|352.5|
|shared / ordered|2155 (521–2568)|3.2|0|
|shared / sqlite-wal|611 (470–628)|105.3|0|
|shared / sqlite-wal-stream|616 (400–694)|106.9|0|
|shared / lmdb|564 (124–614)|126.2|0|
|shared / lmdb-stream|608 (290–657)|158.8|0|
|shared / redb|708 (171–801)|68.8|0|
|shared / redb-stream|690 (170–819)|64.2|0|
|shared / rocksdb|245 (117–286)|313.4|357|

![集計経路ごとの比較](measurements/range342.svg)・[全160試行](measurements/range342.csv)。range_engines.py と plot_pin_engines.py の wide を stream に替えて実行する。

同じ反復の従来時間÷変更後時間の中央値は、分割・共有の順に LMDB が1.05倍・1.06倍、SQLite が1.01倍・0.99倍、redb が0.99倍・0.98倍。LMDB の改善は各5/8組に留まる。最後の反復で複数のエンジンが大きく減速し、除外せず掲載した。小差の優劣は確定できない。

共有時の persist の汎用グループ検証は専用の順序実行より再試行が多く、処理量にも差が残る。共有区間内でも各クライアントの更新キーは異なる。合計の読み取りが互いの更新と競合する。外部再試行にはロック待ちが含まれず、グループ確定の同期回数も異なる。

Lean 4 の statsTotals・statsLookup で自然数の逐次集計が行数・合計・一意な対象値を保つことを証明。DB固有の実装とI/Oは対象外。Rust 対象423件成功、22除外。既存 Aeneas カーネル再抽出一致。

### 343. MVCC 開始前の競合待ちと上位遅延

[実験実装](https://github.com/YoshiakiNishimura/persist-collections/commit/81912f4f1b12079ec2fb3f1543e3957df4220b49)。Claude と検討し、スナップショット取得前に読み取り区間と更新キーを申告する方式をベンチ内で試した。先行する実行中・待機中の要求に対して、同じ更新キーか、一方の更新キーが他方の読み取り区間に入る場合だけ待つ。許可は確定応答または失敗まで保持する。プロセス内限定で既存の MVCC 検証と同期を維持した。共有時も更新キーは各自異なるが、全員が同一区間の合計を読む。

§342 と同じ WSL release、CPU 0–7、初期版を保持し4クライアントが幅1,024行を集計して各64回更新。待機を含めて測定し、各試行で合計列、初期版、再オープン後の全行を照合した。8反復で負荷順を交互にし、gate 有無の順を2反復ごとに反転。中央値と最小〜最大を掲載。各比は同じ反復での gate あり÷なしの中央値。

|負荷 / 構成|件/秒|速度比|p99 ms|p99比|再試行/256件|
|---|---:|---:|---:|---:|---:|
|partition / history|129 (115–635)|1.00|72.3|1.00|0|
|partition / history-gate|129 (124–613)|1.00|71.2|0.92|0|
|partition / grouped|482 (403–2247)|1.00|22.0|1.00|0|
|partition / grouped-gate|474 (343–2181)|0.89|21.9|1.14|0|
|shared / history|125 (111–563)|1.00|182.2|1.00|338.5|
|shared / history-gate|123 (102–606)|1.04|64.8|0.30|0|
|shared / grouped|128 (105–476)|1.00|149.1|1.00|383.5|
|shared / grouped-gate|120 (111–486)|0.95|52.4|0.39|0|

![開始前待機の効果](measurements/admission343.svg)・[64試行](measurements/admission343.csv)。range_engines.py の最終引数に admission を指定し、plot_admission.py で作図する。

共有負荷では両方式とも8組すべてで p99 が短縮し、外部再試行は全件ゼロ。待機によって同一区間の読み直しを避けられた一方、同時実行できる要求も減り、処理量の安定した改善は見られなかった。分割時の grouped は速度比0.89。測定途中から複数方式の処理量が大きく変わったため、過去の絶対値とは直接比較しない。現段階ではライブラリの既定動作も公開 API も変更していない。

Lean 4 の admittedIndependent で、先行要求を追い越せるとき、申告通りの単一キー更新が相互の範囲観測を変えず、更新順序を交換できることを証明。待機の終了や実装全体は証明対象外。先行待機者の追い越し防止とパニック時の解放を含む Rust 425件成功、22除外。既存 Aeneas カーネル再抽出一致。

### 344. 開始前待機の並行数・範囲幅と確定グループ数

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/9452439e70b3e883b2b942f28d14f0491c2c8070)。Claude と検討し、§343 の grouped に限って並行数と読み取り幅を変えた。初期版を保持し、WSL release、CPU 0–7、256件の同期更新。総行数は並行数×幅。各条件6組で開始前待機の有無を交互に入れ替え、初期版・集計応答・再オープン後の全行と確定世代数を照合した。速度と p99 は各組のあり÷なしの中央値（最小–最大）。再試行と確定数は試行中央値の変化。待機は一度以上条件変数で待った要求数、最大は実行中を含む列長の最大値、比較は先行要求との競合判定の総回数で、いずれも待機方式の中央値。

|並行数 / 幅 / 負荷|速度比|p99 比|再試行|確定数|待機|最大|比較|
|---|---:|---:|---:|---:|---:|---:|---:|
|4 / 64 / partition|1.03 (0.89–1.26)|1.21 (0.74–5.50)|0→0|64→64|0|4|751|
|4 / 64 / shared|0.90 (0.68–1.20)|0.36 (0.21–0.50)|324.5→0|256→256|255|4|762|
|4 / 1024 / partition|1.02 (0.93–1.17)|0.89 (0.70–1.01)|0→0|64→64|0|4|750.5|
|4 / 1024 / shared|0.88 (0.77–0.97)|0.50 (0.26–0.79)|338.5→0|256→256|255|4|762|
|8 / 64 / partition|1.12 (0.89–1.29)|0.58 (0.20–1.46)|0→0|33→33|0|8|1732.5|
|8 / 64 / shared|0.88 (0.80–0.96)|0.30 (0.22–0.33)|667→0|256→256|255|8|1764|
|8 / 1024 / partition|0.92 (0.88–1.18)|1.06 (0.80–1.69)|0→0|40→40|0|8|1726|
|8 / 1024 / shared|0.94 (0.57–1.03)|0.29 (0.20–1.48)|687.5→0|256→256|255|8|1764|

![開始前待機の効果](measurements/admission344.svg)・[96試行と確定サイズ分布](measurements/admission344.csv)。admission_sweep.py に release の contend と出力CSVを渡し、plot_admission_sweep.py で作図。

共有時の p99 比の中央値は0.29〜0.50。再試行を解消しても全件が単独確定で、速度比は0.88〜0.94にとどまる。8並行・幅1,024では p99 が悪化した試行もある。分割時は待機ゼロ。比較回数だけではキュー処理の時間は特定できない。開始前待機が競合を抑えると、直前の競合を使う収集制御が待機を省けなくなる可能性があり、次の比較で切り分ける。試作は引き続きベンチ内に限定する。

Lean 4 の eraseAdmission と admissionSerial で、待機・検証不合格など状態を変更しないイベントを取り除いても、検証済みの公開列は直列実行と一致することを証明。キュー実装の進行保証や結果不明の公開は対象外。Rust 425件成功、22除外。既存 Aeneas カーネルの再抽出一致。

### 345. 開始前の待機をグループ収集に通知する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/04d472981c0af1f8cdf7c5d029d7c5f98b242928)。Claude と検討し、CowTransactionInbox::serve_with_admission を選択肢に追加した。ローカルの累積待機件数をグループ先頭で観測し、前回から変化していれば到着済みの要求だけを収集する。初回と変化のない回は既存の収集ポリシーに従う。通知はヒントであり、コミット時の検証、同期、結果不明時の応答は従来通り。待機キュー自体はベンチ内の試作。

両条件とも開始前待機あり。対照はカウンタを読んで常に0を返し、変更後は実測値を返す。§344 と同じ WSL release、CPU 0–7、4または8並行、初期版保持、各256更新、収集上限180µs。順序を交互に変えて6組。速度・p99 は通知あり÷なしの中央値（最小〜最大）。収集時間は先頭要求の受信後から後続収集終了までの累計で、待ち以外の処理も含む。矢印は試行中央値の変化。

|並行数 / 幅 / 負荷|速度比|p99 比|累計収集 ms|確定数|
|---|---:|---:|---:|---:|
|4 / 64 / partition|0.96 (0.82–1.17)|1.15 (0.89–1.69)|3.73→3.88|64→64|
|4 / 64 / shared|1.13 (1.02–1.19)|1.01 (0.52–1.77)|64.33→0.36|256→256|
|4 / 1024 / partition|1.11 (0.94–1.49)|0.44 (0.19–0.96)|6.97→6.30|65→64|
|4 / 1024 / shared|1.17 (0.79–1.52)|1.06 (0.59–1.58)|66.07→0.36|256→256|
|8 / 64 / partition|1.03 (0.88–1.36)|0.83 (0.18–1.31)|4.46→4.45|33→33|
|8 / 64 / shared|1.19 (1.12–1.90)|0.81 (0.23–1.50)|64.84→0.35|256→256|
|8 / 1024 / partition|0.96 (0.84–1.11)|1.07 (0.73–3.56)|8.74→8.04|43.5→41|
|8 / 1024 / shared|1.15 (1.05–1.22)|1.15 (0.68–1.67)|64.50→0.34|256→256|

![待機通知の影響](measurements/admission345.svg)・[96試行](measurements/admission345.csv)。admission_sweep.py の最終引数と plot_admission_sweep.py の引数に feedback を指定。

共有時は単独確定256回のまま累計収集時間が約64〜66msから0.34〜0.36msに短縮し、速度比の中央値は1.13〜1.19。p99 は一貫して改善していない。分割時の速度比は全条件で最小〜最大が1をまたいだ。全試行で外部再試行ゼロ、応答列と初期版・再オープン後の全行を照合した。開始前待機なしとの直接比較はこの試験に含まない。

Lean 4 の admissionBound で待機予算の上限、feedbackSerial で受理済みのプログラム列が同じなら検証済みのグループ分けによらず最終状態が一致することを確認。競合による受理列の変化や実時間は保証しない。通知値を毎回変えても古い範囲観測の確定が拒否されるテストを含め Rust 427件成功、22除外。既存 Aeneas カーネルの再抽出一致。

### 346. 開始前待機・待機通知・範囲走査を独立に比較

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/81939711fe30b7fa1ae17d5cfdb25fc78fe2f46d)。Claude と検討し、グループ検証を使う MVCC で開始前待機なし（none）、待機のみ（gate）、待機と収集への通知（feedback）を比較した。走査は Vec への取り出し（vec）、先読みなしの逐次集計（direct）、既定16 KiB先読みの逐次集計（default）。集計状態は再試行のたびに初期化する。待機キューはベンチ内の試作。

WSL release、CPU 0–7、初期版保持、4,096行、4並行、幅1,024、各256同期更新。18条件の順序を乱数で決め、次の反復で反転する組を5回実行。応答列、初期版、再オープン後の値、確定グループの件数を検査した。値は中央値、丸括弧は最小〜最大。各負荷の none / vec を基準とした同一反復内の比の中央値を掲載。角括弧は5組から復元抽出する全3,125通りのブートストラップ中央95%区間。独立な組が少なく、p99 は各試行256標本のため特に不確か。

|負荷 / 開始制御 / 走査|件/秒|速度比|p99 ms|p99 比|再試行|
|---|---:|---:|---:|---:|---:|
|partition / none / vec|1864 (655–2175)|1.00 [1.00, 1.00]|5.7|1.00 [1.00, 1.00]|0|
|partition / none / direct|1920 (1304–2252)|1.06 [1.00, 1.06]|4.9|0.88 [0.40, 1.16]|0|
|partition / none / default|2026 (1784–2363)|1.10 [1.08, 1.13]|3.1|0.64 [0.20, 1.66]|0|
|partition / gate / vec|2018 (1435–2276)|1.09 [0.93, 1.30]|3.2|0.58 [0.36, 1.20]|0|
|partition / gate / direct|1772 (993–2251)|1.03 [0.73, 1.06]|3.3|0.96 [0.30, 1.00]|0|
|partition / gate / default|2224 (2024–2400)|1.15 [1.05, 1.30]|2.9|0.72 [0.20, 1.32]|0|
|partition / feedback / vec|2031 (1549–2391)|1.06 [1.01, 1.34]|3.4|0.96 [0.37, 1.23]|0|
|partition / feedback / direct|2077 (896–2434)|1.09 [1.02, 1.31]|3.1|0.94 [0.20, 1.13]|0|
|partition / feedback / default|2013 (1120–2416)|1.11 [0.97, 1.30]|4.2|0.86 [0.41, 1.79]|0|
|shared / none / vec|522 (333–582)|1.00 [1.00, 1.00]|39.7|1.00 [1.00, 1.00]|344|
|shared / none / direct|529 (497–569)|1.00 [0.97, 1.08]|41.1|1.02 [0.92, 1.08]|346|
|shared / none / default|535 (492–598)|1.04 [0.99, 1.08]|42.5|1.10 [0.98, 1.28]|336.5|
|shared / gate / vec|440 (323–490)|0.83 [0.74, 0.92]|19.4|0.50 [0.41, 0.62]|0|
|shared / gate / direct|460 (358–495)|0.88 [0.83, 0.91]|15.8|0.43 [0.38, 0.50]|0|
|shared / gate / default|480 (334–495)|0.92 [0.90, 0.95]|19.1|0.41 [0.31, 0.52]|0|
|shared / feedback / vec|545 (369–613)|1.07 [1.06, 1.12]|14.7|0.35 [0.34, 0.36]|0|
|shared / feedback / direct|543 (487–611)|1.04 [1.00, 1.11]|15.8|0.38 [0.33, 0.44]|0|
|shared / feedback / default|537 (500–578)|1.09 [1.07, 1.09]|16.5|0.38 [0.28, 0.43]|0|

![3方式と3走査の比較](measurements/factorial346.svg)・[180試行](measurements/factorial346.csv)。admission_factorial.py に release の contend と出力CSVを渡し、plot_admission_factorial.py で作図。

共有時の vec は待機だけで速度比0.83、通知を加えると1.07。後者の p99 は39.7msから14.7ms、再試行中央値は344回から0回。分割時の p99 はばらつきが大きい。逐次集計の速度優位は一貫せず、割り当て量やピークメモリは今回測定していない。全体の既定戦略は変更しない。

Lean 4 の chunkedStats で同じ順序の走査列を分割しても集計が変わらないことを証明。途中で走査を止めても未訪問の区間に対する挿入・削除が確定時に競合になるテストを追加。Rust 対象428件成功、22除外。既存 Aeneas カーネルの再抽出一致。実測速度やスケジューラ自体は証明範囲外。

### 347. 開始前の競合調整を公開 API に移行

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/469b69df12f80ea83e43dba2c311ed566be001fb)。Claude と設計を確認し、試作を admission::Admission に移した。利用は任意。読み取り区間と更新キーの組を enter に渡し、許可を得てから新しいトランザクションを開始する。先行する競合要求が待機中でも追い越さず、独立な要求は進める。許可はスレッド間で移動できない。再入を拒否し、比較中のパニックでも登録を解除する。blocked は待機を経て許可された要求の累計で、serve_with_admission に通知できる。既存の競合検証・永続化保証は変更なし。

§346 の全条件を公開 API で再測定。WSL release、CPU 0–7、4並行、4,096行の初期版を保持、幅1,024の範囲集計と256更新。10反復で各試行の応答・初期版・再オープン後の値・確定件数を照合。中央値と最小〜最大、同じ反復の none / vec に対する比の中央値と反転順5組のブートストラップ中央95%区間を示す。試行数が少なく、特に p99 の推定には幅がある。

|負荷 / 開始制御 / 走査|件/秒|速度比|p99 ms|p99 比|再試行|
|---|---:|---:|---:|---:|---:|
|partition / none / vec|1940 (1682–2368)|1.00 [1.00, 1.00]|3.4|1.00 [1.00, 1.00]|0|
|partition / none / direct|1957 (1239–2214)|0.99 [0.90, 1.17]|3.7|1.14 [0.91, 1.57]|0|
|partition / none / default|2084 (1545–2333)|1.06 [0.97, 1.09]|3.4|0.99 [0.78, 1.46]|0|
|partition / gate / vec|2074 (1320–2410)|0.99 [0.93, 1.07]|3.2|1.25 [1.07, 1.41]|0|
|partition / gate / direct|1995 (1678–2069)|0.99 [0.95, 1.12]|3.1|0.99 [0.73, 1.09]|0|
|partition / gate / default|2126 (1234–2491)|1.05 [1.00, 1.10]|3.0|0.91 [0.86, 1.31]|0|
|partition / feedback / vec|2008 (1581–2145)|0.98 [0.91, 1.16]|4.1|1.14 [1.07, 1.41]|0|
|partition / feedback / direct|1864 (1662–2312)|0.99 [0.90, 1.02]|3.3|1.18 [0.98, 2.37]|0|
|partition / feedback / default|2136 (1482–2336)|1.09 [1.02, 1.22]|2.8|0.82 [0.78, 0.96]|0|
|shared / none / vec|516 (302–568)|1.00 [1.00, 1.00]|45.9|1.00 [1.00, 1.00]|349.5|
|shared / none / direct|517 (370–586)|1.01 [0.75, 1.63]|41.2|0.88 [0.56, 1.31]|355|
|shared / none / default|528 (343–582)|1.02 [0.99, 1.56]|41.7|0.83 [0.75, 0.90]|342.5|
|shared / gate / vec|475 (367–495)|0.94 [0.86, 1.23]|15.6|0.32 [0.27, 0.39]|0|
|shared / gate / direct|426 (396–491)|0.89 [0.77, 1.13]|19.5|0.35 [0.27, 0.52]|0|
|shared / gate / default|476 (411–495)|0.91 [0.88, 1.36]|19.2|0.34 [0.29, 0.49]|0|
|shared / feedback / vec|526 (471–565)|1.09 [0.88, 1.48]|18.4|0.29 [0.27, 0.35]|0|
|shared / feedback / direct|505 (347–590)|1.05 [0.75, 1.44]|19.2|0.33 [0.25, 0.59]|0|
|shared / feedback / default|551 (509–594)|1.11 [1.05, 1.53]|17.6|0.30 [0.25, 0.35]|0|

![公開 API の再測定](measurements/factorial347.svg)・[180試行](measurements/factorial347.csv)。admission_factorial.py で測定し plot_admission_factorial.py public で作図。

共有範囲の vec で feedback は p99 が45.9msから18.4ms、再試行中央値は349.5回から0回。速度比の区間は1を含む。分割時は p99 が3.4msから4.1msに増えた。既定では使わず、競合する書き手の上位遅延を優先するときの選択肢とする。待機列は線形走査で、他プロセスや申告外の競合は防げない。

Lean 4 の releaseEligible と noOvertake で、先行要求の取り消しが後続の実行可能性を損なわず、競合する先行要求を追い越せないことをモデル上で証明。スレッドの進行やパニック処理は証明対象外。Rust 430件と使用例1件が成功、22件除外。既存 Aeneas カーネルの再抽出一致。

### 348. 単件同期更新の前後で旧版と新版を同時に読む

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/4688c5ca2e75f2f55aa826d5df3ea123e4544e77)。Claude と相談して単独書き手の混合負荷を追加した。16,384行をゼロで初期化し、互いに重ならない128区画の先頭を順に更新する。各サイクルで旧版を固定して対象キーを読み、1件を同期確定する。新版を取得し、新旧それぞれで同じキーを点検索して16行または128行の範囲を読む。旧版の0、新版の1、全範囲のキー順と値、再オープン後の全行を照合した。

WSL ネイティブ領域、CPU 0–7、Rust release、C++ -O3。6構成を巡回・反転して各12試行。pc は COW の通常確定、inline は履歴を OS ページサイズまで埋め込む設定。両者とも AnchorSync::Data、読み取りキャッシュ無効。SQLite は WAL + FULL、redb は Immediate、LMDB は標準同期と MDB_NOTLS、RocksDB は sync。測定中にクラッシュは発生させていない。

処理量は128サイクルの計測時間合計から算出。初期ロード、範囲の答え合わせ、再オープンは処理量から除外。固定は最初の点検索込み、確定は書き込み開始から成功応答まで、読取は新版取得から両版の点・範囲検索と解放まで。各段階は試行内平均の中央値。p99 は試行内のサイクル時間の99パーセンタイルの中央値。再開はハンドルを開く時間だけで遅延初期化は含まない。

|行数 / 構成|サイクル/秒（最小–最大）|p99 ms|固定 µs|確定 µs|読取 µs|再開 ms|
|---|---:|---:|---:|---:|---:|---:|
|16 / pc|599 (443–637)|2.94|10.2|1622.6|36.8|0.01|
|16 / inline|607 (401–712)|2.86|9.9|1602.2|35.5|0.01|
|16 / sqlite|852 (583–1028)|1.85|11.3|1141.3|25.2|0.04|
|16 / lmdb|994 (750–1270)|2.13|0.9|1001.2|3.7|0.11|
|16 / redb|1705 (1158–1851)|1.23|1.4|575.1|9.8|0.54|
|16 / rocksdb|924 (707–1023)|1.78|3.7|1052.0|26.8|19.68|
|128 / pc|616 (283–674)|2.70|10.4|1568.8|46.1|0.01|
|128 / inline|586 (363–633)|2.81|10.2|1651.8|46.0|0.01|
|128 / sqlite|785 (656–1026)|2.02|10.9|1215.2|47.7|0.04|
|128 / lmdb|923 (529–1204)|2.23|0.9|1076.7|6.8|0.10|
|128 / redb|1564 (1131–1755)|1.42|1.5|612.4|25.1|0.55|
|128 / rocksdb|843 (553–988)|2.28|4.0|1111.6|72.8|19.68|

![新旧版混合負荷](measurements/pinned348.svg)・[18,432サイクルの生データ](measurements/pinned348.csv)。pinned_mix.py に five、five_native、出力CSVを渡して実行し、plot_pinned_mix.py で集計する。

128行で pc は616サイクル/秒、redb は1,564。確定はそれぞれ1,569µsと612µs、読取は46µsと25µs。今回の差は主に単件確定で生じており、読み取りの高速化だけでは埋まらない。各エンジンのデータ表現・キャッシュ・物理同期回数は異なる。単一マシンの短期測定であり、故障保証や他の機器での速度を比較するものではない。

Lean 4 の pinnedPermutation と pinnedViews で区画の一巡と更新前後の論理的な範囲の値を確認した。各エンジンの実装自体は証明対象外。Rust 430件と使用例1件成功、22件除外。既存 Aeneas カーネル再抽出一致。

### 349. RedoTree の旧版を固定して同期更新を比較

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/329c4793ff9a479c4d076feef1ab346b91ceaa56)。Claude と設計を検討し、Linux 向け RedoTree に read_session を追加した。取得時点の基底木を固定し、保留中の各キーの最新値を複製する。get は保留分を優先し、range は両端を含めて既存の順序付きマージを使う。ビューごとに保留キーと値の複製費用が生じる。ログのバイト上限はプロセス全体のメモリ上限ではない。

§348 と同じ WSL release、CPU 0–7、各試行128回の単件同期確定、旧版・新版の点と範囲の照合、再オープン後の全件検査。6構成を巡回・反転して各12試行。redo32 と redo128 はそれぞれ32件、128件ごとに旧版保持中の明示的チェックポイントを確定時間に含め、最後の保留分はゼロ。replay は128件の同期済みログを残し、再オープンで再生。ログ上限は64 KiB。固定時間は複製と最初の点検索を含む。p99 と最大は各試行で求めた値の中央値。他の時間列は§348と同じ。

|行数 / 構成|サイクル/秒（最小–最大）|p99 ms|最大 ms|固定 µs|確定 µs|読取 µs|再開 ms|
|---|---:|---:|---:|---:|---:|---:|---:|
|16 / pc|626 (314–699)|2.57|2.93|10.0|1554.7|34.5|0.01|
|16 / redo32|799 (644–944)|5.01|5.58|14.4|1186.6|42.2|1.02|
|16 / redo128|831 (736–1035)|2.28|5.63|14.5|1148.1|46.0|1.15|
|16 / replay|942 (783–1124)|1.80|2.17|14.6|1007.2|43.3|1.00|
|16 / lmdb|988 (790–1249)|1.86|1.99|0.9|1007.3|3.9|0.10|
|16 / redb|1635 (1263–1799)|1.33|1.49|1.3|600.0|9.6|0.51|
|128 / pc|563 (477–690)|2.73|3.11|11.4|1715.2|49.0|0.01|
|128 / redo32|763 (426–937)|5.20|6.12|13.8|1246.4|52.5|1.20|
|128 / redo128|891 (448–978)|2.25|4.95|15.3|1047.5|59.0|1.16|
|128 / replay|866 (696–1031)|1.78|2.38|16.3|1075.6|62.5|1.14|
|128 / lmdb|991 (497–1136)|2.19|2.62|0.9|1001.9|6.4|0.10|
|128 / redb|1622 (1276–1852)|1.50|1.59|1.4|591.2|24.4|0.56|

![旧版保持時の確定と読取](measurements/pinned349.svg)・[18,432サイクルの生データ](measurements/pinned349.csv)。pinned_mix.py と plot_pinned_mix.py の末尾に redo を指定する。

128行では pc の563回/秒に対し redo128 は891回/秒（中央値同士で1.58倍）。確定は1,715µsから1,048µsに短縮。最大遅延の中央値は3.11msから4.95msに増えた。128件中1回だけのチェックポイントは p99 では見落とし得る。単一所有者・既存キーへの無条件更新に限定した比較で、複数書き手の MVCC 性能には換算できない。

Lean 4 の frozenViews と frozenRange で旧版の範囲とログ適用結果の一致、チェックポイント前後での論理状態の一致、整列済みマージの正しさをモデル上で確認。Rust では自動切り替え、明示的チェックポイント、書き手破棄と再開、境界・重複、子プロセス強制終了後の再生を検査。431件と使用例1件成功、22件除外。既存 Aeneas カーネル再抽出一致。OS のページ固定機構や電源断そのものは直接証明していない。

### 350. バックグラウンドのチェックポイント中にも旧版を読む

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/8f0535ef4bbc760c5a498ae28668c68a37b39f13)。Claude と設計を検討し、Linux の PipelinedRedo に read_session を追加した。公開中は切り替わるルートを再取得せず、固定済みの基底版のロックを複製する。読み取り位置の競合を防ぐためページファイルは独立に開く。封印済みの変更に現在の変更を重ね、キーごとの最新値をビューが所有する。既存の型のスレッド間移動条件を変えないため、今回は共有マップ化を見送った。各ビューで最大2区間分のキーと値を複製する。

§349 と同じ WSL release、CPU 0–7、単件同期更新128件、旧版・新版と再オープン後の全行を検査。各構成12反復、実行順は巡回・反転。pipe32 は32キーで区間を切り替え、前区間を別スレッドで公開する。prepared は次のログファイルを事前作成する。いずれも最後の更新時間に明示的な checkpoint の完了待ちを含む。各時間列は§349と同じ。最大値も試行間の中央値。

|行数 / 構成|サイクル/秒（最小–最大）|p99 ms|最大 ms|固定 µs|確定 µs|読取 µs|再開 ms|
|---|---:|---:|---:|---:|---:|---:|---:|
|16 / pc|618 (386–730)|2.47|2.56|9.4|1574.0|34.3|0.01|
|16 / redo32|782 (654–949)|5.46|6.22|14.5|1224.3|45.4|1.16|
|16 / pipe32|806 (659–969)|3.53|4.88|10.9|1193.4|39.5|1.17|
|16 / prepared32|799 (644–973)|2.73|4.94|10.1|1202.7|40.5|3.27|
|16 / prepared64|808 (682–1063)|2.85|5.31|10.5|1187.8|38.8|3.80|
|16 / redo128|836 (680–1053)|2.48|5.69|15.1|1131.0|47.7|1.17|
|128 / pc|609 (339–684)|2.89|4.31|10.4|1586.1|46.9|0.01|
|128 / redo32|770 (643–1005)|5.04|6.48|15.2|1226.8|59.3|1.10|
|128 / pipe32|789 (670–878)|2.97|4.82|10.2|1200.3|53.7|1.09|
|128 / prepared32|767 (630–941)|3.32|5.28|9.7|1240.8|53.8|3.40|
|128 / prepared64|819 (629–960)|2.69|5.18|11.9|1150.7|56.5|3.47|
|128 / redo128|842 (426–989)|2.18|4.78|14.8|1113.4|56.3|1.08|

![同期公開と並行公開](measurements/pinned350.svg)・[18,432サイクルの生データ](measurements/pinned350.csv)。pinned_mix.py と plot_pinned_mix.py の末尾に pipeline を指定する。

128行で redo32 から pipe32 に移ると p99 は5.04msから2.97ms、最大は6.48msから4.82ms。処理量は770回/秒と789回/秒で試行範囲が重なる。prepared32 の再開は3.40msと pipe32 の1.09msより長い。区間切り替えに備えた事前作成の効果は一律ではない。同期公開は32件目、並行公開は次の書き込み時に切り替えるので、個々の内部処理時間やワーカー待ち時間をこの差から特定できない。

Lean 4 の pinnedPipelineRecovery は同じログ接頭辞に対し、旧区間の公開後にのみその区間を破棄する前提で、固定した範囲と復旧後の論理範囲の一致を示す。ファイル記述子の寿命や OS のロック実装は対象外。並行走査、複数回の区間切り替え、書き手の再開、子プロセス終了後の復旧を含め Rust 432件と使用例1件成功、22件除外。既存 Aeneas カーネル再抽出一致。

### 351. 大きな値を持つ複数のビューで封印済み区間を共有する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/a495bd05ae2ed8f41b4c9e3af67d06a405d8ad80)。Claude と検討し、既存型の Send 条件を維持するため、任意の RedoLayerCache と PipelinedRedo::shared_read_session を追加した。封印ごとに一意の識別用オブジェクトを作り、キャッシュと書き手が同じオブジェクトを指す場合だけ複製済みの封印層を共有する。パスや世代番号が同じでも別のオープンや別ストアの内容は使わない。現在の書き込みは各ビューが個別に複製する。既存の read_session は従来通り独立に複製する。

WSL release、CPU 0–7、各試行を別プロセスで起動。32キー封印後、現在の2キーに上書きと追加を含め、同じ版のビューを1・8・32個保持。各組で実行順を反転して6反復。全ビュー取得後に再更新とチェックポイントを行い、旧版の点・16行範囲・追加キーと再オープン後の全行を照合した。各列は試行間中央値。取得は初回を含めた1ビューあたり平均と最小〜最大。読取は点と16行範囲を含み、解放はキャッシュ破棄込み。RSS は取得完了時のプロセス常駐量で、書き手・ワーカーなどを含む。ピーク値や割当量とは異なる。

|値 B|保持数|方式|初回 µs|取得 µs|読取 µs|解放 µs|RSS MiB|
|---:|---:|---|---:|---:|---:|---:|---:|
|128|1|copy|13.9|13.9 (7.8–30.8)|15.6|7.6|2.7|
|128|1|shared|13.2|13.2 (9.9–20.9)|15.0|7.7|2.7|
|128|8|copy|14.2|13.6 (6.1–24.1)|4.8|3.0|2.7|
|128|8|shared|10.2|4.0 (2.0–4.9)|3.6|1.2|2.7|
|128|32|copy|10.1|824.7 (479.9–1257.8)|5.0|3.5|3.1|
|128|32|shared|8.0|641.6 (342.1–1041.5)|4.4|1.5|2.8|
|4096|1|copy|30.4|30.4 (16.8–56.5)|45.4|10.6|3.1|
|4096|1|shared|30.6|30.6 (19.3–37.1)|46.1|53.9|3.1|
|4096|8|copy|34.5|90.0 (39.2–146.4)|20.6|7.3|4.0|
|4096|8|shared|23.2|5.2 (3.9–7.8)|23.1|5.3|3.1|
|4096|32|copy|29.7|682.7 (75.6–951.4)|18.0|7.2|7.2|
|4096|32|shared|32.1|426.8 (245.1–503.2)|18.2|2.1|3.4|
|65536|1|copy|260.9|260.9 (227.7–487.8)|399.6|237.1|9.0|
|65536|1|shared|244.4|244.4 (203.9–395.0)|373.1|157.7|9.0|
|65536|8|copy|275.5|736.1 (688.1–851.7)|212.3|80.3|22.6|
|65536|8|shared|247.7|40.9 (35.3–68.9)|186.0|31.9|9.0|
|65536|32|copy|242.8|780.8 (711.3–1221.7)|210.1|80.2|72.2|
|65536|32|shared|260.5|665.9 (332.7–961.8)|168.1|9.0|12.0|

![32ビューの取得と常駐量](measurements/layers351.svg)・[108試行と各取得時間](measurements/layers351.csv)。layer_pins.py に release の layer_pins と出力CSVを渡し、plot_layer_pins.py で集計する。

64 KiBの値を32ビュー保持した場合の RSS は72.2 MiBから12.0 MiBに減少。8ビューでは平均取得時間の中央値が736.1µsから40.9µsになった。一方、128 B・32ビューの全12試行で27または28個目の取得に10〜40msの突出があり、共有だけでは解消しなかった。原因は未確定。1ビューでは初回複製が必要で、常駐量の差もほぼない。

Lean 4 の sharedLayerExact はキャッシュと封印層が同じという前提で、共有層と現在の更新を順に適用した範囲が一括複製の結果と一致することを示す。識別子の実装は Rust で世代切り替え・再オープン・別ストア・キャッシュ破棄を検査した。既存型の Send 条件を含む Rust 433件と使用例1件成功、22件除外。既存 Aeneas カーネル再抽出一致。

### 352. 多数のビュー取得時のファイル記述子と遅延

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/a61e97dccf49b848319e3b6ba8ffabb56dc74406)。Claude と検討し、§351の突発遅延を切り分けた。WSL ext4、CPU 0–7、release、値128 B、封印済み32キーと現在の2キー、同じ版の32ビュー。親から追加で0・12・24本のファイル記述子を渡し、変更前（2a37e1c）と変更後の layer_pins を各条件8組で交互に測定した。更新・公開後に旧版の値と再開後の全行を検証した。

変更前はビューごとにアリーナのロックを複製してページファイルを開いた。追加12本ごとに最も遅い取得位置が6個ずつ早まった。別の strace 測定ではメインスレッドの全期間の F_DUPFD_CLOEXEC が35→3回、pages.0 の読み取り専用 openat は38→6回。記述子の追加確保に伴う遅延と整合するが、カーネル内部のどの処理が待ったかは未確認。

PipelinedRedo::shared_read_session が封印層を参照するとき、ページファイルと固定用ロックを参照カウントで共有するようにした。読み取りは位置指定、キャッシュは各ビューで独立。最後のビューが消えるまで固定を維持する。通常の複製方式、封印層がない経路は引き続き個別にファイルを取得する。

|追加本数|方式|最大遅延の取得位置|最大遅延 µs 中央値（最小–最大）|32回の取得時間合計 µs 中央値|
|---:|---|---:|---:|---:|
|0|before|27–28|16200.83 (8288.83–20778.09)|16265.69|
|0|after|1–11|3.20 (2.09–20.13)|14.11|
|12|before|21–22|15786.67 (9585.85–24774.01)|15881.74|
|12|after|1–11|3.95 (2.10–5.88)|20.53|
|24|before|15–16|14838.05 (8736.57–19888.55)|14934.41|
|24|after|1–22|3.31 (2.20–38.45)|14.95|

![各ビュー取得遅延の対数表示](measurements/fd352.svg)・[48試行](measurements/fd352.csv)。pin_descriptors.py に変更前後の layer_pins と出力 CSV を渡し plot_pin_descriptors.py で集計する。

追加なしで最大遅延の中央値は16.2msから3.20µsへ低下。変更後の24試行で1ms以上の取得は観測されなかった。これは同じ基底版のビューを連続取得した測定で、DB全体の処理速度には換算できない。

Lean 4 の sharedPinReads で、保存された同一のページ接頭辞を独立したキャッシュ履歴で読んでも結果が一致することを示した。OS のファイル記述子やロックの寿命は Rust の並行走査と最終ビュー解放のテストで検査した。Rust 434件と使用例1件成功、22件除外。既存 Aeneas カーネル再抽出一致。

### 353. チェックポイント直後の読み取りビューでファイルを共有する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/bbed49e7d46f66752b605e575935d76d6a0354a8)。Claude の提案に従い、封印済みの層がない経路を分けて計測した。§352 の旧経路と違い、事前測定では追加 FD 0 の試行ごとの最大値の中央値は約 99 µs で、ミリ秒級の停止は再現しなかった。一方、32 ビューを保持するための FD 数と繰り返しの open に改善余地があった。

Linux の PipelinedRedo で shared_read_session を選ぶと、同じ所有者の同じ世代に限り RedoLayerCache がページファイルと読み取り保護を共有する。キャッシュは次の不一致または破棄まで参照を保持し、各ビューも独立に保持する。保留中の更新とデコード済みページはビューごとに独立。通常の read_session は従来どおり。

WSL ext4、release、CPU 0–7。§352 と同じ pin_descriptors.py を PC_PIN_BASE=1 で実行。値 128 B、32 ビュー、各条件 8 反復、前後の実行順を交替。取得後に更新・チェックポイントを行い、旧版の点・範囲読み取りと再オープン後の新版を照合した。

|追加 FD|方式|最大時間の発生位置|各試行の最大 µs 中央値（最小–最大）|32 件の合計 µs 中央値|
|---:|---|---|---:|---:|
|0|before|1–1|123.58 (76.22–201.58)|610.11|
|0|after|1–1|122.02 (86.89–149.81)|137.42|
|12|before|1–1|90.36 (76.59–199.35)|315.26|
|12|after|1–1|149.41 (117.17–168.72)|165.54|
|24|before|1–26|134.65 (81.48–206.84)|542.23|
|24|after|1–1|128.37 (88.98–166.08)|144.23|

![ビュー取得時間](measurements/fd353.svg)

[全試行](measurements/fd353.csv)。追加 FD 0 で合計中央値は 77% 減。初回の取得は残り、追加 FD 12 では最大時間の中央値が悪化した。別途、プロセスの FD 上限を 64 にして各 1 回実行すると従来版は EMFILE、新版は完走。これは同時保持に関する測定であり、DB 全体の処理性能や別マシンの予測値には使えない。

Rust 435 件と文書例 1 件成功、22 件 ignored。Clippy、Lean 4 の baseReuseExact、既存の Aeneas カーネル再抽出一致を確認。証明は所有者と世代で基底が一意に定まる前提で保留更新を重ねた結果の一致を示す。Rust の所有者判定や OS のロック実装自体は抽出対象外。

### 354. 共有ビューの効果を5エンジンの混合負荷で測る

[比較コード](https://github.com/YoshiakiNishimura/persist-collections/commit/f039a3492c347d1576529f3563d6368117608ac4)。Claude と比較条件を確認し、§348 の単件同期確定と旧版・新版の同時参照を再実行した。WSL ext4、CPU 0–7、release / C++ -O3。16,384 行、各試行 128 回更新、6 構成を巡回・反転し各 12 試行。prepared32 は §350 の独立ビュー、shared32 は同じ設定でビュー取得だけを shared_read_session に変更。両者とも最後の確定に checkpoint を含む。他の4製品は §348 の同期設定のまま、内部の後処理タイミングは揃わない。全18,432サイクルの旧版・新版の点検索と範囲、再オープン時の全行を照合した。

|範囲行数 / 構成|サイクル/s 中央値（最小–最大）|p99 ms|最大 ms|旧版固定＋点 µs|確定 µs|新版取得＋両版読取・解放 µs|再開 ms|
|---|---:|---:|---:|---:|---:|---:|---:|
|16 / prepared32|817 (631–922)|3.08|5.05|10.4|1172.5|40.5|3.56|
|16 / shared32|834 (686–986)|2.98|5.14|4.2|1174.5|21.3|3.37|
|16 / sqlite|793 (519–920)|2.32|3.21|11.8|1223.3|27.2|0.07|
|16 / lmdb|1058 (1005–1213)|1.75|2.01|0.8|940.2|3.7|0.11|
|16 / redb|1605 (1444–2077)|1.27|1.38|1.3|611.6|9.8|0.50|
|16 / rocksdb|867 (465–1016)|1.70|1.95|3.8|1119.7|29.3|20.18|
|128 / prepared32|809 (300–915)|3.07|4.82|9.7|1174.7|48.0|3.30|
|128 / shared32|779 (475–918)|3.11|4.75|4.3|1247.3|32.7|3.71|
|128 / sqlite|731 (676–907)|2.28|5.19|12.1|1303.3|51.8|0.06|
|128 / lmdb|981 (882–1104)|1.83|2.15|0.9|1012.6|6.2|0.11|
|128 / redb|1548 (840–1974)|1.30|1.54|1.6|618.4|25.6|0.55|
|128 / rocksdb|845 (536–1043)|2.29|2.86|3.7|1111.8|66.1|20.13|

![5エンジンの混合負荷](measurements/pinned354.svg)

[全試行](measurements/pinned354.csv)。時間は各試行の統計値の中央値。固定・確定・読取は試行内平均。再開はハンドル取得まで。再現時は pinned_mix.py と plot_pinned_mix.py の末尾に shared を指定する。

128 行で共有により固定は 9.7→4.3 µs、読取は 48.0→32.7 µs に短縮した。一方、全体は 809→779 サイクル/s、16 行は 817→834 と方向が異なり、試行間の幅も大きい。共有による全体の高速化は確認できない。128 行の shared32 は3段階の中央値の合計の約97%が確定で、redb との確定時間差は約629 µs。次は同期保証を保ったままログ追記時の同期経路を比較する。この測定は単一書き手、小規模な常駐データであり、大容量 SSD の性能推定には使わない。

### 355. パイプラインの同期方式を切り替えて比較する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/178529c6c303dcae75e1586661cc4a0804e82e6a)。Claude の指摘を受け、復旧・初回作成・通常の切替・バックグラウンドの事前作成でログを開く処理を一本化した。Linux の PipelinedRedo::open_with_sync で既存の RedoSync を選べる。Data は全バイトを書いてから fdatasync、FileOnWrite は O_SYNC を検査し、短い書き込みを含めすべての書き込みの成功を待つ。ディレクトリ同期と結果不明時の停止は従来通り。既定は Data。O_DSYNC は今回の比較対象外。

§354 と同条件で同期方式を対にした。prepared32 と syncPlain32 は独立ビュー、残りは共有ビュー。sync で始まる構成のみ FileOnWrite。末尾は区間のキー上限。WSL ext4、release、CPU 0–7、各12反復、巡回・逆順。18,432サイクルで旧版・新版と再オープン後の全行を照合。再現時は両スクリプトに barrier を指定する。

|範囲行数 / 構成|サイクル/s 中央値（最小–最大）|p99 ms|最大 ms|旧版固定＋点 µs|確定 µs|新版取得＋両版読取・解放 µs|再開 ms|
|---|---:|---:|---:|---:|---:|---:|---:|
|16 / prepared32|793 (655–977)|2.69|4.71|10.4|1207.7|39.4|3.26|
|16 / syncPlain32|733 (546–840)|4.26|6.50|11.1|1310.8|43.1|3.50|
|16 / shared32|810 (609–880)|3.14|4.83|4.1|1208.6|19.6|3.25|
|16 / sync32|780 (392–864)|3.23|5.03|4.1|1259.5|20.2|3.38|
|16 / shared64|846 (419–993)|3.57|6.37|4.3|1162.9|19.3|3.36|
|16 / sync64|890 (468–974)|3.91|5.59|4.0|1100.2|19.3|3.35|
|128 / prepared32|744 (493–865)|3.67|5.16|11.2|1279.7|54.5|3.39|
|128 / syncPlain32|724 (410–878)|3.94|5.86|11.7|1316.5|57.9|3.40|
|128 / shared32|832 (665–904)|2.90|4.94|3.8|1170.8|30.8|3.39|
|128 / sync32|784 (523–906)|3.18|5.06|3.8|1236.2|31.0|3.48|
|128 / shared64|807 (616–1056)|3.51|5.85|4.1|1208.1|30.6|3.41|
|128 / sync64|797 (643–994)|3.59|5.39|4.3|1217.8|32.5|3.39|

![同期方式比較](measurements/pinned355.svg)

[全試行](measurements/pinned355.csv)。6組中5組で O_SYNC の処理量中央値が低い。128 行・共有32キーでは 832→784 サイクル/s、p99 は 2.90→3.18 ms。同期呼び出しをまとめるだけでは一貫した改善を確認できなかった。次はファイル長の更新に伴うコストを切り分ける。

Rust 436 件、文書例 1 件成功、22 件 ignored。再オープンで方式を変更して実際のファイルフラグを検査し、両方式で事前作成の有無を変えて応答直後のプロセス終了を検証した。Clippy と既存 Aeneas カーネル再抽出一致を確認。Lean 4 の barrierTraceExact は各同期が仕様通りに成功した前提で任意の方式列と分割書き込みの確定バイト列が一致することを示す。OS の実装や実機の電源断は検証範囲外。

### 356. 同期書き込みでファイル長と領域確保を切り分ける

[実験コード](https://github.com/YoshiakiNishimura/persist-collections/commit/3ae3ce6987f2932b77a978bb16af35b9399f7d29)。Claude と実験条件を検討し、DB を介さず Linux の同じオフセットに同じデータを書いた。grow は空から追記、keep は fallocate(KEEP_SIZE) で領域のみ予約、sparse は set_len で長さだけ設定、reserve は通常の fallocate、zero は全域をゼロで書き戻してから先頭に戻る。後者3つは開始時点で最終ファイル長。準備にはファイル作成、方式別初期化、ファイルと親ディレクトリの同期を含む。

WSL の ext4（findmnt で確認）、CPU 0–7、release、34 B は PCR1 の小さなレコード相当、68 B は符号化で倍に増えた場合を想定した合成データ。128 件を先頭から順番に write_all し、毎回 sync_data。各10反復、方式を巡回・反転しサイズ順も交替。全100ファイルで閉じた後に全バイト一致を確認した。各試行の平均時間、書込＋同期の p99、準備と書込・同期の合計時間から算出した処理量の中央値を記載。

|バイト / 方式|準備 ms|書込 µs|同期 µs|p99 µs|件/s（最小–最大）|
|---|---:|---:|---:|---:|---:|
|34 / grow|1.06|8.2|1034.4|1737.9|952 (750–1003)|
|34 / keep|1.11|9.3|1078.2|1638.2|913 (818–984)|
|34 / sparse|1.04|3.0|450.2|1116.5|2167 (1491–2437)|
|34 / reserve|1.15|3.4|466.6|1125.2|2078 (1643–2442)|
|34 / zero|1.23|3.1|434.3|915.7|2237 (1559–2357)|
|68 / grow|1.12|8.6|1087.5|1769.9|905 (841–1051)|
|68 / keep|1.05|8.8|1054.9|1840.3|933 (750–1045)|
|68 / sparse|1.14|3.4|471.6|1225.7|2065 (1343–2339)|
|68 / reserve|1.17|3.7|486.6|1229.7|1988 (1506–2543)|
|68 / zero|1.20|3.0|446.4|974.0|2177 (1644–2660)|

![準備時間込み同期書き込み](measurements/extent356.svg)

[全12,800件](measurements/extent356.csv)。34 B では領域だけ予約しても 952→913 件/s。長さだけ設定すると 2,167 件/s、ゼロ初期化で 2,237 件/s となった。ファイル長を先に決める方式を DB で試す根拠になる。WSL の仮想ディスクでのファイル単体の結果で、DB の確定処理や実機 SSD の性能を直接示さない。固定長化では物理 EOF が有効なログの末尾を示さなくなるため、短い書き込みと破損を区別する復旧条件を別途検証する必要がある。

### 357. 固定長ログを DB に組み込み5エンジンで再測定

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/0fbcab8629feabf0c8b9dafb75f9b986d9ea29f0)。§356 の結果を受けて、Linux の PipelinedRedo::open_with_layout に RedoLayout::Fixed を追加した。既定の Append は従来通り。Claude と検討し、混在時に旧実装でも開けない segment-番号.fixed を採用。作成時と回収後は set_len で論理上限の2倍まで拡張する。各バイトの上位・下位4ビットにそれぞれ1を加えて 1〜16 の2バイトで表す。未使用領域のゼロと区別でき、元の PCR1 のオフセットと CRC は論理バイトのまま使える。

再起動時は全域を走査する。最後の半バイトを除いた連続領域を復号し、既存のヘッダー・CRC 検査を通過した完全なフレームを再生する。途中のゼロの後に非ゼロが続く場合や完全なフレームの CRC 不一致はエラーとし、推測で読み飛ばさない。未完の末尾を切り詰めたら同期してから再拡張する。確定済みの内容が保持され、未完の追記が先頭から残るという既存の仮定が必要。確定済み末尾のゼロ化は未書込と区別できず、飛び飛びの永続化では復旧を拒否することがある。媒体破損や任意の電源断まで保証しない。

§354 の混合負荷を再実行した。shared32 と fixed32 はともに共有ビュー、32 キー、論理上限 64 KiB、次区間の事前作成、毎回 fdatasync。最後の同期確定に checkpoint を含む。WSL ext4、CPU 0–7、release、6構成を巡回・逆順で各12試行。全18,432サイクルの新旧の読み取りと再オープン後の全件を照合。比較・作図スクリプトには fixed を指定する。

|範囲行数 / 構成|サイクル/s 中央値（最小–最大）|p99 ms|最大 ms|旧版固定＋点 µs|確定 µs|新版取得＋両版読取・解放 µs|再開 ms|
|---|---:|---:|---:|---:|---:|---:|---:|
|16 / shared32|852 (679–1037)|3.26|4.24|4.0|1151.3|20.0|3.34|
|16 / fixed32|1802 (1642–1977)|2.57|4.73|3.0|537.4|12.7|3.34|
|16 / sqlite|865 (659–1016)|1.99|2.30|10.9|1117.4|25.4|0.05|
|16 / lmdb|1056 (809–1138)|1.69|1.96|0.9|942.6|3.8|0.11|
|16 / redb|1738 (1533–1943)|1.30|1.60|1.3|564.5|9.4|0.49|
|16 / rocksdb|878 (687–1022)|1.77|1.89|3.7|1107.1|28.5|19.15|
|128 / shared32|926 (497–997)|2.54|4.47|3.5|1053.2|25.1|3.36|
|128 / fixed32|1641 (1155–2012)|2.72|4.92|3.5|582.6|22.7|3.42|
|128 / sqlite|748 (478–919)|4.58|7.79|11.9|1270.0|53.0|0.05|
|128 / lmdb|1076 (506–1254)|1.86|2.16|0.9|922.8|6.3|0.11|
|128 / redb|1614 (1095–1901)|1.34|1.69|1.5|591.2|26.5|0.57|
|128 / rocksdb|846 (570–976)|2.03|2.42|3.9|1119.4|67.3|19.25|

![固定長ログでの混合負荷](measurements/pinned357.svg)

[全試行](measurements/pinned357.csv)。16 行で 852→1,802、128 行で 926→1,641 サイクル/s。redb とは分布が重なり、128 行の p99 は redb 1.34 ms に対し固定長 2.72 ms、通常追記 2.54 ms。固定長の全24試行をまとめると、確定時間の中央値は通常回 0.432 ms、初回 1.144 ms、区間切替の33・65・97回目が 2.639・1.553・1.392 ms、最終回が 4.677 ms。次の課題は切替と最終同期の遅延。固定長では符号化後の書込量が倍になり、区間上限に比例する再開時の走査と使用済み部分の復号バッファも必要。今回の再開時間は最終 checkpoint 後の値。

Rust 437 件と文書例 1 件成功、22 件 ignored。2件目の全切断位置から復旧して追記・再開を検査し、区間切替時のプロセス終了を両方式で検証した。Clippy と既存 Aeneas カーネルの再抽出一致を確認。Lean 4 の fixedReadPrefix・fixedOddTail・fixedZeroTail は有効な符号列とゼロ余白から、半バイトで切れた場合も完全な論理バイト列を復元することを示す。Rust のスキャナーやファイル操作そのものの抽出証明は含まない。

### 358. 初回の区間切替前に次のログを用意する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/0f0f0cb)。Claude と起動コストと復旧順序を検討した。Linux の PipelinedRedo で初期ロード後に start_preparation を呼ぶと、次区間を作成しファイルと親ディレクトリを同期する。wait_for_preparation で完了を待てる。準備の二重要求は WouldBlock。利用前に終了して2区間が残っても、旧区間の内容を公開してから旧区間を削除し、空の新区間を開く。

§357 の固定長方式で初回を切替時に用意する fixed、準備完了を待ってから開始する warm、準備と更新を並行する async を比較。数字は区間のキー上限。WSL ext4、CPU 0–7、release、順番を巡回・反転し各12試行。128サイクル×144試行の新旧ビューと再開後の全行を照合した。pinned_mix.py の末尾に prime を指定し plot_prime.py で作図する。

処理量に初期ロード後の追加準備を含めた。準備列は呼び出しから復帰までで、async はスレッド起動を含み、完了待ちがあれば切替時間に入る。初回切替は33または65件目、通常確定は最初・切替・最後を除外した試行内中央値、最終確定には checkpoint を含む。p99 は読み取りを含むサイクルの値。各列は試行間の中央値。

|行数 / 構成|準備込みサイクル/s（最小–最大）|準備 ms|初回切替確定 ms|通常確定 ms|p99 ms|最終確定 ms|
|---|---:|---:|---:|---:|---:|---:|
|16 / fixed32|1680 (885–1946)|0.000|2.801|0.457|3.042|4.730|
|16 / warm32|1607 (970–1968)|1.215|1.368|0.457|1.909|5.022|
|16 / async32|1673 (1189–1848)|0.087|1.432|0.466|2.398|4.953|
|16 / fixed64|1792 (1409–2009)|0.000|2.641|0.453|2.668|5.111|
|16 / warm64|1797 (1557–2031)|1.256|1.483|0.447|1.508|5.250|
|16 / async64|1738 (970–2005)|0.112|1.591|0.451|2.245|5.569|
|128 / fixed32|1644 (1138–1931)|0.000|2.595|0.468|2.762|5.275|
|128 / warm32|1680 (1461–1821)|1.194|1.571|0.466|1.845|4.841|
|128 / async32|1641 (1473–1902)|0.121|1.489|0.451|2.183|4.964|
|128 / fixed64|1787 (1530–2116)|0.000|2.663|0.451|2.701|4.818|
|128 / warm64|1806 (1164–1996)|1.218|1.500|0.423|1.606|4.914|
|128 / async64|1797 (1324–2073)|0.102|1.537|0.431|2.298|4.991|

![準備と初回切替](measurements/pinned358.svg)

[全試行](measurements/pinned358.csv)。128行・32キーの warm は準備に 1.194 ms かかり、初回切替は 2.595→1.571 ms、p99 は 2.762→1.845 ms。async の p99 は 2.183 ms。待ち時間を開始前に移す効果が大きく、総処理量の一貫した増加は見られない。最終確定には依然約5 ms かかる。

Rust 438 件と文書例 1 件成功、22 件 ignored。両レイアウトで準備開始直後・準備完了後・次区間への書込直後にプロセスを終了し、復旧と再更新を検査した。開始直後の試験では終了時のワーカーの進度を固定していない。Lean 4 の earlySuccessor は公開後に旧区間を回収する条件で、空の後続区間が再生結果を変えないことを示す。Clippy と既存 Aeneas カーネル再抽出一致を確認。スレッドと OS の同期実装自体は抽出対象外。

### 359. 準備済みログへの切替でチェックポイントの待ち時間を短縮

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/993b1f8)。Claude と障害時の順序を検討し、Linux の PipelinedRedo に checkpoint_prepared を追加。旧区間の更新を木へ永続化し、旧ファイルを削除して親ディレクトリを同期してから、準備済みの空ファイルを採用する。途中で失敗したら再オープンまで更新を止める。後続区間を消費した場合は true、空のログや後続区間がない場合は従来の checkpoint を実行して false を返す。従来 API は変更なし。

§358 と同じ固定長32キー、開始前の準備込み。WSL ext4、release、CPU 0–7、6構成を巡回・反転して各12試行。全18,432サイクルで旧版・新版、再開後の全行を照合。warm と swap は最後の128件目だけで従来方式と新方式を比較。残り4構成は64件目にもチェックポイントを実行。repeat は従来方式、twice は新方式で次の切替時にログを作成、refill は新方式で64件目に非同期で補充を開始、wait はそこで補充完了まで待つ。全構成で最後のチェックポイント後は補充を要求しない。再現には pinned_mix.py の末尾に replace を指定し plot_replace.py で作図する。

各列は試行間の中央値。確定には当該回の同期更新と付随する処理を含む。97件目は次の区間切替。p99 は読み取りを含むサイクル時間。

|行数 / 構成|準備込みサイクル/s（最小–最大）|64件目確定 ms|97件目確定 ms|p99 ms|最終確定 ms|
|---|---:|---:|---:|---:|---:|
|16 / warm|1676 (975–2000)|—|1.547|1.865|5.417|
|16 / swap|1759 (1411–2046)|—|1.524|1.646|3.939|
|16 / repeat|1664 (928–1769)|5.112|1.515|4.876|5.148|
|16 / twice|1666 (845–1814)|4.155|2.608|4.024|3.969|
|16 / refill|1753 (1498–1907)|3.826|1.500|3.787|3.980|
|16 / wait|1611 (820–1774)|5.392|1.689|4.536|4.463|
|128 / warm|1674 (1558–1896)|—|1.531|1.892|4.952|
|128 / swap|1694 (1494–1896)|—|1.464|1.952|3.840|
|128 / repeat|1674 (1089–1825)|4.947|1.516|4.961|4.956|
|128 / twice|1612 (1040–1838)|4.160|2.495|4.086|4.343|
|128 / refill|1618 (1255–1901)|4.258|1.485|4.045|4.193|
|128 / wait|1646 (1500–1865)|4.870|1.418|3.728|3.677|

![チェックポイント比較](measurements/pinned359.svg)

[全試行](measurements/pinned359.csv)。128行の最終確定は warm 4.952→swap 3.840 ms（22%減）。一方で p99 は 1.892→1.952 ms。途中でも切り替えると97件目が repeat 1.516→twice 2.495 ms に延びた。非同期補充では 1.485 ms となり、p99 は repeat 4.961→refill 4.045 ms。処理量は試行間の幅が大きく、増加は一貫しない。

Rust 440 件と文書例 1 件成功、22 件 ignored。両レイアウトで公開・削除・ディレクトリ同期前後の状態を再構成し、削除失敗時の停止、切替後のプロセス終了と復旧も検査した。実機電源断は未検証。Lean 4 の spareRecoveryExact は削除の同期前に旧ファイルが残る場合と消える場合の両方で、切替後の追記も含めて再生結果が一致することを示す。Clippy と既存 Aeneas カーネル再抽出一致を確認。OS のファイル操作自体は抽出対象外。

### 360. 読み取り95%・99%で5エンジンを比較

[比較コード](https://github.com/YoshiakiNishimura/persist-collections/commit/ee4a399)。Claude と相談し、旧版保持の比較から独立した単一クライアントの負荷を追加した。16,384行をゼロで初期化。1件を同期更新してから同じ読み取りセッションで19件または99件を一様ランダムに点検索する。各128サイクル。試行番号をシードに Python で生成した同じキー列を各実装へ渡し、測定外で参照配列と毎回照合、再オープン後にも全行を照合した。全144試行で18,432件の同期更新と1,087,488件の点検索。WSL ext4、CPU 0–7、Rust release・C++ -O3、6構成を巡回・逆順で各12試行。

plain と branch は固定長32キー、初回ログ準備待ちと最後の checkpoint_prepared 込み。lookup にはそれぞれキャッシュ無効と枝ページのみ（上限4,096ページ、4 MiB）を指定した。SQLite は WAL + FULL、redb は Immediate、LMDB は通常同期、RocksDB は sync。総処理量は書込・読取・明示的な準備と最終処理の時間で算出し、初期ロード、終了処理と再開は除外。バックグラウンド処理やキャッシュ予算、物理表現は同一ではない。読取一括にはセッション取得・解放と個別の時間測定を含む。点検索単体の値はタイマー精度や言語差の影響を受ける。各試行で計算した統計の中央値。point_mix.py に Rust 版・ネイティブ版・出力先を渡し、plot_points.py で作図する。

|読取数 / 構成|操作/s（最小–最大）|書込 p50/p99 µs|点検索 p50/p99/p99.9 µs|読取一括平均 µs|読取時間比率|
|---|---:|---:|---:|---:|---:|
|19 / plain|34,924 (21,875–40,585)|430.4/1430.6|1.36/5.78/22.67|37.8|6.3%|
|19 / branch|31,455 (18,499–36,522)|464.4/1643.3|1.32/5.78/21.92|37.6|5.9%|
|19 / sqlite|16,954 (10,199–20,445)|1098.5/1798.3|0.50/7.28/13.09|24.9|2.2%|
|19 / lmdb|19,428 (14,673–22,456)|957.9/1731.1|0.41/1.58/4.43|10.6|1.0%|
|19 / redb|31,290 (14,131–36,359)|585.9/1318.9|0.42/1.42/2.62|12.1|1.9%|
|19 / rocksdb|17,819 (12,431–21,042)|1011.7/1983.8|1.75/7.42/20.56|42.4|3.6%|
|99 / plain|140,410 (56,524–147,914)|448.2/1518.3|1.21/3.01/18.38|154.6|21.2%|
|99 / branch|139,703 (126,043–159,053)|467.9/1664.2|1.20/3.10/13.66|143.4|20.2%|
|99 / sqlite|85,910 (65,826–89,129)|1061.0/1821.5|0.35/3.66/8.41|57.7|4.8%|
|99 / lmdb|100,953 (82,914–111,572)|897.0/1627.7|0.25/0.94/2.31|32.8|3.3%|
|99 / redb|153,808 (113,859–176,686)|555.1/1317.7|0.28/0.98/1.65|37.8|5.8%|
|99 / rocksdb|81,103 (63,947–95,263)|1015.3/1765.4|1.51/4.72/18.76|177.0|13.4%|

![読み取り中心の混合負荷](measurements/points360.svg)

[全試行と個別検索時間](measurements/points360.csv)。95%では plain が約3.49万操作/s、redb が約3.13万。99%では plain が約14.04万、redb が約15.38万と中央値が逆転した。試行間の幅は重なる。99%の点検索中央値は plain 1.21 µs、redb 0.28 µs、LMDB 0.25 µs。同期更新の速さだけでは読み取りの差を埋められない。

branch の99件一括ごとの点検索中央値を初回区間とそれ以降で分けると、全試行を通した中央値は 0.688→1.210 µs。plain は 1.184→1.218 µs。実装を確認すると、初回切替後に保持する読み取りビューはキャッシュ無効で作られ、lookup の指定はそのビューに適用されない。次にこの経路でキャッシュの有無を比較する。今回はベンチのみの変更で、Clippy と実測時の照合を実施した。

### 361. ログ切替後の基底ページをキャッシュする

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/dbb9081)。Claude と相談し、Linux の PipelinedRedo に with_frozen_cache と frozen_stats を追加。次の区間切替時に固定する基底版だけに適用し、公開処理の完了を取り込むと破棄する。独立した読み取りセッションは従来通り固有の予算を持つ。現在の更新、封印済み更新、基底の順で検索する。既定は無効。

§360 と同じ単一クライアント、WSL ext4、CPU 0–7、release、同期更新1件につき点検索19件または99件。6構成を巡回・反転して各12試行。全1,087,488検索と再開後の全行を照合。plain はキャッシュ無効、branch は初回切替前だけ枝を保持。frozen と hot は初回切替前に branch と同じ設定を使い、切替後にそれぞれ枝のみ、または葉も含めて保持する。上限は4,096ページかつ符号化データ4 MiB。比較対象は LMDB と redb。point_mix.py と plot_points.py の最後に cache を指定する。

ヒット・ミスは切替後の3区間末の累積ページ参照数を合算した値。更新層で完結した検索は除く。占有量は各読取バッチ終了時の符号化バイト数の最大で、実メモリ使用量は含まない。各列は試行間の中央値。

|読取数 / 構成|操作/s（最小–最大）|点検索 p50/p99 µs|切替後 p50 µs|読取一括平均 µs|ヒット/ミス|占有 B|
|---|---:|---:|---:|---:|---:|---:|
|19 / plain|33,269 (29,652–38,118)|1.34/5.45|1.36|38.4|0/7270|0|
|19 / branch|31,301 (21,187–38,263)|1.37/6.62|1.40|37.8|0/7270|0|
|19 / frozen|33,829 (28,704–37,841)|0.65/4.52|0.57|24.1|5248/2022|5944|
|19 / hot|32,262 (14,402–37,194)|0.82/6.22|0.73|28.9|5680/1589|33474|
|19 / lmdb|20,367 (14,450–21,944)|0.40/1.55|0.40|10.4|—|—|
|19 / redb|32,239 (19,204–36,169)|0.42/1.38|0.41|11.7|—|—|
|99 / plain|150,807 (117,156–164,889)|1.23/2.77|1.24|145.3|0/37906|0|
|99 / branch|142,038 (94,450–168,075)|1.22/3.47|1.25|142.1|0/37906|0|
|99 / frozen|160,858 (120,655–179,097)|0.46/2.06|0.46|70.1|28226/9680|5944|
|99 / hot|163,995 (147,734–182,461)|0.39/2.33|0.25|58.7|34772/3136|63720|
|99 / lmdb|97,016 (66,014–115,261)|0.25/0.99|0.25|33.1|—|—|
|99 / redb|153,762 (128,880–179,169)|0.27/0.86|0.27|37.1|—|—|

![ログ切替後のキャッシュ比較](measurements/points361.svg)

[全試行とページ統計](measurements/points361.csv)。99件で branch→hot の一括読取は 142.1→58.7 µs、切替後の点検索中央値は 1.25→0.25 µs。全区間の点検索 p99 は hot 2.33 µs で redb 0.86 µs より長い。19件では枝だけの frozen が 24.1 µs、hot は 28.9 µs で、ヒットが増えても高速化するとは限らない。小規模な常駐データの結果であり、この予算を既定にはしていない。

Rust 441 件と文書例 1 件成功、22 件 ignored。追い出し、同一キー再更新、チェックポイント、再開を照合した。Lean 4 の cachedFrozenExact は固定済みページ列のキャッシュの正しさと更新層の再生を組み合わせ、任意のキャッシュ上限・参照履歴で結果が一致することを示す。Clippy と既存 Aeneas カーネルの再抽出一致を確認。Rust のページプール自体の抽出証明は含まない。

### 362. 初回の区間切替まで読み取りビューを再利用し、同じ版のキャッシュを引き継ぐ

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/68c82eb)。Claude と検討し、Linux の PipelinedRedo に lookup_reused を追加。初回の基底検索で開いたビューを複数の読取バッチで再利用できる。release_lookup は現在の区間のキャッシュを解放する。with_cache_handoff を選ぶと同じ所有者・同じ世代・同じキャッシュ設定のときだけ、切替時にそのビューを封印済み区間に移す。公開済みの新しい世代には移さない。既定は引き継ぎ無効。独立した読み取りビューの扱いは変わらない。

§361 と同じ WSL ext4、CPU 0–7、release、同期更新1件につき点検索19件または99件。各12試行で巡回・逆順。全1,087,488検索と再開後の全件を照合。point_mix.py と plot_points.py の末尾に reuse を指定する。

- frozen・reuse・carry は枝だけを保持。順に従来方式、初回区間での再利用、再利用と引き継ぎ。
- hot は初回区間で枝だけ、その後は葉も保持する従来方式。keep・move は初回から葉も保持し、move だけ引き継ぐ。引き継ぎ単体の効果は keep と move で比較する。
- 読取列は各区間のバッチ平均時間（µs）。1〜32回目が初回区間、33〜64回目が引き継ぎ先、65〜128回目は別世代。各列は試行間の中央値。生データのページ統計は引き継ぎ時に初回区間の累積値も含む。

|読取数 / 構成|操作/s（最小–最大）|点検索 p50/p99 µs|初回|引き継ぎ先|以降|全体|
|---|---:|---:|---:|---:|---:|---:|
|19 / frozen|33,061 (25,835–38,750)|0.72/5.25|48.1|18.1|19.8|26.5|
|19 / reuse|33,294 (25,307–39,576)|0.60/5.43|21.3|18.3|18.3|19.5|
|19 / carry|34,999 (12,965–37,276)|0.59/4.58|20.4|17.9|17.8|17.7|
|19 / hot|33,167 (13,869–40,139)|0.77/5.89|49.1|22.5|21.0|27.2|
|19 / keep|33,261 (29,689–35,839)|0.71/6.89|26.1|20.5|21.0|21.4|
|19 / move|33,516 (16,826–38,444)|0.66/6.32|22.7|17.9|19.2|20.5|
|99 / frozen|144,824 (116,347–178,699)|0.44/2.39|103.1|61.6|63.5|73.1|
|99 / reuse|158,899 (120,448–175,387)|0.44/1.98|59.1|60.5|60.0|59.6|
|99 / carry|159,452 (134,422–172,900)|0.43/1.95|61.8|56.7|57.5|60.1|
|99 / hot|157,393 (151,520–183,109)|0.38/2.53|96.0|50.2|46.0|59.8|
|99 / keep|165,819 (119,965–179,706)|0.24/2.10|46.5|42.1|42.6|45.0|
|99 / move|173,617 (138,365–182,026)|0.22/2.29|51.5|34.0|42.1|42.1|

![初回区間での再利用と引き継ぎ](measurements/points362.svg)

[全試行](measurements/points362.csv)。99件では keep→move で引き継ぎ先の読取が42.1→34.0 µs、全体が45.0→42.1 µs。ただし点検索 p99 は2.10→2.29 µs。19件では枝だけの carry が全体17.7 µs、葉も保持する move は20.5 µs。処理量の試行間の幅は重なり、この小規模な負荷の結果だけで既定値は変えていない。

Rust 442 件と文書例 2 件成功、22 件 ignored。設定不一致、解放、同じキーへの再更新、チェックポイントを検査。借用中にチェックポイントを実行できないこともコンパイルテストで確認。Lean 4 の handoffExact は同一の固定済みページ列で引き継ぎ前のアクセス履歴があっても、新規のプールと論理結果が一致することを示す。Clippy と既存 Aeneas カーネル再抽出一致を確認。所有権の移動とポリシー判定そのものの抽出証明は含まない。

### 363. RAM 上限を変えて5エンジンの読み取り量と遅延を比較

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/246b1c8)。Claude と検討し、§317 のキー列変更を LMDB・RocksDB の単件検索にも適用した。WSL2 ext4、CPU 3、Rust release、C++ -O3。262,144件 × 1 KiB の値（計256 MiB）。各読取プロセスに Linux cgroup で64または256 MiBの上限を設定し、スワップは無効。初期化は上限外。毎回、試験用 DB の常駐ページが0であることを確認して開始し、32,768件を2周。2周目は試行ごとにシードを変え、同じ試行の全方式・両上限で同じ列を検索。エンジン順を巡回し容量順を交替。全72試行、4,718,592検索で値を照合し、OOM kill は0件。

表は2周目の各6試行の中央値。pread と mapped は同じ persist-collections のファイルを使い、枝キャッシュ上限4 MiB。mapped は読み取り専用の固定ファイルに mmap を使用。物理サイズ、内部キャッシュ、先読み設定は方式ごとに異なる。時間は取得処理のみ。スラッシュは64 / 256 MiB。差は同じ試行の64 MiBから256 MiBを引いた値の中央値。

|方式|64 MiB 検索/s（最小–最大）|256 MiB 検索/s（最小–最大）|p99 µs|KiB/検索|差 KiB/検索|平均時間差 µs/検索|
|---|---:|---:|---:|---:|---:|---:|
|pread|9,883 (9,170–10,095)|14,129 (12,026–14,722)|283 / 255|3.30 / 2.30|+1.00|+30.3|
|mapped|9,641 (8,126–9,827)|14,202 (11,695–15,104)|297 / 244|3.35 / 2.30|+1.05|+36.7|
|lmdb-random|9,103 (7,698–9,856)|14,109 (10,321–15,181)|318 / 259|3.40 / 2.29|+1.11|+41.3|
|redb|9,343 (8,345–9,556)|15,743 (13,468–16,039)|288 / 275|3.67 / 4.82|-1.14|+42.3|
|sqlite|9,462 (7,938–9,817)|17,119 (16,810–18,502)|291 / 259|3.65 / 4.61|-0.96|+47.6|
|rocksdb|7,315 (6,258–7,956)|19,653 (17,342–20,432)|353 / 257|6.31 / 1.89|+4.43|+86.4|

![メモリ上限とゲスト読み取り量](measurements/ram363.svg)

[全試行](measurements/ram363.csv)・[再現手順](README.md#memory-caps-and-random-read-targets)。pread は上限を増やすと検索速度が約43%上がり、Linux の読み込み量は約30%減少した。redb と SQLite は読み込み量が増えても高速化した。読み込みバイト数だけでは、アクセス回数、先読み、キャッシュ回収の待ち時間を区別できない。ホスト側のキャッシュもあるため、ゲストの read_bytes を SSD の物理転送量とみなせない。

### 364. 購入前に目標検索数と p99 で候補を絞る

[判定ツール](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/size_reads.py)は実測で両方の目標を同時に満たした試行数と、検索当たりの読み込み量が変わらない場合のゲスト側の転送量を表示する。tools/bench で次のように使う。

```sh
python3 -B size_reads.py measurements/ram363.csv --qps 10000 --p99-us 300
```

例の目標は毎秒1万検索かつ p99 が300 µs以下。pread で達成したのは64 MiBで1/6回、256 MiBで5/6回。mapped はそれぞれ0/6回と5/6回。全試行での達成は確認できていない。推定ゲスト読み込み量は pread で32.24→22.44 MiB/s。各試行の読み込みバイト数を検索数で割り、目標検索数を掛けた値の中央値である。

上限にはプロセスとゲストのファイルキャッシュなどが含まれる。物理 RAM の必要容量、DDR 世代、SSD の IOPS、GPU の効果はこの試験では判定できない。実環境と同じデータ量・アクセスの偏りで再測定すること。今回の変更はベンチと集計に限定し、判定テスト3件、Clippy、全件照合、SVG 構文を確認した。

### 365. よく読むキーが近い場合と散らばる場合の差

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/ac0a4f5)。Claude と検討し、§363 と同じ256 MiBの値を格納し、メモリ上限を64 MiBに固定した。全262,144キーのうち26,214キーに確率90%でアクセスし、残りに10%でアクセスする。集中配置は頻出キーを数値順の先頭に集め、分散配置は全キーをランダムな一対一対応で置換する。検索順と同じキーの再登場間隔は両条件で共通。変更したのはキー番号の割り当てで、各製品のファイル内の隣接を保証するものではない。

WSL ext4、CPU 3、release、C++ -O3。エンジン順を巡回し配置順を交替して各6試行。試行ごとに全実装で同じ検索列を事前に読み込み、開始時点の専用DBの常駐ページは0。各周32,768件を2周、全4,718,592件を照合した。表は2周目の中央値。スラッシュは集中 / 分散の順。差は同一試行の集中から分散を引いた値の中央値。

|方式|集中 検索/s（最小–最大）|分散 検索/s（最小–最大）|p99 µs|KiB/検索|差 KiB/検索|平均時間差 µs/検索|
|---|---:|---:|---:|---:|---:|---:|
|pread|74,655 (56,460–81,104)|18,585 (14,641–19,438)|160 / 236|0.41 / 1.74|-1.33|-41.0|
|mapped|66,964 (57,570–79,177)|16,150 (14,017–16,681)|187 / 252|0.41 / 2.00|-1.59|-47.9|
|lmdb-random|71,734 (61,863–77,648)|13,920 (11,824–15,607)|176 / 301|0.42 / 2.04|-1.62|-58.4|
|redb|60,620 (44,041–63,838)|14,659 (12,871–15,788)|220 / 262|0.68 / 2.17|-1.50|-51.9|
|sqlite|65,858 (53,907–72,170)|16,063 (12,404–17,165)|179 / 260|0.90 / 2.01|-1.14|-47.4|
|rocksdb|48,140 (32,743–55,490)|9,247 (8,813–10,170)|242 / 344|0.71 / 4.77|-4.07|-87.9|

![キー配置と検索速度](measurements/ram365.svg)

[全試行と検索列の識別情報](measurements/ram365.csv)・[再現手順](README.md#hot-key-locality-at-a-fixed-memory-budget)。同じ RAM 上限でも pread の検索速度は集中で分散の約4倍。毎秒2万検索かつ p99 250 µs 以下という例では集中が6/6回、分散が0/6回。この目標でのゲスト読み込み量は検索当たりのバイト数が同じと仮定して約8.0 / 34.0 MiB/s。実機の SSD 帯域や IOPS の測定値ではない。

購入候補を比較するときは、データ量と頻出キーの割合に加えて、キーがどの程度まとまっているかも再現する必要がある。次は分散時のページ読み込みを減らすため、必要な値だけを保持する方式を検討する。今回はベンチと集計のみ変更し、判定テスト4件、Clippy、従来の§363の図が同一になることも確認した。

### 366. 分散した頻出キーの値だけを保持する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/223fccb)。Claude と検討し、固定された版の result_cache::Reader に BinaryValue と Postcard 用の get_binary を追加した。通常の get と同じキャッシュを使い、ミス時のみバイナリ検索経路を通す。呼び出し側が任意の結果を登録できないように、読み込み処理の差し替えは内部に限定した。該当なしもキャッシュし、I/O エラーは登録しない。別の版では別の Group を使う。

§365 と同じ12種類の検索列であることをダイジェストで照合。WSL ext4、CPU 3、release、プロセスとファイルキャッシュを合わせた上限64 MiB、スワップなし。256 MiB の値から2周×32,768件、各条件6反復、全4,718,592検索を照合。方式順を巡回し配置順を交替した。全方式で枝キャッシュを有効にした。

- pread は直接のバイナリ検索、bypass は結果キャッシュの API を通るが値は保持しない。
- lru と fifo は読取側のローカルキャッシュ。数字は1件1 KiB として件数上限から計算した値部分の最大 MiB。索引やメモリ管理分は別に必要で、すべて64 MiB の上限内。
- 検索速度、p99、読込量は2周目、ヒット率と追い出し件数は2周合計の試行間中央値。スラッシュは集中 / 分散の順。

|方式|集中 検索/s（最小–最大）|分散 検索/s（最小–最大）|p99 µs|KiB/検索|値ヒット率 %|追い出し件数|
|---|---:|---:|---:|---:|---:|---:|
|pread|70,629 (66,676–75,738)|18,134 (14,644–19,006)|167 / 248|0.41 / 1.74|—|—|
|bypass|72,020 (68,558–73,817)|17,915 (14,942–18,843)|166 / 239|0.41 / 1.76|0.0/0.0|0/0|
|lru8|59,547 (44,410–61,062)|13,674 (10,555–15,247)|183 / 291|0.43 / 2.05|23.3/23.3|42,044/42,044|
|lru16|48,941 (45,176–49,738)|17,095 (16,091–17,537)|200 / 259|0.58 / 1.80|41.4/41.4|22,028/22,028|
|lru32|41,608 (36,179–43,061)|29,212 (25,047–31,149)|213 / 223|0.70 / 1.03|54.4/54.4|0/0|
|fifo32|42,792 (40,546–44,567)|30,955 (20,976–31,583)|211 / 211|0.71 / 1.03|54.4/54.4|0/0|

![値の保持とアクセスの偏り](measurements/ram366.svg)

[全試行](measurements/ram366.csv)・[再現手順](README.md#caching-individual-values-under-the-same-cap)。分散時の FIFO 32 は直接検索に対し18,134→30,955検索/s（約71%増）、ゲスト読み込みは1.74→1.03 KiB/検索。集中時は逆に70,629→42,792検索/s（約39%減）。同じヒット率でも、値の保持に使うメモリと OS のページキャッシュの兼ね合いで損益が変わる。32 MiB 相当では追い出しが発生しておらず、FIFO と LRU の追い出し規則の優劣までは判断できない。既定は変更していない。

Rust 443 件、文書例 2 件、Python 4 件成功、Rust 22 件 ignored。共有・ローカル、未登録キー、キャッシュの切替、別の版での更新を検査。Lean 4 の PinnedResults.readsExact はミス時のデコーダが固定版の値と一致する前提で、任意の登録・追い出し・バイパス列でも結果の順序と該当なしが保たれることを示す。Clippy と既存 Aeneas カーネル再抽出一致を確認。デコーダ自体と並行ロックの抽出証明は含まない。

### 367. キーと葉ページの再利用を観測して値キャッシュを選ぶ

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/c980572)。Claudeとの設計レビューを踏まえ、同じキーと同じ葉の先頭ページについて、それぞれ一致する観測ペア数に収容枠数を掛け、全ペア数で上限を設けた。値側の得点が高ければFIFO、同点を含む残りはbypassを提案し、共通制御器で連続2回の提案を要求。ページ枠は64 MiBをOSページ4 KiBで割った上限、値枠は32,768件。予約メモリ等を無視した推定で、最適性の保証はない。

WSL ext4、CPU 3、release、メモリ64 MiB、swapなし。262,144件×1 KiBのうち10%のキーに90%の確率でアクセス。集中配置と、反復を保ったままキーを置換した分散配置を交互に測定。第365・366節と同じ12本の入力を照合し、方式を巡回して各6回、32,768検索×2周、計4,718,592件を検算。short・medium・longは冒頭の512・2,048・8,192件ずつ2窓を値キャッシュなしで観測し、以降は選択を固定。配置名は判定に使わない。最後の列のみ観測を含む両周の所要時間を検索数で割った値。他の性能値は2周目。各列は中央値、併記は集中 / 分散。

|方式|集中 検索/s（最小–最大）|分散 検索/s（最小–最大）|p99 µs|KiB/検索|FIFO 採用回数（各6回）|観測込み2周平均 µs/検索|
|---|---:|---:|---:|---:|---:|---:|
|pread|69,067 (66,757–72,094)|16,607 (13,054–18,210)|177 / 262|0.41 / 1.76|0/0|28.8/71.0|
|bypass|71,856 (69,242–85,763)|17,986 (15,681–18,714)|163 / 244|0.41 / 1.75|0/0|28.4/66.2|
|fifo32|40,419 (31,265–44,055)|30,142 (17,502–31,115)|229 / 224|0.72 / 1.03|6/6|37.4/53.5|
|short|74,108 (65,952–77,079)|26,779 (16,850–29,274)|166 / 248|0.41 / 1.06|0/4|29.3/59.6|
|medium|69,992 (58,774–75,314)|27,566 (26,711–28,681)|173 / 231|0.41 / 1.11|0/6|29.2/57.4|
|long|68,035 (47,430–78,118)|22,949 (19,337–23,636)|178 / 228|0.41 / 1.37|0/6|30.6/61.5|

![値キャッシュの自動選択](measurements/ram367.svg)

[全試行](measurements/ram367.csv)・[再現手順](README.md#choosing-a-value-cache-from-observed-locality)。mediumは集中で全6回bypass、分散で全6回FIFO。分散時は固定bypass比で2周目が53%向上し、観測込みでも66.2→57.4 µs（13%短縮）。集中では28.4→29.2 µsに増加。shortは分散で2回FIFOを見送り、longは観測負担が大きい。途中で分布が変わる場合は未評価。I/Oはゲスト内の計測でSSD製品の性能予測には追加の校正が必要。

Leanで一致ペア数の逐次更新、上限付き得点、ミス時の復号が元データと一致する前提での読み取り結果保存を確認。既存のAeneas再抽出は差分なし。新しい観測処理自体は抽出対象外。

### 368. アクセス分布が途中で反転したときの再選択

[測定コード](https://github.com/YoshiakiNishimura/persist-collections/commit/f1f9876)・[全試行](measurements/ram368.csv)・[再現手順](README.md#rechecking-locality-after-a-phase-change)。第367節と同じWSL ext4、CPU 3、release、論理256 MiB、上限64 MiB、swapなし。別の6シードで方式を巡回し両方向を交互に実行。全4,718,592件の値を照合。1周目の28,672件後に集中と分散を入れ替え、同じリーダーで2周目まで継続。CSVのlayoutは初期分布。mediumは冒頭のみ、repeat16・32は16,384・32,768件ごとに2,048件ずつ2窓を観測。制御器に変化時点は通知しない。

2周目の中央値。併記は集中→分散 / 分散→集中。最後の列は観測も含む2周の検索時間合計を件数で割った値。

|方式|集中→分散 検索/s（最小–最大）|分散→集中 検索/s（最小–最大）|p99 µs|KiB/検索|終了時FIFO（各6回）|2周平均 µs/検索|
|---|---:|---:|---:|---:|---:|---:|
|pread|14,531 (10,603–15,878)|31,355 (28,406–33,601)|222 / 187|2.36 / 1.07|0/0|60.4/55.0|
|bypass|14,395 (12,981–15,777)|30,204 (27,903–33,767)|262 / 182|2.32 / 1.12|0/0|61.8/52.1|
|fifo32|15,917 (11,388–17,098)|21,939 (16,592–22,937)|232 / 208|2.08 / 1.56|6/6|57.8/60.7|
|medium|14,023 (13,462–14,643)|21,408 (16,203–23,142)|244 / 214|2.35 / 1.64|0/6|64.1/64.5|
|repeat16|14,470 (10,367–15,317)|20,721 (18,470–23,244)|221 / 240|2.35 / 1.39|6/0|60.3/65.6|
|repeat32|14,911 (14,382–15,997)|23,060 (17,152–25,229)|223 / 199|2.28 / 1.46|6/0|58.9/62.6|

![分布変化後の比較](measurements/ram368.svg)

両周期とも全試行で変化から8,192検索後に逆の方式に切り替わった。repeat32は初回判定のみのmedium比で2周目の検索/sが順に6.3%、7.7%増加。ただし分散→集中では固定bypassの30,204件/sに対して23,060件/sに留まった。切り替えても直前のキャッシュ状態と再観測負担が残る。短い周期で改善するとは限らず、各方向1回だけの変化から最適周期は決められない。ゲスト内の読み取り量から物理SSDの性能も直接は推定できない。

### 369. 同じ分布変化を5エンジンで比較

[比較コード](https://github.com/YoshiakiNishimura/persist-collections/commit/1c1fddb)・[全試行](measurements/ram369.csv)。第368節の12トレースを --five-phase で再生。WSL ext4、release、CPU 3、上限64 MiB、swapなし、論理256 MiB。各方式6回、順序を巡回。32,768件×2周×2方向×6方式×6回の値を照合。全方式で所有する1 KiBの値を取得。LMDBはNORDAHEAD、SQLiteはmmap無効、SQLite・redb・RocksDBの内部キャッシュ設定は4 MiB、RocksDBは圧縮なし。内部構造やファイルサイズは揃わない。

2周目の中央値。併記は集中→分散 / 分散→集中。単位時間は個々の検索の計測時間の合計に基づく。アプリ全体の経過時間や物理SSDの読み取り量とは異なる。

|方式|集中→分散 検索/s（最小–最大）|分散→集中 検索/s（最小–最大）|p99 µs|ゲストKiB/検索|
|---|---:|---:|---:|---:|
|pread|10,320 (5,233–13,191)|23,099 (15,578–27,372)|360 / 290|2.32 / 1.12|
|repeat32|12,316 (8,085–15,177)|18,182 (15,599–24,195)|274 / 314|2.29 / 1.42|
|lmdb-random|12,425 (9,628–15,147)|24,945 (18,697–33,061)|357 / 258|2.27 / 1.03|
|redb|11,817 (7,548–13,681)|31,864 (19,254–36,979)|286 / 290|2.66 / 2.68|
|sqlite|11,737 (9,710–12,706)|31,909 (29,445–42,164)|309 / 284|2.63 / 2.46|
|rocksdb|8,980 (7,709–10,653)|36,311 (28,860–44,814)|389 / 252|5.02 / 0.96|

![5エンジン比較](measurements/ram369.svg)

分散→集中でrepeat32は18,182件/s、直接読み取りは23,099件/s。直接読み取りだけでもSQLiteの31,909件/s、RocksDBの36,311件/sに届かない。分散時はrepeat32とLMDBが近い。試行間の幅が大きく、この比較だけではキャッシュ解放や先読みの効果を分離できない。

### 370. 値の解放後にOSへメモリを返す効果と先読みの切り分け

[生データ](measurements/ram370.csv)・[再現手順](README.md#page-cache-handoff-and-five-engine-controls)。Claudeと検討し、PageHandoff でローカルキャッシュ離脱後の処理と保有中・迂回中のLinux先読みヒントを分離。PayloadBudget は固定長の値の枠数を決める。索引やアロケータを含む実メモリの上限は保証しない。従来のAPIはそのまま。第369節と同じ条件と12入力で、6方式を巡回し全4,718,592検索を検算。各窓終了時のヒント発行も計測に含めた。

repeat32 は32 MiB分の値枠と RANDOM。trim はローカル離脱時に glibc malloc_trim(0) を呼ぶ。プロセス全体に影響するためベンチ側の任意フックとした。normal は迂回時だけ NORMAL、both は trim と normal の併用。reserve は値枠を16 MiB分に制限し、reserveTrim は返却フックも指定。併記は集中→分散 / 分散→集中。匿名RSSは2周終了直後のプロセス全体、最終列は両周の平均、ほかは2周目。各値は6回の中央値。

|方式|集中→分散 検索/s（最小–最大）|分散→集中 検索/s（最小–最大）|p99 µs|KiB/検索|匿名RSS MiB|2周平均 µs/検索|
|---|---:|---:|---:|---:|---:|---:|
|repeat32|11,542 (8,620–13,603)|15,815 (10,103–20,321)|350 / 321|2.29 / 1.52|24.0/26.0|82.1/88.4|
|trim|10,474 (8,965–13,343)|26,459 (18,650–29,684)|391 / 242|2.29 / 1.03|24.0/4.7|87.7/71.4|
|reserve|11,582 (7,781–13,436)|22,901 (20,397–28,697)|307 / 269|2.31 / 1.07|2.3/2.4|73.5/74.3|
|normal|11,767 (10,259–12,497)|16,726 (11,338–21,547)|305 / 417|2.29 / 2.98|24.0/26.0|71.6/94.1|
|both|10,507 (6,973–12,149)|25,689 (17,766–29,064)|399 / 318|2.30 / 2.18|24.0/4.7|80.0/77.6|
|reserveTrim|10,095 (7,383–12,566)|22,842 (19,407–25,104)|407 / 288|2.32 / 1.11|2.3/2.4|86.7/74.5|

![メモリ返却と先読み](measurements/ram370.svg)

分散→集中ではtrimが6回すべてでrepeat32を上回った。各ペアの速度比の中央値は1.61倍、速度の中央値同士の比は1.67倍。選択履歴・ヒット・ミス・迂回・追い出し件数が同じでも匿名RSSは26.0→4.7 MiB、ゲスト読取量は1.52→1.03 KiB/検索。解放済み領域の保持がOSキャッシュを圧迫していたという説明を支持する。NORMALは読取量が2.98 KiB/検索に増え、p99も悪化。reserve系では得点が変わり全回迂回したため、返却フックは動かない。逆方向でもtrimの呼び出しはなく、同じ処理で約1割の速度差が出た。WSLの変動を含み、別実行の他DBとの順位は断定しない。

Leanの pageReadsExact は各ヒントでのロードが同じ固定版に一致する前提で、任意の解放・追い出し後も負の回答を含め検索列が保存されることを示す。payloadBound は値の予算の算術。アロケータ、OSの動作、処理速度は証明の対象外。既存Aeneas対象の再抽出は一致し、新しいフックは抽出対象外。

### 371. 容量に余裕があるときの5エンジン比較

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/a7feeba)・[全試行](measurements/ram371.csv)・[手順](README.md#page-cache-handoff-and-five-engine-controls)。第369節と同じ12入力と方式、CPU 3、WSL ext4。--warm-phase で上限を1 GiBに変更し、各試行で一旦対象ファイルを退避後、同一cgroupで全ファイルを読み込んでからプロセスを起動。事前読み込みと起動は検索時間外。論理256 MiB、全4,718,592件を照合。2周目の中央値。併記は集中→分散 / 分散→集中。

|方式|集中→分散 検索/s（最小–最大）|分散→集中 検索/s（最小–最大）|p99 µs|ゲストKiB/検索|
|---|---:|---:|---:|---:|
|pread|705,414 (493,823–836,524)|535,271 (243,712–895,415)|5 / 6|0.00 / 0.01|
|repeat32|613,408 (461,893–715,650)|581,105 (202,898–879,511)|5 / 7|0.00 / 0.01|
|lmdb-random|748,220 (276,349–1,391,923)|346,165 (54,560–1,803,979)|5 / 74|0.00 / 0.06|
|redb|426,086 (402,385–483,064)|611,670 (267,188–645,444)|6 / 4|0.00 / 0.01|
|sqlite|564,970 (296,561–670,712)|704,910 (347,807–789,667)|6 / 4|0.00 / 0.00|
|rocksdb|206,135 (141,934–302,107)|293,684 (147,634–350,563)|19 / 12|0.02 / 0.00|

![事前読み込み時の5エンジン比較](measurements/ram371.svg)

最大ピークは547.1 MiB未満。cgroup上限到達なし。repeat32は全窓で値の保持を見送った。集中時にSQLiteとの差が残るが、RocksDBを上回った。2周目72測定中44測定でread_bytesがゼロを超えたため、完全常駐は確認できない。特にLMDBは試行間の幅が大きい。容量と事前読み込みを同時に変えたため、64 MiBとの差をRAM増設単独の効果とは解釈できない。インメモリDB、SQLサーバー、多コアの性能比較には別試験が必要。

### 372. 全ファイル事前読み込み時の位置指定読み取りとmmap

[全試行](measurements/ram372.csv)・[再現手順](README.md#positioned-vs-mapped-phase-controls)。第371節のrepeat32をmappedに置き換え、同じ12入力を照合。WSL ext4、CPU 3、release、上限1 GiB、swapなし。論理256 MiB、各試行前に退避後、同じcgroup内で全ファイルを読み込む。両方式とも同じ更新のない専用ファイル、ランダムアクセス助言、枝キャッシュ、所有する1 KiBの値を使用。32,768件×2周×2方向×6方式×6回を全件検算。順序を巡回し方向を交互に実行。事前読み込み・オープン時間を除く2周目の中央値。併記は集中→分散 / 分散→集中。Claudeの指摘を踏まえ、ゲスト読取量がゼロを超えた試行も残し、末尾に方向ごとの回数を記載。

|方式|集中→分散 検索/s（最小–最大）|分散→集中 検索/s（最小–最大）|p99 µs|KiB/検索|分散 I/Oあり|集中 I/Oあり|
|---|---:|---:|---:|---:|---:|---:|
|pread|806,435 (679,658–876,832)|994,531 (711,451–1,063,089)|2 / 2|0.00 / 0.00|1|1|
|mapped|1,414,491 (1,133,819–1,593,854)|1,644,119 (1,057,904–1,797,271)|2 / 2|0.00 / 0.00|0|0|
|lmdb-random|1,424,170 (917,742–1,530,285)|1,577,057 (1,193,181–1,722,013)|2 / 2|0.00 / 0.00|0|0|
|redb|446,001 (389,089–487,062)|617,091 (370,511–678,530)|5 / 4|0.00 / 0.00|0|1|
|sqlite|612,326 (396,294–738,700)|621,461 (352,564–690,998)|5 / 5|0.00 / 0.00|0|0|
|rocksdb|266,146 (186,830–331,033)|318,236 (250,011–349,050)|16 / 10|0.00 / 0.00|3|2|

![事前読み込み後のmmap比較](measurements/ram372.svg)

同じ入力でmappedは両方向とも6回すべてでpreadより速く、各ペアの速度比の中央値は1.85倍 / 1.79倍。LMDBとは範囲が重なる。第371節より他方式でも残存I/Oが少なく、別実行との絶対値比較には注意。既存の読み取り戦略の比較であり、変更・切り詰めが起き得るファイルでのマッピングの安全性や完全常駐を主張しない。

### 373. 1 GiBの枠を保ち、事前読み込みだけを外す

[比較コード](https://github.com/YoshiakiNishimura/persist-collections/commit/abf7cf9)・[全試行](measurements/ram373.csv)・[手順](README.md#positioned-vs-mapped-phase-controls)。--cold-map で第372節と同じ12入力を照合。WSL ext4、CPU 3、release、上限1 GiB、swapなし、論理256 MiB。各試行開始前に専用DBのファイルページを退避し、常駐ゼロを確認。2周の間には退避せず、1周目の28,672件後に分布を変更。各方式6回、順序を巡回し両方向を交互に実行。全4,718,592件を検算。2周目の中央値。併記は集中→分散 / 分散→集中。右端はゲスト読み取りが発生した回数。

|方式|集中→分散 検索/s（最小–最大）|分散→集中 検索/s（最小–最大）|p99 µs|KiB/検索|分散 I/Oあり|集中 I/Oあり|
|---|---:|---:|---:|---:|---:|---:|
|pread|17,968 (14,157–20,060)|40,836 (34,362–42,564)|262 / 171|1.79 / 0.84|6|6|
|mapped|17,991 (14,887–19,826)|38,124 (30,976–43,438)|248 / 193|1.79 / 0.84|6|6|
|lmdb-random|18,644 (15,514–19,584)|30,111 (26,201–35,076)|231 / 258|1.79 / 0.85|6|6|
|redb|17,847 (13,597–20,261)|71,259 (63,948–77,810)|274 / 173|2.35 / 0.96|6|6|
|sqlite|19,805 (16,075–21,160)|75,483 (62,804–91,646)|228 / 178|2.03 / 1.02|6|6|
|rocksdb|15,480 (12,658–16,778)|49,818 (41,775–67,569)|322 / 222|2.64 / 0.56|6|6|

![事前読み込みなしの比較](measurements/ram373.svg)

全試行でメモリ上限到達なし。それでも2周目の全72測定で読み取りが発生し、分散時はmappedとpreadとも約1.8万検索/s。集中時もmappedが速いとは言えない。容量に余裕があっても、アクセスの前にファイルページが常駐しているかで結果が大きく変わる。第372節は事前読み込み時間を除外しており、起動込みの優劣をこの比較から判断できない。ゲスト退避はホストやSSD内部のキャッシュには及ばない。

### 374. 起動・事前読み込み・全件検算・終了までを含む比較

[全試行](measurements/ram374.csv)・[再現手順](README.md#include-launch-and-preload-costs)。Claudeの提案を受け、--startup で同じ入力ごとに全ファイルの事前読み込みあり・なしを交互に比較。WSL ext4、CPU 3、release、上限1 GiB、swapなし、論理256 MiB。各回とも専用ファイルをゲストキャッシュから退避し、同一cgroup内で計測。集計は1プロセスにつき2周合計65,536検索。6方式×両方向×6試行×2条件で9,437,184件を検算。方向をまとめた各12試行の中央値。DB生成・退避・cgroupと計測ヘルパーの起動は除外。読込ありはファイル列挙とcatも含む。CSVの総時間は両周に同じ値を記載し1回だけ集計。速度比は同じ入力の総時間の比の中央値。

|方式|需要時 ms（最小–最大）|件/s|事前読込あり ms（最小–最大）|件/s|うち事前読込 ms|速度比|短縮回数|
|---|---:|---:|---:|---:|---:|---:|---:|
|pread|4,516 (3,640–5,861)|14,516|220 (202–269)|298,452|139|20.31×|12/12|
|mapped|4,523 (3,666–6,508)|14,492|193 (176–249)|339,322|140|23.17×|12/12|
|lmdb-random|5,302 (4,147–6,243)|12,363|206 (178–255)|317,987|144|24.80×|12/12|
|redb|4,397 (3,683–5,336)|14,908|364 (333–539)|180,062|215|11.39×|12/12|
|sqlite|3,751 (3,311–5,353)|17,473|246 (220–267)|266,556|137|15.40×|12/12|
|rocksdb|4,306 (3,727–8,849)|15,219|358 (336–487)|183,084|117|12.31×|12/12|

![起動から終了まで](measurements/ram374.svg)

全方式・全入力で事前読み込み込みの総時間が短縮。mappedは4,523→193 ms、うち事前読み込み140 ms。検索数が少ない場合やファイル全体が収まらない場合の損益分岐点は未測定。ホスト側のキャッシュは退避しておらず、物理SSDのコールド起動性能は推定できない。

### 375. Rustの固定版リーダーからページファイルを先に読む

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/1b55ca5)・[全試行](measurements/ram375.csv)・[再現手順](README.md#warm-a-pinned-cow-page-prefix-from-rust)。Claudeと検討してUnixの ReadSession に warm_prefix を追加。要求バイト数と固定版の末尾の小さい方まで、呼び出し元のバッファを使って位置指定で順に読む。到達不能ページを含み得る。OSの先読み量や常駐は保証しない。既定動作は変更なし。

--prefix で第374節と同じ12入力を照合。WSL ext4、CPU 3、release、上限1 GiB、swapなし、論理256 MiB。各試行前に専用ファイルのゲストキャッシュを退避。事前読み込みありはランダムアクセス助言・マッピングの前に358,653,560バイトを128 KiBずつ読み、最後だけ端数。ファイルシステム32ブロック分は測定用の選択。プロセス起動から終了まで、先読みと65,536検索の検算を含む。各方向6回で方式と先行条件を交互に変更。計3,145,728件。両方向を合わせた12試行の中央値。速度比は各ペアの比の中央値。

|方式|需要時 ms（最小–最大）|件/s|事前読込あり ms（最小–最大）|件/s|うち事前読込 ms|速度比|短縮回数|
|---|---:|---:|---:|---:|---:|---:|---:|
|pread|3,850 (3,231–5,030)|17,033|234 (211–332)|280,410|150|15.29×|12/12|
|mapped|3,675 (3,223–4,943)|17,836|218 (144–303)|300,676|163|16.60×|12/12|

![Rustでの事前読み込み](measurements/ram375.svg)

両方式とも12入力すべてで短縮した。事前読み込みの固定費が大きいため少数検索への外挿はできない。Leanの warmCoverage と warmBound は成功する位置指定読み取りのモデルで、重複・欠落のないバイト列と上限を証明。OSの挙動やRustのシステムコール自体は証明対象外。既存Aeneas対象の再抽出は一致。Rustでは空の木、端数、空バッファ、後続の更新をまたぐ固定版を検査。

### 376. 起動後の検索件数を変えて事前読み込みの固定費を測る

[測定実装](https://github.com/YoshiakiNishimura/persist-collections/commit/1b55ca5)。第375節と同じCPU 3、WSL ext4、release、論理256 MiB、上限1 GiB、swapなし。--prefix の1周当たりの件数だけを2,048、128、8,192、512の順に変更。全件検算。各件数につき2方向×6試行で需要時と事前読み込みの先行順を反転。下表は2周合計の件数。総時間は起動・読込・検索・検算・終了を含む。各列は中央値、速度比は同じ入力のペアごとに計算。65,536件は前節から再掲。

|検索数・全試行|方式|需要時 ms（最小–最大）|件/s|事前読込あり ms（最小–最大）|件/s|うち事前読込 ms|速度比|短縮回数|
|---|---|---:|---:|---:|---:|---:|---:|---:|
|[256](measurements/ram376-128.csv)|pread|49 (42–85)|5,217|104 (99–157)|2,455|100|0.47×|0/12|
|[256](measurements/ram376-128.csv)|mapped|56 (44–78)|4,594|104 (100–159)|2,468|100|0.52×|0/12|
|[1024](measurements/ram376-512.csv)|pread|189 (141–230)|5,415|149 (107–238)|6,892|141|1.23×|9/12|
|[1024](measurements/ram376-512.csv)|mapped|183 (132–410)|5,587|133 (108–249)|7,741|125|1.51×|10/12|
|[4096](measurements/ram376-2048.csv)|pread|494 (396–823)|8,310|145 (105–183)|28,274|135|3.63×|12/12|
|[4096](measurements/ram376-2048.csv)|mapped|457 (394–550)|8,957|109 (103–170)|37,531|101|3.89×|12/12|
|[16384](measurements/ram376-8192.csv)|pread|1,670 (1,385–2,295)|9,815|168 (140–252)|97,452|144|9.33×|12/12|
|[16384](measurements/ram376-8192.csv)|mapped|1,428 (1,356–1,677)|11,472|147 (115–192)|111,547|130|10.43×|12/12|
|[65536](measurements/ram375.csv)|pread|3,850 (3,231–5,030)|17,033|234 (211–332)|280,410|150|15.29×|12/12|
|[65536](measurements/ram375.csv)|mapped|3,675 (3,223–4,943)|17,836|218 (144–303)|300,676|163|16.60×|12/12|

![1,024検索の比較](measurements/ram376-512.svg)

256件では両方式とも全回で需要時が短い。1,024件で事前読み込みが短いのはpreadで9回、mappedで10回。4,096件以上の測定点ではどちらも全回で短縮した。件数間では分布反転時点や実行時のホスト負荷も異なり、線形の費用や一意な閾値は仮定しない。Claudeと検討した通り、ここから固定の件数をライブラリの既定値にはしない。

### 377. 読み込みの費用を見積もり、新しい入力で自動選択する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/c082828)・[再現手順](README.md#calibrated-optional-prefix-warming)。Claudeと検討し、WarmPolicy に利用可能バイト数、予想される低温アクセス数、低温・常駐時の1件当たり時間、準備時間を渡す。空・予算超過・同額なら見送り。Leanの warmCheaper と warmProductFits で予測総時間の厳密な短縮と積の128ビット範囲を証明。実時間の保証はない。既存Aeneas対象は再抽出一致、新しい関数自体の抽出は含まない。

第376節の256件の方式別実測だけで較正。全検索が低温という近似で、別シードの各入力を需要時と自動で比較した。WSL ext4、CPU 3、release、論理256 MiB、上限1 GiB。両方向各6回、先行順を反転。起動から検算・終了までの中央値と同一入力ペアの速度比。初回の測定では予測値が子プロセスへ渡らない問題を検算で検出し、修正後に全件再測定。CSVのwarmedは自動選択側を表し、実際の読み込み量はprefix_bytes。

|検索数・全試行|方式|需要時 ms（最小–最大）|件/s|自動 ms（最小–最大）|件/s|うち選択・読込 ms|速度比|短縮回数|
|---|---|---:|---:|---:|---:|---:|---:|---:|
|[256](measurements/ram377-128.csv)|pread|61 (39–88)|4,214|63 (45–83)|4,081|0|0.97×|5/12|
|[256](measurements/ram377-128.csv)|mapped|60 (44–89)|4,269|61 (48–100)|4,186|0|1.01×|7/12|
|[1024](measurements/ram377-512.csv)|pread|196 (124–284)|5,231|128 (105–255)|8,008|122|1.38×|10/12|
|[1024](measurements/ram377-512.csv)|mapped|203 (132–304)|5,043|120 (107–194)|8,508|115|1.57×|12/12|
|[4096](measurements/ram377-2048.csv)|pread|654 (476–784)|6,262|163 (109–197)|25,141|151|4.16×|12/12|
|[4096](measurements/ram377-2048.csv)|mapped|577 (473–650)|7,094|133 (111–215)|30,810|124|4.03×|12/12|

![自動選択・4,096件](measurements/ram377-2048.svg)

256件では全回見送り、1,024件・4,096件では全回実施。1,024件のpreadは2回遅くなり、予測は常に当たるとは限らない。過度な再利用や競合時は低温アクセス数と実効予算を再評価する必要がある。

### 378. 同期更新直後の読み取りと頻出キーへの集中を5エンジンで比較

[生データ](measurements/points378.csv)・[再現手順](README.md#skewed-point-mix-including-immediate-readback)。第360節の条件（WSL ext4、CPU 0–7、release、C++ -O3、単一クライアント、16,384行、各128回の同期更新）で、Claudeの提案を受け読み取りの先頭を必ず直前の更新キーにした。2サイクル目以降は2番目から10件ごとに以前の更新キーを指定。その他と書き込みは90%の確率で先頭1,638キーを選ぶ。読み取り1、19、99件で同じ更新列を使い、6構成を巡回・逆順で各12試行。全27,648更新、1,096,704検索と再開後の全行を照合。plainとmoveは固定長ログ、後者は枝・葉のキャッシュと読み取りビューを再利用し、同一版を引き継ぐ。初回準備と最後のチェックポイントを含み、初期ロードと再開は除外。各試行の統計の中央値。

|読取数 / 構成|操作/s（最小–最大）|書込 p50/p99 µs|点検索 p50/p99/p99.9 µs|読取一括平均 µs|読取時間比率|
|---|---:|---:|---:|---:|---:|
|1 / plain|3,354 (2,129–4,137)|444.6/1800.0|0.07/0.15/0.21|6.8|1.1%|
|1 / move|3,486 (2,259–4,319)|446.6/1746.2|0.08/0.41/0.63|0.2|0.0%|
|1 / sqlite|1,493 (767–1,680)|1123.0/5043.4|4.74/14.43/16.09|13.4|1.0%|
|1 / lmdb|1,945 (1,429–2,255)|900.0/2452.7|0.74/4.11/5.44|1.7|0.2%|
|1 / redb|3,231 (2,671–3,538)|551.3/1521.8|0.62/1.49/1.95|2.7|0.4%|
|1 / rocksdb|1,502 (1,103–1,881)|1147.4/2912.8|5.01/16.09/41.30|7.3|0.6%|
|19 / plain|31,355 (16,456–36,143)|454.1/1692.7|1.32/7.00/34.82|38.2|5.6%|
|19 / move|33,252 (28,082–36,972)|452.3/1684.5|0.23/5.64/18.31|12.4|2.1%|
|19 / sqlite|15,570 (9,562–18,940)|1181.3/2124.1|0.38/6.98/12.19|22.7|1.7%|
|19 / lmdb|19,285 (11,985–23,244)|894.0/2244.9|0.24/1.25/4.58|7.5|0.7%|
|19 / redb|28,494 (19,662–35,842)|616.6/1708.1|0.28/1.23/1.76|10.1|1.5%|
|19 / rocksdb|16,697 (10,804–19,729)|1088.8/2296.6|1.37/6.00/28.44|37.0|2.8%|
|99 / plain|132,762 (89,707–154,463)|473.3/1851.9|1.24/3.82/18.03|149.5|20.2%|
|99 / move|143,129 (94,987–183,523)|490.3/1826.5|0.13/2.83/10.39|36.3|5.2%|
|99 / sqlite|72,948 (39,594–84,351)|1188.7/3716.2|0.30/3.38/10.89|54.8|3.9%|
|99 / lmdb|88,095 (71,222–111,785)|965.3/2191.3|0.18/0.95/2.68|29.0|2.5%|
|99 / redb|143,779 (104,674–202,152)|594.5/1410.2|0.19/0.88/1.53|31.8|4.5%|
|99 / rocksdb|71,330 (46,238–95,282)|1089.1/2302.3|1.09/4.35/17.49|140.0|9.7%|

![更新直後の検索と偏り](measurements/points378.svg)

99件のmoveは143,129操作/sでredbの143,779と近いが、点検索p99は2.83対0.88 µs。plain比で読取一括が149.5→36.3 µsに短縮し、総時間の5.2%まで低下した。1件は直前の書き込みを読む特殊条件。moveの更新キー列から異なる32キーの上限で区間切替を再現すると、99件条件で切替想定36回の書込中央値は1,613 µs、ほか1,500回は492 µs。区間切替の内訳は未計測で、同期やファイル再オープンの寄与は未確定。

### 379. ログ切替時の書き込みを工程別に測る

[全試行](measurements/rotation379.csv)・[再現手順](README.md#rotation-timing)。Claudeと検討し、一時コピーのRust実装に計測点を追加。第378節のmoveだけを同じ12入力、3読取数で測定。WSL ext4、CPU 0–7、release。4,608同期更新、182,784検索と再開結果を照合。異なる32キーで区間を区切る参照モデルと実際の切替位置を照合。各36切替の処理別中央値（µs）。joinはfinishからrefreshを引いた時間で初回は待機なし。pinはビュー取得、openは新しい区間の構築、cloneは旧区間の退避、spawnはワーカー起動、appendは新ログ最初の書き込みと同期・メモリ反映を含む。各区間には周辺処理も含み、合算した中央値ではない。

|読取数|join|refresh|pin|open|clone|spawn|append|
|---|---:|---:|---:|---:|---:|---:|---:|
|1|4.3|29.5|9.3|9.9|1.5|38.8|1439.1|
|19|14.1|28.3|8.8|10.9|1.5|41.9|1420.6|
|99|21.0|26.3|9.7|10.9|1.8|38.8|1328.0|

![ログ切替の内訳](measurements/rotation379.svg)

再オープンは約10 µs。最大は新ログの最初の追記で約1.3〜1.4 ms。ワーカーの同時書き込みとの競合、先頭領域の初回書き込み、同期自体の寄与はまだ分離していない。再オープンの省略は優先しない。

### 380. 新しいログの最初の追記で書き込みと同期を分ける

[全件](measurements/rotation380.csv)・[手順](README.md#rotation-timing)。第379節と同じWSL ext4、CPU 0–7、releaseの一時コピーで write_all と sync_data を別々に計時。全4,608回の追記、182,784検索、再開後全件を照合。initialは各試行最初の1件、rotatedは切替直後、ordinaryは残り。appendは符号化・同期・メモリ反映込み。各欄は全対象の中央値/p99（µs）。12件と36件のp99は最大値。

|読取数 / 種別|件数|write_all|sync_data|append|
|---|---:|---:|---:|---:|
|1 / initial|12|10.4/24.6|1251.0/1883.1|1270.9/1930.0|
|1 / rotated|36|10.1/35.4|1420.5/6119.7|1431.9/6149.0|
|1 / ordinary|1488|2.4/24.1|459.1/1258.5|464.0/1271.8|
|19 / initial|12|13.9/37.1|1204.8/3818.9|1217.4/3862.8|
|19 / rotated|36|12.9/46.2|1512.4/3738.0|1529.5/3770.5|
|19 / ordinary|1488|2.6/21.8|500.6/2321.4|505.6/2351.7|
|99 / initial|12|16.7/30.8|1488.1/2220.4|1516.8/2240.8|
|99 / rotated|36|14.2/58.3|1616.4/5565.0|1644.7/5598.3|
|99 / ordinary|1488|2.4/22.9|493.8/2007.9|499.2/2014.3|

![書き込みと同期](measurements/rotation380.svg)

99件読み取りの切替直後では書き込み14.2 µs、同期1,616.4 µs。最初のログも同期1,488.1 µsで、旧ログの公開と競合しない初回にも遅延がある。疎ファイルで初めて領域を使用する影響を次に検証する。今回の観測だけでは物理SSDやファイルシステム内部の原因は特定できない。

### 381. 固定長の予備ログで先頭1バイトを準備時に書き込む

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/59afc83)・[全試行](measurements/prime381.csv)・[手順](README.md#rotation-timing)。Claudeと協議し、with_fixed_priming を追加。排他的に新規作成した固定長の予備ログだけに、長さ設定後、同期前に位置指定で先頭のゼロを再度書く。カーソルは進めない。既定の疎ファイル方式、既存ログ、可変長ログ、成功応答の同期条件は維持。

第378節のmoveで計測用コードを挿入しないrelease版を使用。WSL ext4、CPU 0–7、12入力、順序を反転。9,216同期更新、365,568検索、再開後全行を照合。各試行の3切替の書込中央値と、全128書込のp99を計算して12試行の中央値を表示。操作/sは初期準備・最終チェックポイント込み。時間はµs。

|読取数 / 方式|操作/s（最小–最大）|切替書込|書込p99|初期準備|最終処理|
|---|---:|---:|---:|---:|---:|
|1 / sparse|3,551 (1,902–4,169)|1464.6|1534.7|1233.9|3586.9|
|1 / prime|3,804 (2,178–4,234)|672.2|1174.1|1534.3|3733.8|
|19 / sparse|35,613 (23,370–42,980)|1570.3|1598.6|1241.6|3404.9|
|19 / prime|34,132 (17,189–41,861)|690.8|1091.6|1768.4|3874.6|
|99 / sparse|163,771 (102,388–199,821)|1524.7|1562.3|1332.5|3572.2|
|99 / prime|170,802 (111,769–205,665)|690.2|1141.8|1492.8|3535.3|

![固定長予備ログ先頭の事前書き込み](measurements/prime381.svg)

切替書込は全条件で約半分になった。99件では1,525→690 µs、全書込p99も1,562→1,142 µs。初期準備は重くなり、19件の総処理量は約4%低下。物理ブロックの割当はOS依存であり、先頭以外の領域や実機SSDでの効果は未確認。

プロセス終了テストを準備中・準備後・切替後について追加。Leanの primeFixedEmpty と primeFixedRecovery で、初期ゼロ列の先頭へのゼロ書込の前後で空ログとして復旧できることを確認。位置指定書込や同期そのものはOSの契約に依存する。既存のAeneas対象は再抽出一致。新しいファイル操作は抽出対象外。

### 382. 予備ログの事前書き込みを5エンジンで再比較

[全試行](measurements/points382.csv)・[再現手順](README.md#skewed-point-mix-including-immediate-readback)。第378節と同じ入力・条件でplainをprimeに変更。primeはmoveに第381節の先頭ゼロ書込を追加した構成。CPU 0–7、WSL ext4、release、各12試行、順序を巡回・反転。27,648同期更新と1,096,704検索の結果、再開後の全行を照合。初回準備と最終処理を含む。各試行の統計の中央値。

|読取数 / 構成|操作/s（最小–最大）|書込 p50/p99 µs|点検索 p50/p99/p99.9 µs|読取一括平均 µs|読取時間比率|
|---|---:|---:|---:|---:|---:|
|1 / prime|3,727 (3,034–4,245)|433.6/1184.2|0.09/0.51/0.64|0.2|0.0%|
|1 / move|3,138 (1,761–3,612)|497.7/1836.5|0.10/0.42/0.64|0.3|0.0%|
|1 / sqlite|1,331 (1,048–1,675)|1330.5/3203.2|7.31/22.16/38.56|20.0|1.3%|
|1 / lmdb|1,951 (1,464–2,318)|910.8/1895.3|0.82/6.01/9.43|1.9|0.2%|
|1 / redb|2,796 (1,670–3,375)|632.5/1580.2|0.90/2.88/4.38|3.4|0.5%|
|1 / rocksdb|1,669 (999–1,882)|1097.5/2051.7|4.91/17.65/32.92|6.7|0.6%|
|19 / prime|34,461 (21,361–43,410)|473.9/1180.2|0.27/6.93/19.54|13.7|2.2%|
|19 / move|33,177 (19,675–38,797)|458.9/1691.9|0.25/5.72/26.05|14.0|2.4%|
|19 / sqlite|15,669 (11,035–19,547)|1154.9/1984.9|0.37/8.39/18.90|24.7|2.0%|
|19 / lmdb|19,458 (10,026–23,441)|937.0/2111.0|0.25/1.57/5.49|8.2|0.8%|
|19 / redb|29,953 (19,861–41,623)|593.5/1892.4|0.28/1.50/3.60|10.3|1.5%|
|19 / rocksdb|17,141 (8,236–20,227)|1107.1/1811.9|1.47/6.38/29.21|36.5|2.8%|
|99 / prime|172,507 (121,014–193,547)|456.9/1016.5|0.13/2.51/8.06|31.7|5.4%|
|99 / move|162,007 (123,323–188,818)|453.8/1764.9|0.13/2.49/9.29|32.9|5.4%|
|99 / sqlite|73,024 (49,200–90,778)|1184.6/3125.2|0.31/3.88/11.72|58.5|4.2%|
|99 / lmdb|92,525 (63,121–113,092)|939.6/2450.2|0.17/1.02/2.40|26.3|2.5%|
|99 / redb|148,845 (105,756–169,818)|585.5/1525.5|0.19/0.97/1.94|32.2|4.9%|
|99 / rocksdb|76,513 (34,363–88,062)|1053.6/1789.7|1.23/4.73/16.67|148.8|11.1%|

![同期更新とキャッシュ引継ぎ](measurements/points382.svg)

99件でprimeは毎秒172,507操作、moveは162,007操作。書込p99は1,765→1,017 µsだが、検索p99は2.49→2.51 µs。処理量の試行範囲には重なりがある。

Claudeの提案で、初回ビューを引き継げる最初の切替を除き、第2・第3切替以降を直後4バッチとそれ以降に分割。各バッチの先頭の更新直後読み取りを除いた。redbは同じ入力位置の対照群。異なる32キーの上限から切替位置を再現した。短い区間のp99.9は最大値に近い。

|読取数 / 方式 / 区間|p50 µs|p99 µs|p99.9 µs|
|---|---:|---:|---:|
|19 / move / first4|0.79|18.21|104.49|
|19 / move / later|0.26|5.23|9.88|
|19 / prime / first4|0.66|10.66|14.43|
|19 / prime / later|0.28|5.73|10.73|
|19 / redb / first4|0.28|1.06|1.32|
|19 / redb / later|0.27|1.14|2.09|
|99 / move / first4|0.18|4.27|18.58|
|99 / move / later|0.12|1.97|6.79|
|99 / prime / first4|0.17|3.74|12.84|
|99 / prime / later|0.13|2.26|7.28|
|99 / redb / first4|0.20|0.90|2.17|
|99 / redb / later|0.19|0.89|1.49|

99件のprimeでは切替直後のp99は3.74 µs、その後2.26 µs。redbは同じ位置で0.90、0.89 µs。切替直後に限らず差が残る。ページの再取得、デコード、並行する公開処理の影響は分離できていない。

### 383. ログ切替をまたいで変更されていないページのデコード結果を引き継ぐ

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/9263bf9)・[全試行](measurements/points383.csv)・[手順](README.md#skewed-point-mix-including-immediate-readback)。Claudeと検討し、with_pinned_page_reuse を追加。従来のprimeにこの選択肢を加えたものがinherit。旧版の保護を保ったまま次の版を取得し、保護用ファイルとページファイルのデバイス番号・inodeをそれぞれ照合する。排他所有するパイプライン内で同じ領域の保護期間が重なり、世代と末尾が進み、新ルートが追記領域にあり、予算・方式が同じ場合だけ引き継ぐ。旧ルートから探索は始めない。到達不能なエントリもFIFOの上限に含む。既定は無効。

第382節と同条件・同じ12入力（WSL ext4、CPU 0–7、release、単一クライアント）。各幅で巡回・逆順、27,648同期更新と1,096,704検索、再開後全行を検算。準備と最終処理込み。各試行の統計の中央値。

|読取数 / 構成|操作/s（最小–最大）|書込 p50/p99 µs|点検索 p50/p99/p99.9 µs|読取一括平均 µs|読取時間比率|
|---|---:|---:|---:|---:|---:|
|1 / prime|3,645 (596–4,189)|463.0/969.8|0.09/0.28/0.58|0.2|0.0%|
|1 / inherit|3,369 (603–4,430)|501.3/1123.2|0.09/0.29/0.38|0.2|0.0%|
|1 / sqlite|1,518 (249–2,126)|1238.4/2496.3|7.17/16.07/27.00|17.4|1.3%|
|1 / lmdb|2,089 (327–2,206)|930.3/1847.2|0.84/4.73/6.19|1.9|0.2%|
|1 / redb|2,893 (719–4,305)|625.6/1605.3|0.81/1.97/2.24|3.7|0.5%|
|1 / rocksdb|1,584 (321–2,006)|1128.8/3256.2|5.05/14.45/19.93|6.5|0.5%|
|19 / prime|33,594 (6,611–41,983)|482.3/1253.9|0.25/6.10/25.27|12.8|2.1%|
|19 / inherit|35,754 (6,655–38,857)|454.3/1275.6|0.24/5.71/20.90|11.8|2.2%|
|19 / sqlite|16,587 (3,852–20,506)|1126.5/1824.4|0.36/7.16/12.21|23.4|1.9%|
|19 / lmdb|20,389 (3,702–22,974)|930.0/1743.0|0.26/1.40/4.47|7.7|0.8%|
|19 / redb|30,960 (7,468–38,916)|594.0/1819.9|0.27/1.31/2.40|9.5|1.5%|
|19 / rocksdb|15,852 (3,545–20,649)|1137.9/2610.4|1.45/6.95/27.30|36.5|3.0%|
|99 / prime|170,065 (29,431–211,657)|454.7/1033.9|0.12/2.51/7.39|31.0|5.1%|
|99 / inherit|175,250 (119,485–205,200)|448.0/920.6|0.13/2.60/8.25|29.7|5.0%|
|99 / sqlite|77,720 (59,518–106,869)|1195.3/2253.1|0.31/4.06/9.24|56.1|4.2%|
|99 / lmdb|99,209 (29,077–125,649)|948.0/1747.1|0.17/0.86/1.75|24.7|2.5%|
|99 / redb|153,568 (117,492–186,108)|581.4/1526.3|0.19/0.78/1.45|30.0|4.6%|
|99 / rocksdb|77,676 (17,149–95,941)|1070.7/1814.9|1.20/4.42/14.41|141.8|10.9%|

![キャッシュ引き継ぎ比較](measurements/points383.svg)

第2・第3切替後の最初の4バッチとそれ以降。直前の書き込みを読む各バッチ先頭を除く。redbは同じ入力位置の対照。

|読取数 / 方式 / 区間|p50 µs|p99 µs|p99.9 µs|
|---|---:|---:|---:|
|19 / inherit / first4|0.37|8.77|14.86|
|19 / inherit / later|0.23|5.31|12.27|
|19 / prime / first4|0.67|13.21|23.39|
|19 / prime / later|0.25|5.13|11.13|
|19 / redb / first4|0.27|0.98|1.12|
|19 / redb / later|0.25|0.95|1.46|
|99 / inherit / first4|0.15|4.14|12.20|
|99 / inherit / later|0.14|2.36|6.64|
|99 / prime / first4|0.18|3.68|18.68|
|99 / prime / later|0.12|1.97|5.81|
|99 / redb / first4|0.18|0.76|1.24|
|99 / redb / later|0.18|0.73|1.17|

切替直後の検索p99は19件で13.21→8.77 µs、99件で3.68→4.14 µs。99件の読取一括は31.0→29.7 µsとなったが、総処理量は試行の幅が大きく一律の改善とは言えない。

Leanの inheritedPool と inheritedRead は、既存ページ列が保存される追記のもとで予算とキャッシュの正しさが保たれ、読み取りが新しいファイルと一致することを示す。ファイルロック自体やinode判定は証明対象外。既存Aeneas対象は再抽出一致。Rustでは1ページと256ページの上限で更新を繰り返し、全キーと不存在、再開後の内容を照合。

### 384. 世代をまたいだルート専用枠と切替後のミス数

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/f80c09f)・[全試行](measurements/cache384.csv)・[手順](README.md#cache-misses-after-rotation)。Claudeと検討して第383節の引継ぎ時に旧ルートをFIFOから除き、専用枠を新ルートへ割り当てた。旧ルートが子になっていても必要なら再取得する。freshは引継ぎなし、inheritは第383節、retagは今回の実装。予備ログの事前書込は全方式で有効。WSL ext4、CPU 0–7、release、各12入力で全6順序を2巡。全9,216同期更新、543,744検索と再開後の全行を照合。

第2・第3切替から各4バッチとそれ以降を分離。先頭の更新直後読み取りは点検索分位からのみ除外。ミス・追い出しはバッチ当たりの差分、保有ページはバッチ終了時点。分位は各試行内で算出し12試行の中央値を表示。19件のfirst4は各試行144点しかなくp99.9は最大値。切替処理自体は読取時間に含まない。

|読取数 / 時期 / 方式|ミス|保有ページ|追い出し|一括 µs|p99 µs|p99.9 µs|
|---|---:|---:|---:|---:|---:|
|19 / first4 / fresh|18.00|50.62|0.00|23.12|14.20|19.39|
|19 / first4 / inherit|7.75|332.00|0.00|23.64|11.60|21.62|
|19 / first4 / retag|7.75|330.50|0.00|20.19|9.84|12.57|
|19 / later / fresh|4.71|157.51|0.00|14.75|6.80|13.77|
|19 / later / inherit|2.13|373.69|0.00|13.39|6.56|23.85|
|19 / later / retag|2.13|372.21|0.00|10.67|5.58|13.94|
|99 / first4 / fresh|44.25|138.50|0.00|56.93|3.90|22.58|
|99 / first4 / inherit|13.50|728.44|0.00|50.73|6.09|18.18|
|99 / first4 / retag|13.50|726.94|0.00|42.58|5.34|30.35|
|99 / later / fresh|8.50|317.43|0.00|30.51|2.48|7.12|
|99 / later / inherit|3.61|791.38|0.00|29.99|2.38|9.01|
|99 / later / retag|3.61|789.89|0.00|30.46|2.52|9.78|

![切替後のページミスと遅延](measurements/cache384.svg)

99件の直後でfreshからretagへミスが44.25→13.50、一括時間が56.93→42.58 µs。一方でp99は3.90→5.34 µsで、ミス削減だけでは遅い検索を解消できない。旧方式と比べると直後の一括時間は両幅とも短くなったが99件の後半で改善は見られない。保有数は到達不能ページの数ではない。FIFOの旧ルート位置検索は最悪で保有件数に比例し、引継ぎは引き続き任意。

Leanの retireRoot でFIFOの任意位置からの削除と使用量の減少、transferredRootRead で追記後に新ルートを取得しても読取結果が一致することを証明。既存のAeneas再抽出は一致。Rustの専用枠の配置やOSによる保護は抽出対象外。

### 385. 遅い点検索をログ・ページヒット・ミスに分類

[元の時間](measurements/cache384.csv)・[照合ラベル](measurements/classes385.csv)・[手順](README.md#classify-the-recorded-point-read-tails)。Claudeと検討し、測定中の個別カウンタ取得を避けるため第384節のfreshとretagを別プロセスで再生した。WSL ext4、CPU 0–7、release。各方式・幅12試行。時刻は元の測定だけを使用。各点の前後でヒット・ミスの差を取り、全3,060バッチで元の合計と一致することを確認した。オーバーレイの判定は書込列から再構成した現行・直前のログのキー集合と照合。結果と再開後全行を検算した。個別ラベルはキャッシュ挙動の決定性を仮定した再構成であり、元の実行中に直接記録したものではない。

先頭の更新直後読み取りを除く。Oはログで完結、Hは基底の全ページがヒット、Mは1ページ以上のデコード済みキャッシュミス。OSキャッシュのミスや実機I/Oを意味しない。各条件の全点をまとめた最近順位のp99（µs）。第384節の試行別p99の中央値と集計方法が異なる。右端は全体p99以上の点数で同値を含む。

|幅 / 時期 / 方式|O 件数 / p99|H 件数 / p99|M 件数 / p99|全体p99|遅い点 O/H/M|
|---|---:|---:|---:|---:|---:|
|19 / first4 / fresh|107 / 0.60|352 / 1.97|1,269 / 20.01|17.20|0/0/18|
|19 / first4 / retag|107 / 0.36|1,040 / 1.48|581 / 24.77|12.31|0/0/18|
|19 / later / fresh|950 / 0.70|8,626 / 1.79|2,466 / 16.48|8.44|0/5/116|
|19 / later / retag|950 / 0.56|9,805 / 1.29|1,287 / 18.96|6.45|1/5/115|
|99 / first4 / fresh|564 / 0.40|5,559 / 0.85|3,285 / 11.16|4.50|0/3/92|
|99 / first4 / retag|564 / 0.42|7,661 / 1.24|1,183 / 29.06|5.69|0/1/95|
|99 / later / fresh|5,004 / 0.32|55,513 / 0.89|5,045 / 10.71|2.81|0/31/625|
|99 / later / retag|5,004 / 0.30|58,175 / 1.02|2,383 / 17.85|2.75|3/45/608|

![遅い検索に占めるミスの割合](measurements/classes385.svg)

99件の切替直後のretagで9,408点のうちミスを含むのは1,183点（12.6%）だが、全体p99以上では96点のうち95点（99.0%）。freshからミスが減っても残ったミスのp99は11.16→29.06 µs。対象となる点が変わるため、引継ぎが個々のミスを遅くしたとは断定できない。次の切り分け対象は位置指定読み取り、復号と経路選択、キャッシュ登録。

### 386. ミス時の位置指定読み取り・復号・登録を分ける

[生データ](measurements/misses386.csv)・[手順](README.md#classify-the-recorded-point-read-tails)。Claudeと相談し、一時コピーだけに計測点を追加。第385節の2方式×2幅×12入力をWSL ext4、release、CPU 0–7で順序を入れ替えて再生。検索と再開後の全行を検算し、17,499件のミス位置が前節と一致することを照合した。

各条件のミスを含む点検索を総時間で並べ、遅い方から10%（切上げ）を選んだ。各工程は同じ検索群での平均µs。複数ページでミスした場合は検索ごとに合算。読取は位置指定読み取りの開始から復号コールバックに入るまで、復号・経路は登録直前まで。総時間はヒットしたページやログの確認、計測負担も含む。

|幅 / 時期 / 方式|対象数 / ミス検索数|読取|復号・経路|登録|総時間|
|---|---:|---:|---:|---:|---:|
|19 / first4 / fresh|127/1269|4.46|1.42|1.17|8.35|
|19 / first4 / retag|59/581|6.86|3.42|0.64|12.67|
|19 / later / fresh|247/2466|4.84|1.88|0.41|8.39|
|19 / later / retag|129/1287|4.87|3.77|0.32|9.74|
|99 / first4 / fresh|329/3285|3.68|1.44|1.07|6.75|
|99 / first4 / retag|119/1183|8.09|3.98|0.38|13.26|
|99 / later / fresh|505/5045|3.99|1.46|0.38|6.63|
|99 / later / retag|239/2383|5.54|3.67|0.65|10.92|

![ミス検索の内訳](measurements/misses386.svg)

99件の切替直後のretagでは読取が8.09 / 13.26 µsで最大。復号・経路も3.98 µsを占める。スケジューリングやOSキャッシュの状態も影響する経過時間であり、ストレージの物理的な待ち時間ではない。

### 387. 区間切替時に固定された基底の読み取りをmmapにする

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/2934c4b)・[全試行](measurements/points387.csv)・[手順](README.md#mapped-frozen-redo-views)。Claudeと検討し、Linuxのmmap機能に unsafe な with_frozen_mapping を追加。専用ディレクトリで外部変更を排除し、旧版の領域を共有ロックで保護したまま公開済み末尾までを読み取り専用でマップする。ワーカーはその先に追記する。初期区間と独立した読み取りセッションは位置指定読み取り。外部からの上書き・切り詰め等を排除できない環境では使えない。アクセス時の障害でSIGBUSの可能性がある。既定は変更なし。

第383節と同じ入力、WSL ext4、CPU 0–7、release、各12試行、巡回・逆順。inheritは第384節以降のルート専用枠更新と予備ログ先頭の事前書込あり。mappingはこれにランダム助言付きマッピングを追加。設定時間は切替時の書込に含めた。27,648同期更新、1,096,704検索と再開後の全行を照合。初回準備と最終処理込み。各試行の統計の中央値。

|読取数 / 構成|操作/s（最小–最大）|書込 p50/p99 µs|点検索 p50/p99/p99.9 µs|読取一括平均 µs|読取時間比率|
|---|---:|---:|---:|---:|---:|
|1 / mapping|3,698 (3,105–3,968)|449.1/1144.6|0.09/0.29/0.35|0.2|0.0%|
|1 / inherit|3,843 (1,965–4,382)|448.1/933.7|0.09/0.23/0.33|0.2|0.0%|
|1 / sqlite|1,670 (875–2,024)|1070.2/2473.0|5.42/19.95/33.18|15.1|1.2%|
|1 / lmdb|1,894 (1,503–2,351)|970.5/1734.5|0.82/4.36/5.66|2.1|0.2%|
|1 / redb|3,272 (2,601–3,957)|559.0/1368.7|0.69/2.00/2.30|2.9|0.5%|
|1 / rocksdb|1,721 (1,233–2,253)|1051.6/1784.3|5.04/18.27/30.68|7.3|0.6%|
|19 / mapping|34,920 (28,133–38,676)|461.2/1175.3|0.24/5.08/23.42|10.8|1.9%|
|19 / inherit|35,768 (25,501–38,947)|455.1/1149.2|0.25/6.32/20.99|12.8|2.2%|
|19 / sqlite|15,465 (12,493–19,205)|1171.1/2217.4|0.35/7.57/17.00|23.1|1.8%|
|19 / lmdb|20,630 (14,621–22,531)|902.1/1835.7|0.24/1.62/4.58|7.5|0.8%|
|19 / redb|31,947 (22,802–36,795)|565.3/1443.3|0.28/1.23/2.22|9.6|1.5%|
|19 / rocksdb|17,305 (8,970–19,507)|1049.8/1647.8|1.31/6.57/22.08|33.6|2.8%|
|99 / mapping|170,621 (146,622–195,075)|453.1/1121.0|0.13/1.73/7.79|26.7|4.6%|
|99 / inherit|167,479 (143,268–209,627)|463.6/1063.9|0.12/2.51/9.03|29.7|5.1%|
|99 / sqlite|74,284 (62,747–96,874)|1207.7/1922.3|0.32/3.97/12.55|61.4|4.4%|
|99 / lmdb|95,521 (87,989–117,415)|945.6/1762.5|0.17/0.87/2.29|25.0|2.5%|
|99 / redb|157,364 (118,556–190,854)|550.3/1433.5|0.19/0.89/1.66|30.8|4.9%|
|99 / rocksdb|71,837 (63,528–90,162)|1139.7/2196.8|1.19/4.63/14.37|144.0|10.4%|

![固定版のマッピング](measurements/points387.svg)

第2・第3切替後の先頭4バッチとそれ以降。直前の更新を読む各バッチ先頭を除外。redbは同じ入力位置の対照。

|読取数 / 方式 / 区間|p50 µs|p99 µs|p99.9 µs|
|---|---:|---:|---:|
|19 / inherit / first4|0.42|9.12|17.09|
|19 / inherit / later|0.27|5.68|11.97|
|19 / mapping / first4|0.31|8.37|16.98|
|19 / mapping / later|0.27|2.88|10.79|
|19 / redb / first4|0.25|0.95|1.20|
|19 / redb / later|0.26|1.05|1.66|
|99 / inherit / first4|0.16|4.75|24.44|
|99 / inherit / later|0.13|1.94|7.38|
|99 / mapping / first4|0.14|2.88|9.87|
|99 / mapping / later|0.13|1.05|5.32|
|99 / redb / first4|0.19|0.72|1.43|
|99 / redb / later|0.18|0.79|1.39|

99件の検索p99は2.51→1.73 µs、切替直後は4.75→2.88 µs。ただし書込p99は1,064→1,121 µs。1件・19件では総処理量の中央値も低下した。試行の幅が重なり、常に速いとは言えない。

Leanの frozenMappingExact は固定版のページ列に追記した後も元の長さで制限した読み取り経路が元の版と一致することを示す。OSのマッピング、排他、ファイル不変性の成立は前提。Rustでマッピングあり・なし、1ページと256ページの上限で全キー・不存在・再開結果を検査。既存Aeneas対象の再抽出は一致し、マッピング自体は抽出対象外。

### 388. 固定版のページテーブルをいつ準備するか

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/dc0e692cab2d5b6790bee01f67397de089ea47d3)・[全試行](measurements/prefault388.csv)・[再現手順](README.md#frozen-mapping-prefault-388)

§387のランダムアクセス用 mmap で、必要時に読む既定の lazy、ログ切替時に呼び出し側で準備する inline、公開スレッドで準備する worker を比較。Linux の MADV_POPULATE_READ に要求する先頭範囲は実験用に 4 MiB まで。常駐量を制限する機能ではなく、準備できなかった部分は通常の読み取りに従う。worker は公開を遅らせる可能性がある。

WSL2 Linux 6.18、ext4、CPU 0–7、release。16,384件で同期更新1回ごとに19または99回検索。直後の読み戻し、過去の更新キー、上位10%に90%集中する乱択を含む。各128更新、3方式の全6順序を4巡し同じ入力で照合。合計18,432更新と1,087,488検索。準備と終了待ちを含む処理量、各試行内の遅延（µs）、子プロセス全体のフォールト数をそれぞれ24試行の中央値で表示。勝数は同一入力で処理量がlazyを上回った回数。切替直後は2・3回目の切替から4更新分の検索で、直後の読み戻しを除く。

|読取数 / 方式|ops/s 中央 [最小–最大]|対lazy勝数|書込p99|切替時書込中央値|検索p99|検索p99.9|切替直後p99|minor / major|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|19 / lazy|36,615 [27,549–41,738]|—|954.7|716.0|4.30|13.11|7.17|270 / 0|
|19 / inline|36,687 [26,799–42,177]|10|1015.9|716.1|3.92|11.66|5.96|272 / 0|
|19 / worker|37,011 [23,656–43,228]|12|884.1|698.8|3.89|10.20|5.21|272 / 0|
|99 / lazy|173,778 [85,664–204,551]|—|975.9|720.4|1.62|7.37|2.77|384 / 0|
|99 / inline|177,519 [108,662–206,999]|14|992.5|698.6|1.56|6.45|2.27|384.5 / 0|
|99 / worker|174,725 [74,072–209,782]|13|894.7|712.1|1.47|6.03|2.28|385.5 / 0|

![検索p99](measurements/prefault388.svg)

19検索で worker の切替直後p99が7.17から5.21 µsに短縮。一方、処理量の勝数は12/24、99検索でも13/24。フォールト数の低下も確認できず、ページの準備がどこまで成功したかは未計測。メモリ不足時のディスクI/O削減には外挿せず、既定はlazyを維持する。

Lean 4 の prefaultReads は固定したページ列への追記を前提に、準備済み領域が任意の部分集合でも読み取るページが一致することを証明。OSの実行やファイルの不変性は証明対象外。Rustの回転・再開テストで両方式を検査し、既存Aeneas対象の再抽出は一致。新しいOS呼び出しは抽出対象外。

### 389. 同じ論理データでも必要なメモリが違う

[測定コード](https://github.com/YoshiakiNishimura/persist-collections/commit/0be2758)・[生データ](measurements/ram389.csv)・[再現手順](README.md#preload-under-memory-pressure)。Claudeと検討し、全ファイルを順に読み込んでも残りきらない条件を追加。論理256 MiB、WSL2 ext4、release、CPU 3、swapなし。専用ファイルをゲストキャッシュから退避後、同じcgroup内で事前読み込み。上限はプロセスとファイルキャッシュ等の合計。起動と事前読み込みを除く検索時間。§388のログ切替とは別の固定版ベンチマーク。

90%が10%のキーに集中し、最初の4,096件の7/8地点で集中先の物理配置を連続から分散またはその逆に切り替える。両方向各6回、方式と上限の順を変更。5エンジン6方式×3上限×12入力×8,192検索、計1,769,472件を照合。処理量とゲスト読込量は2周合計から算出した12試行の中央値、p99は各周のp99の中央値。上限到達は準備を含むmemory.eventsのmaxによる。

|方式|DB MiB|上限 MiB|検索/s 中央 [最小–最大]|p99 µs|KiB/検索|上限到達試行|
|---|---:|---:|---:|---:|---:|---:|
|pread|342.0|256|13,500 [7,160–16,118]|302.4|2.136|12/12|
|pread|342.0|384|630,076 [84,355–835,185]|4.9|0.000|0/12|
|pread|342.0|512|662,622 [93,449–835,433]|3.7|0.000|0/12|
|mapped|342.0|256|14,135 [11,074–17,802]|277.0|1.971|12/12|
|mapped|342.0|384|1,103,033 [181,028–1,277,963]|4.0|0.000|0/12|
|mapped|342.0|512|1,029,646 [188,107–1,302,842]|4.0|0.000|0/12|
|lmdb-random|342.9|256|15,754 [9,022–19,282]|272.6|2.033|12/12|
|lmdb-random|342.9|384|1,248,772 [53,983–1,367,562]|3.9|0.000|0/12|
|lmdb-random|342.9|512|1,199,041 [22,121–1,380,799]|4.1|0.000|0/12|
|redb|538.7|256|10,928 [7,900–15,194]|344.6|2.686|12/12|
|redb|538.7|384|14,273 [10,131–21,076]|297.3|2.209|12/12|
|redb|538.7|512|19,182 [12,194–25,364]|292.1|1.810|12/12|
|sqlite|342.2|256|13,415 [8,948–16,499]|304.0|2.412|12/12|
|sqlite|342.2|384|430,505 [55,098–595,924]|6.4|0.042|0/12|
|sqlite|342.2|512|369,293 [59,296–654,141]|13.0|0.039|0/12|
|rocksdb|262.2|256|114,856 [53,300–149,817]|170.6|0.233|12/12|
|rocksdb|262.2|384|281,226 [143,534–319,291]|10.1|0.000|0/12|
|rocksdb|262.2|512|267,056 [165,725–305,287]|13.5|0.000|0/12|

![メモリ上限別の検索速度とゲスト読込](measurements/ram389.svg)

persist-collections の mmap は256→384 MiBで約78倍。ゲストの読み込みが中央値で1.97 KiB/検索からゼロに落ちた。512 MiBへの増量でさらに速くなる傾向は見えない。256 MiBではRocksDBが約8.1倍速く、ファイルが約80 MiB小さく、検索当たり読込量は約1/8。容量だけの効果とは断定できない。redbは512 MiBでも全試行で上限に到達した。

これは全ファイル事前読み込み後の短い検索に限った比較。ゲスト読込はホストSSDの物理読込と一致せず、DB長は実際の作業集合と異なる。必要メモリの普遍的な閾値やDBサーバーの性能を示すものではない。

### 390. 全体が収まらないときに先頭だけ準備する

[測定コード](https://github.com/YoshiakiNishimura/persist-collections/commit/5db8121)・[生データ](measurements/ram390.csv)・[再現手順](README.md#bounded-prefix-under-pressure)。Claudeと検討し、§389の256 MiB上限・同じ12入力で、既存の warm_prefix に渡す範囲を変更。lazy は需要時、full は約342 MiB全体、bounded は先頭64 MiB。上限の1/4は比較用の設定。各方向6入力に準備順の全順列を割り当てた。clustered は連続から分散へ、scattered はその逆へ切り替わる。

今回は起動・事前読み込み・検索・検算・終了をすべて含む。計589,824件照合。各6試行の中央値、p99は各周のp99の中央値。検索KiBは準備を除くゲスト読込量。短縮回数は同一入力のlazyとの比較。

|方式 / 最初の配置 / 準備|総時間 ms [最小–最大]|件/s|準備 ms|検索p99 µs|検索KiB/件|需要時より短縮|
|---|---:|---:|---:|---:|---:|---:|
|pread / clustered / lazy|936.8 [745.1–1245.2]|8,747|0.0|317.4|3.57|—|
|pread / clustered / full|700.1 [507.3–736.2]|11,705|129.0|259.4|1.94|6|
|pread / clustered / bounded|516.5 [416.8–538.8]|15,869|24.6|280.6|3.74|6|
|pread / scattered / lazy|956.4 [743.2–1419.5]|8,585|0.0|341.5|3.48|—|
|pread / scattered / full|804.9 [730.1–1220.5]|10,187|126.4|293.1|2.47|6|
|pread / scattered / bounded|543.7 [387.3–796.7]|15,070|25.4|303.3|2.53|6|
|mapped / clustered / lazy|985.4 [787.2–1293.0]|8,420|0.0|309.8|3.57|—|
|mapped / clustered / full|701.3 [616.1–842.4]|11,690|131.0|269.5|1.95|6|
|mapped / clustered / bounded|526.1 [434.2–641.4]|15,576|22.1|266.2|1.86|6|
|mapped / scattered / lazy|1060.9 [837.0–1453.1]|7,755|0.0|403.2|3.48|—|
|mapped / scattered / full|865.9 [610.9–1163.7]|9,510|133.1|336.8|2.08|6|
|mapped / scattered / bounded|519.3 [417.9–617.9]|15,807|25.3|268.6|1.56|6|

![先頭64 MiBの準備と起動から終了までの時間](measurements/ram390.svg)

先頭64 MiBの準備で需要時より24組すべて短縮。mmapでは連続開始で985→526 ms、分散開始で1,061→519 ms。全体準備も需要時より速かった。preadの連続開始では検索中の読込量が減っておらず、全条件でI/O量の低下だけが短縮の理由とは言えない。

ソート済み一括投入で小さいキーが先頭側に偏る実験。更新で配置が変わる場合や末尾が高頻度の場合には未検証。ライブラリの既定方針・Leanモデル・抽出対象は変更していない。

### 391. 高頻度キーを反転し、先頭と末尾を同じ予算で準備

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/a69c979)・[全試行](measurements/ram391.csv)・[再現手順](README.md#reverse-the-hot-keys)。Claudeと設計を検討し、Unixの固定版 ReadSession に warm_range(start, bytes, scratch) と page_file_len() を追加。warm_prefix は開始位置0の特殊形。呼び出し側が物理範囲を指定し、公開済み末尾までに制限する。位置とキーの対応は配置に依存するため、コンパクション後に以前の位置を流用しても同じ効果は保証できない。

§390と同じ条件でキーを262143−kへ反転し、連続配置の人気キーを大きい側に移した。WSL2 ext4、release、CPU 3、上限256 MiB。需要時、末尾64 MiB、先頭64 MiBの3方式を全順列で交替。起動から検算・終了まで各6入力の中央値、p99は各周のp99の中央値。検索KiBは準備を除外。短縮は同一入力で需要時を上回った回数（各6組）。589,824件照合。

|方式 / 最初の配置 / 準備|総時間 ms [最小–最大]|件/s|準備 ms|検索p99 µs|検索KiB/件|需要時より短縮|
|---|---:|---:|---:|---:|---:|---:|
|pread / clustered / lazy|871.0 [797.5–1240.3]|9,428|0.0|272.8|3.57|—|
|pread / clustered / tail|464.4 [402.5–553.0]|17,658|22.1|195.1|1.83|6|
|pread / clustered / prefix|914.9 [690.2–1350.3]|8,972|31.1|315.3|4.51|2|
|pread / scattered / lazy|1006.3 [862.9–1197.5]|8,145|0.0|323.7|3.48|—|
|pread / scattered / tail|401.5 [350.9–510.0]|20,445|21.5|179.1|1.52|6|
|pread / scattered / prefix|819.0 [684.8–1330.0]|10,003|26.3|295.0|4.52|4|
|mapped / clustered / lazy|855.4 [803.9–1146.6]|9,582|0.0|284.2|3.57|—|
|mapped / clustered / tail|472.0 [406.9–809.4]|17,581|27.6|230.6|1.83|6|
|mapped / clustered / prefix|761.2 [720.5–1132.0]|10,768|22.5|273.7|3.10|5|
|mapped / scattered / lazy|876.1 [751.5–936.4]|9,361|0.0|283.8|3.48|—|
|mapped / scattered / tail|438.3 [359.6–527.4]|18,839|21.8|201.1|1.52|6|
|mapped / scattered / prefix|889.2 [707.6–1065.4]|9,364|19.6|296.8|3.09|3|

![高頻度キー反転時の総時間](measurements/ram391.svg)

末尾の準備で需要時より24組すべて短縮。mmap・連続開始の総時間は855→472 ms。先頭を準備するとpread・連続開始で871→915 msと悪化した。先読みの量だけでなく対象位置が重要。今回は位置を既知として与えた。実行時の自動検出は含まない。

Lean 4 の warmRangeExact は正のバッファ長で成功した分割読み取りが指定範囲と公開済み範囲の共通部分を過不足なく覆うこと、warmRangeReads は追記後も対象ページが同じことを示す。OSの投機的な先読みと実際の常駐は対象外。Rustで上限値、末尾超過、バッファ境界、追記後の旧版を検査。既存Aeneas抽出は一致。新しいI/O呼出し自体は抽出対象外。

### 392. ページ境界を優先するとメモリに収まらなくなる場合

[測定コード](https://github.com/YoshiakiNishimura/persist-collections/commit/5549d63)・[全試行](measurements/ram392.csv)・[再現手順](README.md#compare-physical-packing-under-preload)。Claudeと検討し、§389と同じ入力で境界調整だけを切り替えた。両方式ともmmap・ランダムアクセス助言、葉の予算はOSページサイズ（この環境で4,096バイト）。mapped は境界をまたぐ葉の前に空隙を置き、dense は詰めて書く。別々のファイルに同じ順序で一括投入。

論理256 MiB、WSL2 ext4、release、CPU 3。各上限でゲストキャッシュを退避し同一cgroup内で全ファイルを読み込んだ後の検索のみ。6入力×配置変化2方向、方式順を交替し上限順も変更。計589,824件照合。中央値と集計方法は§389と同一。

|方式|DB MiB|上限 MiB|検索/s 中央 [最小–最大]|p99 µs|KiB/検索|上限到達試行|
|---|---:|---:|---:|---:|---:|---:|
|mapped|342.0|256|13,352 [8,323–16,455]|329.4|1.972|12/12|
|mapped|342.0|288|17,310 [11,735–20,538]|232.9|1.770|12/12|
|mapped|342.0|384|1,100,379 [935,718–1,304,843]|3.7|0.000|0/12|
|dense|258.8|256|40,425 [23,255–59,078]|307.4|0.639|12/12|
|dense|258.8|288|1,204,403 [904,569–1,257,015]|3.4|0.000|0/12|
|dense|258.8|384|1,167,128 [915,577–1,261,819]|4.0|0.000|0/12|

![物理配置ごとの検索速度](measurements/ram392.svg)

密配置でファイル長が342.0→258.8 MiB（約24%減）。上限256 MiBで検索速度は約3倍、288 MiBでは約70倍。後者では密配置のみ上限到達がなく、ゲスト読込の中央値もゼロ。両方が収まる384 MiBでは試行範囲が重なる。256 MiBでは密配置でも§389のRocksDBの水準には届かない（別試行）。

§290の低温時には境界をまたがない利点がある。今回の差は1 KiB値の一括投入と全体を事前読み込みする条件に依存するため、固定の配置を全用途に推奨しない。既存の配置選択を使った測定であり、保存形式や既定値は変更していない。

### 393. キャッシュ予算から一括投入前に葉の配置を選ぶ

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/60f60af)・[全試行](measurements/ram393.csv)・[使い方](README.md#budgeted-leaf-placement)。Claudeと設計を検討し、LeafPlacement に Dense・Boundary・Adaptive を用意した。Adaptive は境界調整後の推定量が予算内なら境界調整を選ぶ。超過時は推定量の小さい方を選び、同量なら密配置にする。明示指定と従来の既定は維持。新規書込に作用し、既存の葉は移動しない。

§392の両ファイル長を作業集合の見積りとして使い、上限ごとに自動選択で再構築して実際の長さを検査。今回は上限全体を予算とみなす楽観的な実験。実際には他の用途の予約分を引く。OSページサイズは実機から取得。§392とは異なる検索シードで配置順と上限順を変更。WSL2 ext4、CPU 3、release、swapなし、論理256 MiB、mmap。全体の事前読込後の検索のみを測定。12入力×3配置×3上限×8,192検索で884,736件を検算。集計は§389と同じ。

|方式|DB MiB|上限 MiB|検索/s 中央 [最小–最大]|p99 µs|KiB/検索|上限到達試行|
|---|---:|---:|---:|---:|---:|---:|
|mapped|342.0|256|13,098 [8,377–19,043]|314.7|1.973|12/12|
|mapped|342.0|288|13,177 [9,028–17,608]|347.6|1.779|12/12|
|mapped|342.0|384|1,009,294 [947,946–1,200,078]|3.9|0.000|0/12|
|dense|258.8|256|39,400 [24,822–50,822]|348.0|0.656|12/12|
|dense|258.8|288|1,144,535 [924,180–1,247,688]|4.1|0.000|0/12|
|dense|258.8|384|1,087,549 [484,576–1,258,778]|4.2|0.000|0/12|
|auto-placement|258.8|256|35,084 [19,713–52,744]|351.6|0.646|12/12|
|auto-placement|258.8|288|1,064,256 [639,402–1,226,319]|3.6|0.000|0/12|
|auto-placement|342.0|384|1,166,453 [197,385–1,278,044]|4.1|0.000|0/12|

![メモリ予算による配置選択](measurements/ram393.svg)

256・288 MiBでは密配置、384 MiBでは境界調整を選んだ。288 MiBで境界固定の約1.3万件/sから自動で約106万件/sへ。256 MiBでは約2.7倍だがp99は315→352 µsに悪化。選択処理は一括投入前だけで、同じ配置を選んだ固定方式との検索速度差は選択コストを示さない。

Lean 4 の placementFits は推定上どちらかが収まれば選択結果も収まり、両方超過なら小さい方を選ぶことを示す。placementGap は既存の leafContained を使い、選択後の空隙が葉より小さく、空隙を入れた葉が境界をまたがないことを示す。Rustでは同額・ゼロ・最大値と超過を検査。既存Aeneas対象の再抽出は一致。選択式は手書きの数学モデル。実メモリ常駐や速度の最適性は保証しない。

### 394. DB作成前に標本から葉の配置別サイズを推定

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/4931a2a)・[実測と推定](measurements/ram394.csv)・[再現手順](README.md#estimate-leaf-placement-before-creating-a-database)。Claudeと検討し、LeafPlacement::estimate_predicted に順序付き標本を渡す方式を追加。実際の一括投入と葉分割・符号化を共用する。葉の長さに長さ欄を加え、境界調整の空隙を位置0から順に再現。両方を総件数と標本件数の比で切り上げて外挿し、呼び出し側の予備量を加える。推定時にはDBを開かない。

固定長1 KiB値262,144件から64件おきに4,096件を抽出。葉の予算と物理単位は実機OSのページサイズ、予備量は比較用の枝キャッシュ予算4 MiBを使用した。生成を含む推定時間は単発3.29 ms。CSVの推定列はこの一回分を各行に再掲。過去のDB長を選択に使用していない。

|配置|予備込み推定 MiB|作成後の実測ファイル長 MiB|差|
|---|---:|---:|---:|
|密配置|262.15|258.83|+1.28%|
|境界調整|345.44|342.04|+0.99%|

§393とは異なる検索入力。WSL2 ext4、CPU 3、release、swapなし。固定2方式と推定による自動選択の順序を交替し、構築後にファイル長を照合。上限3条件×3方式×12入力×8,192検索で884,736件を検算。全体事前読込後の検索時間のみ、集計は§389と同じ。

|方式|DB MiB|上限 MiB|検索/s 中央 [最小–最大]|p99 µs|KiB/検索|上限到達試行|
|---|---:|---:|---:|---:|---:|---:|
|mapped|342.0|256|9,505 [6,742–15,184]|436.9|1.977|12/12|
|mapped|342.0|288|13,145 [8,161–15,397]|339.6|1.782|12/12|
|mapped|342.0|384|1,035,014 [537,767–1,306,693]|4.2|0.000|0/12|
|dense|258.8|256|31,857 [13,817–58,402]|420.8|0.589|12/12|
|dense|258.8|288|1,041,737 [396,716–1,234,091]|4.6|0.000|0/12|
|dense|258.8|384|954,380 [292,014–1,245,932]|4.6|0.000|0/12|
|auto-placement|258.8|256|33,554 [20,381–48,795]|375.8|0.651|12/12|
|auto-placement|258.8|288|1,106,151 [794,184–1,203,524]|3.9|0.000|0/12|
|auto-placement|342.0|384|1,162,035 [74,272–1,282,199]|3.9|0.000|0/12|

![標本による配置選択](measurements/ram394.svg)

上限256・288 MiBで密配置、384 MiBで境界調整を選択。288 MiBで境界固定の約1.3万件/sに対し自動で約111万件/s。固定の密配置とは測定幅が重なる。予備込みの推定と実測ファイル長の差は必要RAMの予測誤差ではない。可変長、周期的な入力、更新後の断片化で精度が変わり得る。

Lean 4 の samplePlacementOrder は尺度変換による大小関係の保存、sampleScaleBudget は正の標本数かつ予備量が予算内のとき、切り上げ後の予算判定と整数積の比較の同値性を示す。標本の代表性は仮定。Rustで空標本、件数超過、桁あふれ、端数を検査。既存Aeneas対象の再抽出は一致し、新規推定処理は手書きモデル。

### 395. 行の長さが偏るときの標本抽出

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/5eb16c2)・[全試行](measurements/sample395.csv)・[再現手順](README.md#sample-contiguous-blocks-across-strata)。Claudeと検討し、stratified_blocks を追加。順序付きの行位置をほぼ等しい幅に分け、各区間から連続する行を指定数取り出す。標本抽出は配置や符号化から独立。乱数源を呼び出し側が選択する。

WSL2 ext4、CPU 3、release。65,536行中1,024行を使用。stride は64行おき、jitter は各64行から無作為に1行、block は16区間から連続64行ずつ。順を交替して24回、stride は同じ標本の再測定。予備1 MiB込みの推定後に両配置で構築、再開して計655,360件のキーと値を照合。実測は公開済みページファイル長。時間は標本生成から推定までの中央値。検索速度は測っていない。

fixed は1 KiB、periodic は256 Bと1,792 Bが32行ずつ交互、cluster は先頭75%が256 Bで残り3,328 B、bimodal は256 Bと1,792 Bをキーごとに疑似乱択、tail は約1/64が32 KiBで残り512 B。誤差は（推定÷実測−1）の百分率。境界配置の実測長の95%と105%を仮の予算として、前者で境界を選んだ回数と後者で密配置を選んだ回数を各24回中で集計。実測長を使うのは事後評価のみ。

|分布 / 標本|密配置誤差 %|境界誤差 % 中央 [p10–p90]|過小推定で境界選択 / 過大推定で密配置|推定 µs|
|---|---:|---:|---:|---:|
|fixed / stride|+1.3|+1.1 [+1.1–+1.1]|0 / 0|581|
|fixed / jitter|+1.3|+1.1 [+1.1–+1.1]|0 / 0|578|
|fixed / block|+1.3|+1.1 [+1.1–+1.1]|0 / 0|582|
|periodic / stride|-73.2|-76.0 [-76.0–-76.0]|24 / 0|175|
|periodic / jitter|+1.5|+16.6 [+12.2–+20.7]|0 / 24|1367|
|periodic / block|+1.3|+2.5 [+2.0–+3.5]|0 / 0|955|
|cluster / stride|+1.3|+1.3 [+1.3–+1.3]|0 / 0|646|
|cluster / jitter|+1.3|+1.3 [+1.3–+1.3]|0 / 0|651|
|cluster / block|+1.3|+1.3 [+1.3–+1.3]|0 / 0|642|
|bimodal / stride|+1.3|+0.6 [+0.6–+0.6]|0 / 0|1427|
|bimodal / jitter|+2.3|+1.8 [-0.6–+4.3]|0 / 2|1344|
|bimodal / block|+1.4|+1.9 [-1.2–+3.5]|0 / 0|1335|
|tail / stride|+21.9|+20.9 [+20.9–+20.9]|0 / 24|2396|
|tail / jitter|+1.0|+1.1 [-12.9–+15.0]|8 / 7|1752|
|tail / block|+1.0|+1.2 [-12.9–+12.5]|7 / 8|1888|

![境界調整時の推定誤差とばらつき](measurements/sample395.svg)

周期と抽出間隔が重なると小さい行だけを選び、境界配置を76%過小評価した。1行ずつ無作為にすると隣接行の組が変わり、逆に16.6%過大評価した。連続64行では中央値+2.5%。一方、まれな大きい値では連続標本でもp10〜p90が−12.9〜+12.5%。このケースで推定値だけを根拠に上限ぎりぎりまで割り当てるのは避けたい。

Lean 4 の stratumOrder と stratumBound はブロックが各区間の境界内かつ全件数以内に収まることを示す。Rustで余りと整数上限を検査。既存Aeneas対象の再抽出は一致。乱数の一様性や推定精度を証明したものではない。

### 396. 値の総バイト数が分かる場合の容量推定

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/6f2c4d4)・[全試行](measurements/sample396.csv)・[再現手順](README.md#estimate-with-known-payload-totals)。Claudeと検討し、LeafPlacement::estimate_with_payload を追加。標本の葉サイズから値本体のバイト数を引き、残るキー・ヘッダ・空隙などを件数比で外挿した後に、全件の値本体と予備量を加える。既存APIは総量不明の経路を使用。圧縮などで値の長さがそのまま加算できない場合、元の長さを渡してはいけない。

§395とは別の24シード。WSL2 ext4、CPU 3、release。各分布65,536行、標本16区間×連続64行、予備1 MiB、同じ標本で順序を交替。block は全体を標本から推定、known は既存の値総量、scan はメモリ上の既存の長さ配列を毎回合計。配列の作成とディスクからの取得は時間外。両配置を再開し計655,360件のキー・値を照合。誤差は実測ページファイル長に対する符号付き百分率。判定回数は§395と同じく実測境界配置長の95%・105%を仮の予算とした各24試行。時間は推定の中央値。

|分布 / 標本|密配置誤差 %|境界誤差 % 中央 [p10–p90]|過小推定で境界選択 / 過大推定で密配置|推定 µs|
|---|---:|---:|---:|---:|
|fixed / block|+1.3|+1.1 [+1.1–+1.1]|0 / 0|582|
|fixed / known|+1.3|+1.1 [+1.1–+1.1]|0 / 0|576|
|fixed / scan|+1.3|+1.1 [+1.1–+1.1]|0 / 0|591|
|periodic / block|+1.3|+2.2 [+1.4–+3.2]|0 / 0|930|
|periodic / known|+1.3|+2.2 [+1.4–+3.2]|0 / 0|966|
|periodic / scan|+1.3|+2.2 [+1.4–+3.2]|0 / 0|967|
|cluster / block|+1.3|+1.3 [+1.3–+1.3]|0 / 0|673|
|cluster / known|+1.3|+1.3 [+1.3–+1.3]|0 / 0|664|
|cluster / scan|+1.3|+1.3 [+1.3–+1.3]|0 / 0|677|
|bimodal / block|+1.9|+1.5 [-0.9–+4.0]|0 / 1|1319|
|bimodal / known|+1.3|+1.2 [-0.5–+2.1]|0 / 0|1303|
|bimodal / scan|+1.3|+1.2 [-0.5–+2.1]|0 / 0|1320|
|tail / block|+1.0|+1.2 [-12.9–+12.8]|7 / 8|1854|
|tail / known|+1.4|+1.5 [+1.3–+1.7]|0 / 0|1934|
|tail / scan|+1.4|+1.5 [+1.3–+1.7]|0 / 0|1913|

![値の総量を利用した場合の容量推定誤差](measurements/sample396.svg)

約1/64が32 KiBのtailでは、境界配置の誤差p10〜p90が−12.9〜+12.8%から+1.3〜+1.7%に縮小。既知総量を使うと推定時間は1.85→1.93 ms。配置判断の誤りは予算95%で7/24→0/24、105%で8/24→0/24。検索の加速や任意の分布に対する精度保証を示す結果ではない。

Lean 4 の payloadOrder と payloadBudget は既知量を分けても推定の大小関係を保ち、予算判定が残額との整数比較に帰着することを示す。Rustで全件標本、二重計上、不整合、桁あふれを検査。既存Aeneas再抽出は一致。入力総量の正確さとコーデックの加算性は利用側の前提。

### 397. 密配置で5エンジンを再比較し、アクセス助言と枝キャッシュを切り分ける

[測定実装](https://github.com/YoshiakiNishimura/persist-collections/commit/8225ca3)・[全試行](measurements/ram397.csv)・[再現手順](README.md#five-engine-dense-layout-and-advice-controls)。Claudeと検討し、全方式で検索後のプロセス匿名常駐量を測定。ピークやグループ全体の値ではない。WSL2 ext4、CPU 3、release、swapなし。論理256 MiB、各試行前にゲストキャッシュを退避し同じcgroup内で全ファイルを順に読む。起動・事前読み込みは時間外。RocksDBは圧縮なし、ブロックキャッシュ4 MiB。各DBのファイル順や事前読み込み直後の常駐位置は同一ではない。

PCの4方式は同一の密配置ファイル。dense はファイルとmmapの両方にランダムアクセスを指定。normal は両方を通常に、positioned は位置指定読み取りに、no-branch はデコード済み枝キャッシュなしに変更。上限2条件×8方式×16入力×8,192検索で2,097,152件照合。方式、上限、配置変化の順を交替。集計は§389に準拠。下段は256 MiBで各方向8入力の周別中央値（平均µs/件とゲストKiB/件）。1周目の7/8地点で集中先が連続から分散、または逆に変化する。

|方式|DB MiB|上限 MiB|検索/s 中央 [最小–最大]|p99 µs|KiB/検索|上限到達試行|匿名MiB|
|---|---:|---:|---:|---:|---:|---:|---:|
|dense|258.8|256|34,657 [19,479–51,570]|346.5|0.665|16/16|1.59|
|dense|258.8|272|1,067,921 [636,824–1,266,837]|3.9|0.000|0/16|1.59|
|normal|258.8|256|25,813 [16,842–37,062]|1510.4|49.032|16/16|1.59|
|normal|258.8|272|1,140,311 [671,312–1,227,370]|4.0|0.000|0/16|1.59|
|positioned|258.8|256|32,660 [18,899–46,086]|421.5|0.603|16/16|1.59|
|positioned|258.8|272|564,994 [340,909–651,332]|5.3|0.000|0/16|1.59|
|no-branch|258.8|256|38,911 [19,945–58,898]|400.5|0.587|16/16|0.38|
|no-branch|258.8|272|759,373 [603,111–876,716]|4.2|0.000|0/16|0.38|
|lmdb-random|342.9|256|12,456 [6,347–15,588]|363.8|2.029|16/16|1.17|
|lmdb-random|342.9|272|12,345 [6,443–16,386]|373.6|1.921|16/16|1.17|
|redb|538.7|256|10,361 [5,586–12,974]|425.0|2.764|16/16|4.56|
|redb|538.7|272|9,384 [6,584–11,670]|473.0|3.181|16/16|4.56|
|sqlite|342.2|256|12,214 [6,310–15,256]|378.2|2.333|16/16|4.54|
|sqlite|342.2|272|12,780 [6,768–15,718]|375.1|2.270|16/16|4.54|
|rocksdb|262.2|256|90,010 [51,025–116,427]|177.9|0.228|16/16|6.80|
|rocksdb|262.2|272|228,159 [112,495–293,264]|14.3|0.000|0/16|6.80|

|256 MiB / 方式|連続開始1周目|同2周目|分散開始1周目|同2周目|
|---|---:|---:|---:|---:|
|dense|46.4 / 1.00|6.6 / 0.13|14.1 / 0.29|44.4 / 1.25|
|normal|33.4 / 36.63|46.0 / 61.63|48.9 / 80.23|23.0 / 23.71|
|positioned|45.8 / 0.94|8.1 / 0.13|16.4 / 0.30|47.2 / 1.24|
|no-branch|42.0 / 0.94|5.2 / 0.10|14.7 / 0.27|50.6 / 1.01|
|lmdb-random|122.7 / 2.94|41.4 / 1.00|58.8 / 1.42|108.0 / 2.78|
|redb|124.6 / 3.59|61.1 / 1.57|107.9 / 2.29|114.2 / 3.49|
|sqlite|111.1 / 3.27|37.7 / 1.08|67.2 / 1.45|134.1 / 3.42|
|rocksdb|7.1 / 0.11|14.3 / 0.41|20.4 / 0.36|6.7 / 0.05|

![密配置の5エンジン比較](measurements/ram397.svg)

上限256 MiBではdenseが毎秒3.47万件、RocksDBは9.00万件。連続開始の1周目と分散開始の2周目で差が大きく、分散アクセス時は逆転した。枝キャッシュを外すと匿名常駐量は減るが、p99は346.5→400.5 µs。normal は検索当たりのゲスト読込が約74倍。上限272 MiBではdenseが毎秒107万件、RocksDBが23万件となり順位が変わる。

ゲストのread_bytesはホストSSDの実読込ではない。RocksDBとの差は圧縮の有無だけでは説明できず、ファイルの読み込み順と人気キーの位置の関係も未分離。

### 398. ファイルとマッピングのどちらの助言が効くか

[測定実装](https://github.com/YoshiakiNishimura/persist-collections/commit/6d32bd0)・[全試行](measurements/ram398.csv)・[手順](README.md#cross-file-and-mapping-advice)。Claudeとの検討を受け、§397の読込増幅を切り分けた。WSL2 ext4、CPU 3、release、上限256 MiB、同じ密配置ファイルを事前読込。両方ランダムを基準にファイルのみ通常、mmapのみ通常、両方通常の4通り。新しい12シード×2方向、各8,192検索で計786,432件を照合。指標は§397と同じ。下段は周別の平均µs/件とゲストKiB/件の中央値。

|方式|DB MiB|上限 MiB|検索/s 中央 [最小–最大]|p99 µs|KiB/検索|上限到達試行|匿名MiB|
|---|---:|---:|---:|---:|---:|---:|---:|
|dense|258.8|256|34,378 [17,571–59,609]|373.8|0.644|24/24|1.59|
|file-normal|258.8|256|36,063 [18,943–55,827]|347.1|0.650|24/24|1.59|
|map-normal|258.8|256|21,280 [13,033–30,874]|1858.6|56.397|24/24|1.59|
|normal|258.8|256|24,457 [15,810–35,990]|1576.8|53.351|24/24|1.59|

|256 MiB / 方式|連続開始1周目|同2周目|分散開始1周目|同2周目|
|---|---:|---:|---:|---:|
|dense|43.1 / 1.01|6.5 / 0.14|13.7 / 0.29|55.0 / 1.25|
|file-normal|41.4 / 1.00|6.5 / 0.14|12.8 / 0.29|49.3 / 1.23|
|map-normal|33.6 / 37.77|65.1 / 75.10|58.8 / 87.55|26.2 / 27.77|
|normal|29.3 / 32.62|49.8 / 68.19|57.1 / 84.35|23.5 / 26.61|

![ファイルとmmapのアクセス助言](measurements/ram398.svg)

ファイルだけを通常にしてもゲスト読込量は0.644→0.650 KiB/件。mmapだけを通常にすると56.397 KiB/件となり、p99も374→1,859 µs。今回のランダム点検索ではマッピングへのランダム指定が重要だった。両方ランダムでも残る連続配置時の遅れは別途調べる。§397・398はベンチマークのみの変更でライブラリや形式モデルの変更はない。

### 399. 同じ全量読み込みで、よく読む領域を最後に回す

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/e636297)・[生データ](measurements/ram399.csv)・[手順](README.md#rotate-warmup-order-on-a-pinned-file)。Claudeと検討し、Unixの固定版に warm_rotated(pivot, scratch) を追加。指定位置から末尾まで読み、先頭から指定位置の直前まで読む。今回は先頭約10%が高頻度と仮定し、128 KiBのバッファ幅に切り下げた27,131,904バイトを起点にした。通常順は起点0。どちらも同一の271,407,465バイトを要求する。ファイルの物理配置は変更しない。

WSL2 ext4、release、CPU 3、上限256 MiB、swapなし。密配置・mmapランダム指定。各回ゲストキャッシュを退避し、同一cgroup内で準備・観測・検索。90%が小さい側10%に集中するlowとキーを反転したhigh。§397の途中で集中先が変化する試験とは異なる。12シードで先行順を交替、計393,216件照合。総時間はプロセス起動、準備、mincore観測、検索、検算、終了を含み、cgroup作成を除外。中央値と範囲、検索p99は各周のp99の中央値。準備直後にゲストで不在のページ数を全体と先頭・末尾の同じ幅で測定。短縮は同じ入力で通常順から回転順を引いた総時間差。区間は対応する12組を復元抽出した1万回の中央値から算出。

|人気 / 順序|総時間 ms [最小–最大]|準備 ms|検索/s|p99 µs|検索KiB/件|不在ページ 全 / 先頭 / 末尾|
|---|---:|---:|---:|---:|---:|---:|
|low / forward|393.5 [333.8–506.6]|84.2|27,489|364.4|0.989|1024 / 1024 / 0|
|low / rotate|111.0 [105.5–142.1]|88.3|646,304|4.0|0.018|3072 / 0 / 0|
|high / forward|104.0 [97.2–125.2]|85.1|830,121|3.1|0.012|1024 / 1024 / 0|
|high / rotate|109.7 [101.0–153.5]|89.6|724,489|3.7|0.016|3072 / 0 / 0|

low は 12/12 組で短縮。短縮時間の中央値 +281.8 ms（95%区間 +253.2〜+323.1）。 high は 3/12 組で短縮。短縮時間の中央値 -3.7 ms（95%区間 -7.0〜-0.4）。

![高頻度キーの位置と準備順による総時間](measurements/ram399.svg)

lowでは先頭の不在ページ数の中央値が1,024から0となり、総時間が393.5→111.0 ms。全体の不在ページは逆に増加した。highではもともと末尾が残っており、回転の追加費用を回収できなかった。物理位置と人気の対応を既知とした実験であり、予測が外れる場合やコンパクション後の利得は保証しない。既定は変更していない。

Lean 4 の rotatedCoverage は成功時に要求するオフセット列が公開範囲の順列であることを既存の分割読み取り証明から導く。Rustで空バッファ、整数上限、末尾、追記後の固定版、最後に取得した内容を検査。既存Aeneas再抽出は一致。OSによる先読みや追い出しはモデル外。

### 400. 5エンジンの事前読み込み順を統一し、準備を含む時間で比較

[測定実装](https://github.com/YoshiakiNishimura/persist-collections/commit/5246a0d)・[全試行](measurements/ram400.csv)・[再現手順](README.md#matched-external-warming-across-five-engines)。Claudeと比較条件を検討し、§399の読み込み順を全エンジン共通の外部プログラムで試した。各DBの通常ファイルをパス順につないで一つのバイト列とみなし、先頭から読むforwardと、最初の10%を最後に読むrotateを比較。開始位置はOSページ32枚分のバッファ幅に切り下げ。1試行でその時点のファイル全量を1回要求した。ファイル長は異なり、複数ファイルでは先頭領域が小さいキーに対応するとは限らない。RocksDBは圧縮なし、ブロックキャッシュ4 MiB。dense は密配置のpersist-collectionsでmmapにランダム指定。

WSL2 ext4、release、CPU 3、上限256 MiB、swapなし。ゲストキャッシュ退避後、同一cgroup内で準備から終了まで実行。1 KiB値262,144行。検索の90%を10%のキーに集中させ、4,096件の1周目の7/8地点で連続配置から分散、またはその逆へ移行。新しい6シード×2方向で試行順を交替し、同一入力のハッシュを照合。5方式×2順序×12入力×8,192件で983,040件を全値照合。

総時間は共通プログラム内の列挙・準備・mincoreによる常駐確認・DBプロセス起動・検索・全件検算・終了を含む。作成・退避・cgroup起動は時間外。検索/sとゲストKiB/件は各試行の2周合計から計算。表は12試行の中央値、p99は各周のp99の中央値。不在ページは準備後の全体と先頭10%で観測。短縮時間は対応する総時間差で、95%区間は12組の復元抽出1万回。最後の表は方向別6入力の周平均の中央値。

|方式 / 順序|DB MiB|総時間 ms [最小–最大]|準備 ms|検索/s|p99 µs|検索KiB/件|不在ページ 全 / 先頭|
|---|---:|---:|---:|---:|---:|---:|---:|
|dense / forward|258.8|310.6 [243.3–393.2]|81.8|38,382|318.2|0.714|1153 / 1153|
|dense / rotate|258.8|129.6 [107.1–145.2]|87.6|241,286|95.7|0.090|3584 / 0|
|lmdb-random / forward|342.9|733.3 [660.3–902.5]|110.9|13,626|334.9|2.034|23040 / 8778|
|lmdb-random / rotate|342.9|340.7 [273.5–476.7]|122.7|39,898|291.0|0.605|25088 / 0|
|redb / forward|538.7|1284.4 [1089.6–2123.8]|168.8|7,533|486.3|3.966|73216 / 13791|
|redb / rotate|538.7|840.0 [593.3–1088.3]|187.6|12,836|440.3|3.112|75264 / 0|
|sqlite / forward|342.2|819.9 [653.8–1212.9]|115.5|11,843|346.0|2.418|22528 / 8761|
|sqlite / rotate|342.2|361.3 [292.0–585.6]|125.7|35,603|279.5|1.683|25088 / 0|
|rocksdb / forward|262.1|403.1 [374.1–551.5]|94.7|27,837|292.0|1.275|2304 / 2304|
|rocksdb / rotate|262.1|208.8 [183.7–258.8]|100.1|92,755|192.2|1.265|4096 / 0|

|方式|回転で短縮|短縮 ms 中央 [95%区間]|
|---|---:|---:|
|dense|12/12|+190.5 [+144.8, +211.7]|
|lmdb-random|12/12|+399.1 [+364.2, +447.9]|
|redb|12/12|+445.0 [+379.8, +493.5]|
|sqlite|12/12|+438.8 [+359.6, +512.4]|
|rocksdb|12/12|+205.7 [+172.2, +258.5]|

|平均 µs/件|連続開始1周目|同2周目|分散開始1周目|同2周目|
|---|---:|---:|---:|---:|
|dense / forward|39.0|6.6|11.9|48.4|
|dense / rotate|2.1|6.1|6.6|1.5|
|lmdb-random / forward|109.3|40.9|50.8|98.0|
|lmdb-random / rotate|14.8|41.7|39.3|5.1|
|redb / forward|158.3|113.8|155.8|100.9|
|redb / rotate|50.7|106.5|133.8|15.5|
|sqlite / forward|100.7|38.4|66.4|128.3|
|sqlite / rotate|13.7|37.1|45.1|16.2|
|rocksdb / forward|52.5|15.5|23.8|50.4|
|rocksdb / rotate|7.9|17.2|14.6|4.8|

![読み込み順をそろえた5エンジンの総時間](measurements/ram400.svg)

5方式とも12組すべてで回転順の総時間が短縮した。denseでは311→130 msで、分散開始2周目の平均は48.4→1.5 µs。回転順同士ならRocksDBは209 msで、denseが12組すべてで短かった。通常順同士でもdenseが11組で短かった。

§397のRocksDB優位は今回再現しなかった。事前読み込み順により結果が大きく動くことを確認したが、外部プログラム・ファイル順・入力も変わったため以前の差を単一の原因には帰せない。人気領域が先頭側にある試験で、事前読み込みなしや更新負荷には一般化できない。今回はベンチマークのみ変更。§399のRust APIを他エンジン内部で実行した結果ではない。

### 401. 直前の葉アクセスから準備開始位置を選ぶ

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/cb44b39)・[全試行](measurements/ram401.csv)・[手順](README.md#warm-from-a-prior-leaf-histogram)。Claudeと検討し、UnixのLeafHeatに物理位置の区間別カウンタを追加。observe_binary は検証された葉の開始位置を記録する。個々のキーは保存しない。observed_pivot は過半数が集中した区間の末尾を指定単位に切り下げる。最終区間、観測不足、過半数なし、ファイルや版の不一致では通常順。再開後も照合できるようファイルハンドルを保持するので、不要になった時点で破棄する。実行は別の warm_rotated で明示する。

§399と同じWSL2 ext4、CPU 3、上限256 MiB、密配置、mmap。各試行で先に独立シードの128検索を実行し、10区間、最低128観測、128 KiB単位で判断。固定方式でも同じ観測を行い、キャッシュを保持したまま別の読み取りセッションで準備。本番は8,192検索。両方を含む総時間を測定し、3方式の順列を2巡。計18,432観測と1,179,648検索を照合。lowとhighは人気キーが先頭側または末尾側で維持、矢印は観測後の反転。各12組の中央値、p99は各周のp99の中央値。回転数と短縮数は各12組中。

|履歴→本番 / 方式|回転数|観測 ms|総時間 ms [最小–最大]|検索/s|p99 µs|検索KiB/件|通常順より短縮|
|---|---:|---:|---:|---:|---:|---:|---:|
|low / forward|0|38.2|494.6 [398.8–674.6]|23,915|413.4|1.016|—|
|low / rotate|12|41.2|199.4 [155.4–235.3]|524,256|6.9|0.018|12|
|low / auto|12|37.7|196.3 [153.4–237.8]|555,732|7.0|0.018|12|
|high / forward|0|39.5|181.8 [161.0–261.7]|577,592|7.3|0.014|—|
|high / rotate|12|40.0|194.5 [153.0–229.5]|556,611|6.8|0.015|5|
|high / auto|0|35.9|176.4 [149.9–238.5]|610,976|6.0|0.014|7|
|low → high / forward|0|38.2|185.7 [152.7–240.2]|633,253|6.2|0.014|—|
|low → high / rotate|12|37.1|167.6 [153.9–252.1]|665,234|6.1|0.015|8|
|low → high / auto|12|38.1|173.7 [141.9–253.4]|657,073|6.9|0.015|8|
|high → low / forward|0|39.8|554.3 [434.5–687.7]|22,157|458.7|1.047|—|
|high → low / rotate|12|40.9|197.1 [157.5–242.2]|570,327|7.7|0.018|12|
|high → low / auto|0|41.1|620.5 [422.4–734.2]|19,322|524.9|1.036|3|

![履歴と実際の集中位置による総時間](measurements/ram401.svg)

先頭側の人気が続くと通常順495→自動196 ms。末尾側の人気が続くと全試行で通常順を選んだ。一方、末尾から先頭に変化した場合も通常順を選び、自動621 msに対して固定回転は197 ms。版の一致だけではアクセス分布の変化は検出できない。通常順と同じ判断をした試行間の時間差は選択処理の効果ではない。

Lean 4の staleForward は不一致・観測不足・過半数なしの場合の通常順への復帰を、observedCoverage は予測が外れても準備する範囲が公開済み全体の順列になることを示す。ファイル照合と候補位置計算はモデルへの入力。Rustで同一版の再取得、別ファイル、更新、同票、リセットと検索結果を検査。既存Aeneas対象の再抽出は一致。新しいヒストグラム自体は抽出対象外。

### 402. 人気領域の変化を検出して部分読み込みを試す

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/926ab86)・[全試行](measurements/ram402.csv)・[手順](README.md#check-a-corrective-read-against-history-only)。Claudeと検討し、warm_correction は新しい過半数区間の先頭が準備の最初に読んだ範囲にある場合だけ、予算内で読む範囲を提案する。実行は独立。§401の履歴のみ（auto）、固定回転（rotate）、補正（online）を新しい12入力で全順列2巡。WSL2 ext4、CPU 3、上限256 MiB、密配置、mmap。履歴128検索後に全体を準備し、本番8,192件の最初の128件で別のヒストグラムを作る。実験では先頭8 MiBを回収リスク範囲、追加予算も8 MiBとし、128件目に同期実行。総時間は履歴・準備・検算・補正を含む。履歴18,432件、本番1,179,648件照合。各12試行の中央値、p99は各周のp99の中央値。最大遅延は各試行の最遅検索の中央値。

|履歴→本番 / 方式|補正回数|補正 ms|総時間 ms [最小–最大]|検索/s|p99 µs|検索KiB/件|履歴のみより短縮|最大遅延 ms|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|low / auto|0|0.00|169.0 [129.2–230.2]|489,284|7.1|0.016|—|0.61|
|low / rotate|0|0.00|166.3 [140.7–234.6]|558,581|6.3|0.016|5|0.49|
|low / online|0|0.00|161.2 [133.7–260.3]|559,924|6.4|0.016|7|0.53|
|high / auto|0|0.00|181.3 [143.9–197.3]|667,138|5.5|0.012|—|0.44|
|high / rotate|0|0.00|173.9 [148.3–240.3]|551,527|6.5|0.015|5|0.51|
|high / online|0|0.00|163.7 [145.7–254.5]|604,575|6.3|0.012|7|0.51|
|low → high / auto|0|0.00|171.9 [135.3–290.9]|617,633|6.8|0.015|—|0.58|
|low → high / rotate|0|0.00|180.8 [159.0–235.2]|543,988|7.4|0.015|5|0.61|
|low → high / online|0|0.00|174.6 [130.4–230.3]|620,237|6.0|0.015|7|0.47|
|high → low / auto|0|0.00|499.7 [400.4–788.1]|24,381|401.3|1.066|—|4.68|
|high → low / rotate|0|0.00|179.8 [143.6–250.9]|567,037|6.9|0.017|12|0.48|
|high → low / online|12|22.84|572.0 [431.0–811.9]|20,359|402.6|2.140|4|22.85|

![同期補正の総時間](measurements/ram402.svg)

末尾から先頭に変化した場合だけ全12組で発火したが、総時間は500→572 ms、最大遅延は4.68→22.85 ms。検出成功だけでは利得を保証しない。同期補正は既定に採用しない。Lean 4のcorrectionBoundとcorrectionReadsは候補区間が公開範囲内なら追加量が予算内で追記後の読み取りが一致することを示す。Rustで予算、折り返し、異なるファイルを検査。既存Aeneas対象は再抽出一致、新規式は手書きモデル。

### 403. 補正前に冷たい領域を解放する実験

[256 MiB](measurements/ram403.csv)・[272 MiB](measurements/ram403b.csv)。Claudeと検討し、§402の末尾→先頭に限定。reclaim は同期補正の直前に専用の同期済みファイルの中央8 MiBへLinuxのDONTNEEDを助言する。共有環境への影響があるためベンチマーク限定。各上限で4方式の順を変え12組。計786,432件の本番検索と12,288件の履歴を照合。集計は§402と同じ。major faultsは本番中のプロセス単位。上限間では実行時刻も異なる。

|上限 MiB / 方式|総時間 ms [最小–最大]|検索/s|p99 µs|最大 ms|ゲストKiB/件|major faults|
|---|---:|---:|---:|---:|---:|---:|
|256 / auto|510.3 [388.4–815.9]|23,994|421.7|2.69|1.065|2182|
|256 / rotate|175.7 [142.8–244.1]|508,882|7.7|0.87|0.017|35|
|256 / online|530.8 [434.6–839.6]|23,807|340.9|23.58|2.131|2345|
|256 / reclaim|203.5 [170.3–440.8]|223,561|14.3|13.88|0.578|62.5|
|272 / auto|151.9 [136.6–201.9]|1,163,631|4.7|0.07|0.000|0|
|272 / rotate|162.9 [135.1–223.1]|1,111,787|5.0|0.05|0.000|0|
|272 / online|165.1 [142.1–234.6]|1,051,472|4.8|0.85|0.000|0|
|272 / reclaim|157.5 [143.5–215.2]|613,854|5.6|1.09|0.014|29|

![補正時の容量確保](measurements/ram403.svg)

256 MiBでは事前解放で総時間が改善したが、最大遅延は履歴のみより悪化。272 MiBでは補正自体の利得が見えない。再現は§402の --online を --reserve に変更し、上限256と272で実行。集計はtools/benchのplot_reserve.py。

### 404. 1 MiBのバイナリを部分更新する5エンジン比較

[測定コード](https://github.com/YoshiakiNishimura/persist-collections/commit/fd5589a)・[全試行](measurements/blob404.csv)・[手順](README.md#synchronous-patches-to-a-binary-object)。Claudeと検討し、同じ乱数列の1 MiBを単一キー、または4 KiBごとの256キーで保持。各試行で異なる24箇所を4 KiB境界から4 KiBずつ置換し、毎回同期確定する。単一キーは読み出して部分置換後に全体を書き戻す。分割時は該当キーのみ書く。WSL ext4、release、CPU 3、単一クライアント。エンジン順を巡回し単位の先行順を交替。10組計2,400回の更新、100回別プロセスで開き直し全バイト照合。

pcは標準COW＋Postcard BinaryValue、SQLiteはDELETE/FULL、redbはImmediate、RocksDBは圧縮なし・sync、LMDBは標準同期。各試行の統計の中央値、倍率は同じ入力の速度比の中央値。計測は更新部分。終了後はファイル長の合計、出力ブロックは初期投入・終了も含むLinux ru_oublockでSSDの物理書込量ではない。

|方式 / 単位|更新/s 中央 [最小–最大]|p50 / 最大 µs|終了後 MiB|出力ブロック数|対全体 倍率 / 勝数|
|---|---:|---:|---:|---:|---:|
|pc / 1 MiB|159 [131–182]|5,897 / 8,605|25.00|51608|—|
|pc / 4 KiB|386 [257–462]|2,510 / 3,671|2.51|5536|2.26 / 10/10|
|sqlite / 1 MiB|206 [157–233]|4,700 / 6,554|1.01|3664|—|
|sqlite / 4 KiB|331 [270–387]|2,862 / 4,001|1.13|3920|1.68 / 10/10|
|redb / 1 MiB|348 [257–382]|2,558 / 6,593|4.00|103464|—|
|redb / 4 KiB|1,306 [902–1,448]|631 / 1,481|2.13|5960|3.79 / 10/10|
|rocksdb / 1 MiB|250 [193–292]|3,931 / 5,275|25.04|51528|—|
|rocksdb / 4 KiB|785 [678–878]|1,157 / 2,149|1.13|2568|3.01 / 10/10|
|lmdb / 1 MiB|530 [274–590]|1,684 / 3,581|3.07|53208|—|
|lmdb / 4 KiB|959 [813–1,112]|923 / 1,908|2.08|19672|1.81 / 10/10|

![同期部分更新の処理量](measurements/blob404.svg)

pcは分割で全10組改善したが、4 KiB時の処理量はredbの約30%。単一キーのCOWでは旧版が残りファイル長が25 MiBになった。KV操作の比較であり、DB固有の部分BLOB API、画像全体の配信、圧縮、複数キーをまたぐ変更、電源断、複数ライターは未検証。測定用コードのみ追加し、ライブラリや証明対象は変更していない。

### 405. 4 KiB同期置換の書き込み量とチェックポイント

[コード](https://github.com/YoshiakiNishimura/persist-collections/commit/d9cdd52)・[全試行](measurements/blob405.csv)。
404節のpcの遅さを切り分けるため、Claudeと検討して既存の4方式を比較。WSL ext4、release、CPU 3、単独クライアント。1 MiBを256キーに分け、初期投入後に異なる96キーを1件ずつ同期確定。入力をそろえ、方式順を巡回・反転して12組、計4,608更新。leafは予測葉予算4 KiB、redoは標準RedoTree、boundedは未反映32キーを上限としたRedoTree。32は境界を複数回通す実験条件。

|方式|件/s [最小–最大]|p50 / p95 / 最大 µs|末尾反映 ms|wchar / write_bytes KiB毎件|対cow倍率 / 勝数|
|---|---:|---:|---:|---:|---:|
|cow|379 [196–435]|2497 / 3827 / 5610|0|64.24 / 72.17|基準|
|leaf|414 [272–472]|2302 / 3242 / 5086|0|4.25 / 12.17|1.11 / 9|
|redo|746 [692–950]|1158 / 1708 / 2126|5.37|14.72 / 18.75|2.15 / 12|
|bounded|685 [398–867]|1220 / 1962 / 6965|5.45|33.07 / 37.29|1.92 / 12|

![同期確定と末尾反映の処理量](measurements/blob405.svg)

各列は試行ごとの統計の中央値。倍率は同じ入力同士の比の中央値。件/sは各put時間の合計に末尾のcheckpointを加算。遅延はputのみで途中の反映を含む。Linux /proc/self/io の差分には末尾反映も含む。CSVの末尾反映時間と両カウンタは試行単位で各行に同値を記載。物理SSDの書き込み量は未測定。

葉の小型化でwcharは約93%減ったが処理量の改善は11%。書込量だけでは差を説明できず、同期を伴う公開経路の違いが有力。redoは全組でcowを上回った一方、32キー制限では試行内最大遅延が増えた。404節とは更新数が違い、他社との直接比較はできない。

通常終了48件に加え、1・32・33・96件目の成功直後、末尾反映前にプロセスを終了する48件も、別プロセスで開いて1 MiB全体が期待値と一致。電源断、確定途中の障害、並行更新は対象外。既存のライブラリ・証明対象に変更なし。関連Rustテスト143件成功、4件除外。DurableSessionsのLean検査とAeneas再抽出の一致を確認。

再現はtools/benchでTMPDIRをWSLネイティブ領域に設定し、次を実行する。

~~~sh
cargo build --release --locked --example blob_commit
taskset -c 3 python3 blob_commit.py "${CARGO_TARGET_DIR:-target}/release/examples/blob_commit" measurements/blob405.csv
python3 plot_blob_commit.py
~~~

### 406. 同期4 KiB置換の5エンジン再比較と同期時間の切り分け

[測定コード](https://github.com/YoshiakiNishimura/persist-collections/commit/1f218ee)・[全試行](measurements/blob406.csv)・[別試行のシステムコール](measurements/trace406.csv)。
Claudeとの検討を受け、405節と同じ1 MiB・96キー置換の入力12組で方式の実行位置を均等にした。WSL ext4、release、CPU 3、単一クライアント。毎回新規DBに初期投入後、1件ごとに確定を待ち、計6,912件。全72試行で別プロセスから全バイト照合。pcはPostcard BinaryValue、SQLiteはDELETE/FULL、redbはImmediate、RocksDBは非圧縮sync、LMDBは既定同期。

|方式|件/s [最小–最大]|p50 / p95 / 最大 µs|最大RSS MiB|出力ブロック|redoの相対速度 / 勝数|
|---|---:|---:|---:|---:|---:|
|pc COW|376 [233–405]|2504 / 4039 / 6633|4.02|15928|2.16 / 12|
|pc redo|769 [626–963]|1153 / 1652 / 2173|4.39|5672|基準|
|SQLite|332 [270–359]|2864 / 3980 / 5199|7.30|8528|2.27 / 12|
|redb|1339 [1041–1624]|689 / 1363 / 2100|7.54|11144|0.60 / 0|
|RocksDB|769 [450–981]|1083 / 1748 / 2557|19.06|3728|0.99 / 6|
|LMDB|963 [858–1104]|950 / 1560 / 2441|15.60|78392|0.81 / 0|

![同期置換の中央値と範囲](measurements/blob406.svg)

試行統計の中央値。倍率は同じ入力ごとの比の中央値。件/sはput時間の合計にpc redoのみ末尾checkpoint（中央値5.26 ms）を加算。遅延はputのみ。RSS・出力ブロックはGNU timeで初期投入・終了を含めて測定。CSVでは試行単位の値を各行に反復。メモリ上限なし、各エンジンのキャッシュ設定は既定。内部の保守処理、同期保証の細部、言語境界は異なる。電源断・長期定常負荷は対象外。

redbとの差を調べるため、別途seed 404で初期投入のみと96件追加を各1回straceで比較し、全4試行を再読照合した。fdatasyncは双方96回増加。累積経過時間の差はredo 120.9 ms、redb 57.2 ms。redoではfsyncも3回増えた。同期回数だけでなく同期1回の待ち時間に差がある。追記によるファイル伸長の影響は仮説であり、追跡負荷と試行間変動もあるため因果関係は未確定。

再現は404・405節の両RustアダプターとC++アダプターをビルドし、tools/benchで以下を実行する。診断にはstraceを使う。今回の追加は測定のみ。405節とライブラリ・証明対象は同一。

~~~sh
taskset -c 3 python3 blob_sync.py "${CARGO_TARGET_DIR:-target}/release/examples" "$TMPDIR/blob" measurements/blob406.csv
python3 plot_blob_sync.py
taskset -c 3 python3 blob_trace.py "${CARGO_TARGET_DIR:-target}/release/examples" measurements/trace406.csv
~~~

### 407. 追記と固定長セグメントの比較

[コード](https://github.com/YoshiakiNishimura/persist-collections/commit/9879e17)・[生データ](measurements/blob407.csv)。
Claudeの提案で406節の仮説を検討。両者ともPipelinedRedo、上限256キー・論理1 MiB、RedoSync::Data。405節のCPU・同一入力・計測範囲で先行順を均等化。12組で2,304件の同期更新。通常終了24件と途中終了24件を開き直し全バイト一致。各列は試行統計の中央値。

|配置|件/s [最小–最大]|p50 / p95 / 最大 µs|末尾反映 ms|wchar / write_bytes KiB毎件|
|---|---:|---:|---:|---:|
|Append|699 [608–954]|1243 / 1793 / 2418|4.81|14.72 / 18.75|
|Fixed|754 [646–865]|1160 / 1651 / 2005|6.62|18.76 / 22.79|

![配置別の処理量](measurements/blob407.svg)

同一入力の速度比中央値は1.04倍、Fixedが9/12組で優位。固定長方式は未使用領域をゼロで識別するためログを2倍長に符号化し、疎ファイルを使う。物理ブロックを事前確保せず、符号化も異なるためファイル長だけの効果は特定できない。書込量と末尾反映時間も増え、既定変更は見送った。405節のblob_commit.pyとplot_blob_commit.pyに末尾引数layoutを追加し出力名をblob407.csvにすると再現可能。ベンチのみ変更、Clippy通過。

### 408. 固定長ログの空き領域を先に書いて同期する

[実装・証明](https://github.com/YoshiakiNishimura/persist-collections/commit/6634f67)・[生データ](measurements/blob408.csv)。
407節の疎ファイルと同じFixed形式・上限・同期保証で、空セグメント全域へのゼロ書き込みと同期を選択可能にした。PipelinedRedo::prime_empty_fixed に呼び手が作業バッファを渡す。測定では更新単位に合わせて4 KiBを使用。Claudeの指摘を踏まえ、チェックポイントで疎ファイルに戻るため準備は1セグメント限りとし、その費用を含めた。既定設定は変更なし。

|Fixedの準備|件/s [最小–最大]|p50 / p95 / 最大 µs|準備 / 末尾反映 ms|wchar / write_bytes KiB毎件|
|---|---:|---:|---:|---:|
|疎ファイル|786 [408–889]|1106 / 1709 / 2773|0 / 5.87|18.76 / 22.79|
|全域ゼロ書込|1552 [1265–1843]|486 / 692 / 1308|3.52 / 6.42|40.09 / 44.12|

![準備と末尾反映を含む同期置換](measurements/blob408.svg)

WSL ext4・release・CPU 3、407節と同じ12組、各96件の4 KiB同期更新。表は試行ごとの中央値。件/sは準備＋各put＋末尾反映で算出。put遅延には準備と末尾反映を含めない。同じ入力の速度比中央値2.01倍、12組全勝。準備時間を除くと1657件/s。Linuxのwrite_bytesは約1.94倍。短いバーストや大きなログで準備費用を回収できるかは未検証。ファイルシステムによってはゼロ書込で物理領域が割り当てられない。別試行の他エンジンとの順位比較は保留。

通常終了24件と途中終了24件を別プロセスで再読し全バイト一致。Rustで非空ログの拒否、書込失敗後の停止、再オープン、チェックポイント後の再準備を確認。LeanのprimeRangeEmptyとprimeRangeRecoveryでゼロ列への任意長のゼロ書込が途中で止まっても空ログが保たれることを証明。OSの同期動作・機器故障はモデル外。既存Aeneas対象の再抽出一致。追加のRustファイル操作自体は抽出対象外。関連テストとClippy通過。

再現は407節のlayoutをdense、出力ファイル名をblob408.csvに変更する。prime_nsは各試行で1回だけ計上する。

### 409. 準備時間込みの5エンジン同期更新比較

[コード](https://github.com/YoshiakiNishimura/persist-collections/commit/3253bbe)・[生データ](measurements/blob409.csv)。
406節のCOW枠を408節の全域ゼロ書込（dense）に変更。WSL ext4、release、CPU 3、単一クライアント、1 MiBのうち異なる96キーに4 KiBずつ同期置換。各方式の実行位置を均等にした12組、計6,912更新。72試行すべて別プロセスで開き直し全バイト一致。

|方式|件/s [最小–最大]|put p50 / p95 / 最大 µs|最大RSS MiB|出力ブロック|dense / 各方式の倍率・勝数|
|---|---:|---:|---:|---:|---:|
|pc dense|1641 [1368–1843]|466 / 730 / 1228|4.44|10544|基準|
|pc redo|814 [677–891]|1079 / 1620 / 2135|4.44|5672|2.07・12/12|
|SQLite DELETE/FULL|302 [236–356]|3025 / 4886 / 5923|7.37|8528|5.67・12/12|
|redb Immediate|1432 [1223–1654]|638 / 1321 / 1983|7.61|11144|1.18・11/12|
|RocksDB sync・非圧縮|816 [560–945]|1110 / 1749 / 2257|19.13|3728|2.07・12/12|
|LMDB 既定同期|975 [884–1131]|952 / 1487 / 1857|15.62|78392|1.67・12/12|

![準備と末尾反映を含む同期更新の比較](measurements/blob409.svg)

試行統計の中央値。倍率は同じ入力での速度比の中央値。件/sはput時間合計にdenseの準備（中央値3.04 ms）とpc両方式の末尾反映（dense 6.43 ms、redo 5.26 ms）を加算。各時間はCSVの試行単位で一度だけ計上。初期投入と終了は除外。GNU timeのRSSと出力ブロックのみプロセス全体。Claudeのレビューを踏まえて単位と分母を明記した。

この短い同期負荷ではdenseの中央値が最も高い。pc redoより出力ブロックが約86%多く、redbには1組で逆転された。各方式の既定キャッシュ、内部の同期・保守処理は異なる。小さなデータでの結果であり、長期運用や他の記憶媒体での順位は未確認。406節のblob_sync.pyとplot_blob_sync.pyに末尾引数denseを付け出力をblob409.csvに変更する。

### 410. チェックポイントを繰り返すと準備費用を回収できるか

[測定コード](https://github.com/YoshiakiNishimura/persist-collections/commit/b30a11a)・[生データ](measurements/blob410.csv)。
Claudeと検討し、408節と同じWSL ext4・release・CPU 3で、1 MiBの異なる192キーを各4 KiB同期置換。8・32・96件ごとに明示的に反映し、denseは空に戻るたびに物理2 MiBを再準備。PipelinedRedoの方式順は全6順列、反映間隔の順は巡回。全54試行、10,368更新。試行末尾の別プロセス全バイト照合は全件一致。

|反映間隔 / 配置|件/s [最小–最大]|put p50 / p95 µs|準備合計 / 反映合計 ms|write_bytes KiB毎件|
|---|---:|---:|---:|---:|
|8 / Append|559 [513–603]|1131 / 1642|0 / 104.74|61.40|
|8 / Fixed|506 [462–571]|1200 / 1687|0 / 135.53|65.40|
|8 / dense|550 [539–645]|496 / 1369|76.45 / 144.90|321.40|
|32 / Append|725 [649–747]|1183 / 1659|0 / 31.56|36.77|
|32 / Fixed|675 [616–778]|1209 / 1671|0 / 39.43|40.77|
|32 / dense|1272 [1122–1354]|446 / 839|17.92 / 36.00|104.77|
|96 / Append|790 [752–835]|1117 / 1693|0 / 10.18|18.75|
|96 / Fixed|784 [698–819]|1161 / 1618|0 / 11.73|22.79|
|96 / dense|1714 [1020–1784]|453 / 663|6.20 / 12.95|44.12|

![反映間隔別の処理量](measurements/blob410.svg)

各列は試行統計の中央値。件/sには全準備・全反映時間を含む。put遅延は各操作のみ。8件ごとでは個別putが速くても全体でAppendを上回らず、write_bytesは約5.2倍。32・96件ではdenseの最低処理量が他方式の最高を上回った。正確な損益分岐点は未測定。OSキャッシュは明示的に消去していない。長時間運用や途中の電源断は未評価。

405節のreleaseビルド後、tools/benchで以下を実行する。変更はベンチのみでClippy通過。ライブラリと証明は408節と同一。

~~~sh
taskset -c 3 python3 blob_epochs.py "${CARGO_TARGET_DIR:-target}/release/examples/blob_commit" measurements/blob410.csv
python3 plot_blob_epochs.py
~~~

### 411. 予測した範囲だけを準備する固定長ログ

[実装・証明](https://github.com/YoshiakiNishimura/persist-collections/commit/8488d5a)・[全試行](measurements/blob411.csv)。
410節で短い反映間隔の全域準備が高コストだったため、PipelinedRedo::prime_fixed_prefix を追加。空で作業中でないFixedセグメントの先頭だけをゼロ書きして同期する。論理バイト数を指定し、物理書込はその2倍。0ならI/Oなし、上限超過は拒否。prime_empty_fixedも同じ実装を使う。予測が外れてもファイル長と書込可能量は変わらない。

Claudeと検討し、予測値には既知の反映間隔×4096バイトを使用。フレームの付加情報は含めず意図的に過小予測した。410節と同じWSL ext4、CPU 3、release、単一クライアント。192件の同期置換を3間隔・3方式の全順列6組で実施。10,368更新、54回の別プロセス全バイト照合に成功。

|反映間隔 / 配置|件/s [最小–最大]|put p50 / p95 µs|準備合計 / 反映合計 ms|write_bytes KiB毎件|
|---|---:|---:|---:|---:|
|8 / Append|578 [526–640]|1058 / 1423|0 / 106.80|61.40|
|8 / prefix|749 [735–762]|451 / 1139|32.26 / 121.44|73.40|
|8 / dense|629 [570–658]|445 / 1224|75.75 / 126.57|321.40|
|32 / Append|773 [466–839]|1083 / 1414|0 / 29.46|36.77|
|32 / prefix|1307 [1095–1368]|478 / 724|10.90 / 38.44|48.77|
|32 / dense|1281 [1143–1400]|455 / 697|17.73 / 34.33|104.77|
|96 / Append|835 [677–1042]|1112 / 1416|0 / 9.64|18.75|
|96 / prefix|1694 [1523–1960]|440 / 613|4.72 / 11.86|30.79|
|96 / dense|1511 [1249–1817]|491 / 690|6.95 / 12.99|44.12|

![予測範囲・全域・追記の比較](measurements/blob411.svg)

試行統計の中央値。件/sは準備と反映込み。8件ごとでは全域準備に対しwrite_bytesが77%減少し、全6組で両方式を上回った。Appendより書込量はなお約20%多い。32件では全域準備と速度範囲が重なる。実際の更新数が未知の場合や連続稼働時の効果は未確認。

Rustで境界・誤予測・ワーカー作動中の拒否・再読を検証。ライブラリ300件成功、2件除外。LeanのprimePrefixReplayで、途中停止を含む準備後に予測より短い・長い任意の完全なログを書いても容量内なら復元と長さが保たれることを証明。OSのファイル操作はモデルの前提。既存Aeneas対象は再抽出一致、新規I/Oは抽出対象外。再現は410節の両Pythonコマンド末尾にprefixを付け、出力をblob411.csvに変える。

### 412. 実測したログ量から次の準備範囲を予測する

[実装・証明](https://github.com/YoshiakiNishimura/persist-collections/commit/9f14c63)・[生データ](measurements/forecast412.csv)。
411節で既知だった更新件数を予測器に渡さず、成功した反映時の現セグメント論理バイト数だけを使う。Claudeと協議し、adaptive::ByteForecast は初期予測、上限、新しい標本の重みの分母を選択可能にした。PipelinedRedo::checkpoint_observed が成功後だけ予測を更新し、prime_predicted が次の空ログを準備する。両者の失敗を別々に扱う。既に自動切替で退役したセグメントは観測に含めない。

WSL ext4、CPU 3、release、単一クライアント。1 MiBを4 KiB単位で同期置換。8・32・96件を各2回シャッフルした6区間、合計272件。実行位置を均等化した8組、8,704更新。通常32試行に加え、予測2方式で反映後の次の1件の確定直後にプロセスを終了した16試行も別プロセスで全バイト一致。電源断は未検証。

|方式|件/s [最小–最大]|put p50 / p95 µs|準備合計 / 反映合計 ms|準備書込 KiB|
|---|---:|---:|---:|---:|
|Append|755 [616–860]|1131 / 1742|0 / 28.44|0|
|直前値|867 [544–901]|1061 / 1539|9.50 / 34.60|1939|
|指数移動平均|904 [785–1078]|996 / 1613|10.82 / 36.52|2182|
|全域|1412 [1173–1532]|455 / 736|18.54 / 36.09|12288|

![区間長が変わる場合の処理量](measurements/forecast412.svg)

試行ごとの中央値。処理量は全準備・全反映を含む。準備書込は指定した論理量の2倍で、SSDの実書込量は未計測。CSVのhint・actual・prime_ns・checkpoint_nsは区間ごとに一度だけ集計する。両予測とも初回0、上限1 MiB。指数移動平均は最初の実測値から開始し、次から新標本の重み1/4で整数切り捨て。集計時に全予測値を独立に再計算し一致を確認した。

48区間で直前値は過小26、過大20、平均絶対誤差206 KiB。移動平均は過小23、過大25、190 KiB。全域より準備書込は約82%減る一方、移動平均の処理量は全域の約64%。短い履歴と初回準備なしを含む比較で、定常状態での優劣は未確認。

Rustライブラリ302件成功、2件除外。失敗時の予測状態保持、再読、整数境界、関連統合テスト、Clippyを確認。LeanのforecastHistoryBoundとforecastReplayで履歴長によらない予測上限と準備途中の停止を含む復元を証明。数学モデルは自然数上であり、追加のRust処理やOSの同期操作そのものは抽出対象外。既存Aeneas対象は再抽出一致。

~~~sh
cargo build --release --locked --example forecast
taskset -c 3 python3 forecast.py "${CARGO_TARGET_DIR:-target}/release/examples/forecast" measurements/forecast412.csv
python3 plot_forecast.py
~~~

### 413. ログ量の過小予測を抑える移動最大値

[実装・証明](https://github.com/YoshiakiNishimura/persist-collections/commit/1f532f8)・[生データ](measurements/forecast413.csv)。
Claudeとの検討から、予測処理をBytePredictorに分離。WindowPeakは直近W区間の最大値に指定した余裕を加え、上限で打ち切る。固定長配列を循環利用し、観測は定数時間、予測は最大W件を調べる。既存のByteForecastも同じAPIで使用可能。

412節と同じWSL ext4、CPU 3、release、単一クライアント。8・32・96件を各2回シャッフルした6区間を8組。直近4区間の最大値＋1件分（4 KiB）と新標本の重み1/4の移動平均について、初回準備なしと初回上限の半分（論理512 KiB）を比較。実行位置を均等化。試行ごとの中央値で、件/sは全準備・全反映込み。過小件数は全48区間で集計。

|予測 / 初回 KiB|件/s [最小–最大]|put p50 / p95 µs|準備書込 KiB|過小件数|平均絶対誤差 KiB|
|---|---:|---:|---:|---:|---:|
|移動平均 / 0|1009 [882–1139]|926 / 1403|2182|23|190|
|移動最大 / 0|1092 [922–1202]|516 / 1439|3401|14|233|
|移動平均 / 512|1174 [795–1466]|532 / 1277|3206|15|201|
|移動最大 / 512|1253 [722–1678]|477 / 1139|4425|6|245|

![予測器と初回準備量による処理量](measurements/forecast413.svg)

同じ初回条件で移動最大は過小予測を9区間ずつ減らしたが、準備書込と平均絶対誤差は増加した。初回512 KiBの移動最大は中央値が最高で最低値も最も低い。短い履歴での比較であり、既定変更は見送った。準備書込はゼロを書いた合計長でSSDの実書込量は未測定。比較では余裕分と予測式の効果は分離していない。

8,704件の更新後の通常再読32試行とプロセス途中終了32試行で全バイト一致。全予測値をPythonで独立に照合した。Rustで窓の周回・上限・加算飽和を検証。LeanのpeakBound、peakCovers、peakPermは予測上限、窓内の値を上限内でカバーする性質、並べ替え不変性を証明。predictorReplayは任意の予測値を容量内に制限した後の復元を扱う。Rustのリング更新自体は抽出対象外。既存Aeneas対象の再抽出は一致。412節の両Pythonコマンド末尾にpeakを付け出力をforecast413.csvに変えると再現できる。

### 414. 更新間隔が変動する5エンジン比較

[実行・集計コード](https://github.com/YoshiakiNishimura/persist-collections/commit/5bce8bd)・[全試行](measurements/forecast414.csv)。
409節と同じWSL ext4、CPU 3、release、単一クライアント。413節の負荷を12組に拡張し、各方式の実行位置を均等化。毎回新規DBの1 MiBに4 KiBの同期置換を272件。8・32・96件を各2回シャッフルした6区間。19,584件更新、72試行すべて別プロセスで再読し全バイト一致。

|方式|件/s [最小–最大]|put p50 / p99 / 最大 µs|最大RSS MiB|出力ブロック|割当 MiB|再読 ms|
|---|---:|---:|---:|---:|---:|---:|
|pc 移動最大・初回512 KiB|1197 [916–1587]|473 / 1566 / 1896|5.18|26856|5.67|4.37|
|pc 全域準備|1409 [1204–1593]|442 / 1266 / 1979|5.18|42832|5.67|4.57|
|SQLite DELETE/FULL|350 [223–360]|2762 / 4769 / 14498|8.14|19792|1.13|5.06|
|redb Immediate|1510 [1262–1722]|603 / 1487 / 1812|8.36|23816|2.10|8.01|
|RocksDB sync・非圧縮|833 [703–917]|1113 / 2364 / 5871|20.85|6552|2.12|23.52|
|LMDB 既定同期|1029 [816–1127]|899 / 2011 / 5742|16.46|214844|2.08|5.86|

![変動する同期負荷での処理量](measurements/forecast414.svg)

Claudeの助言を受けて試行内の各統計の中央値を比較。件/sはputにpcの全準備・全反映を加算。他方式は標準の内部保守のみ。初期投入と終了は除外。GNU timeのRSS・出力ブロックは初期投入と終了を含む。割当は終了後の通常ファイルのst_blocks合計×512。再読はプロセス起動・全件読み出し・1 MiBのパイプ転送・終了込みで、エンジンごとに走査方法が異なる。OSキャッシュは消去していない。CSVの準備と反映の時間は各区間の先頭行に記録し、プロセス統計は各行に反復。

全域準備は単件putの中央値がredbより短いが、準備18.24 ms・反映33.71 msで合計時間の28.42%を占めた。同じ入力の処理量比は対redbで中央値0.93倍、12組中4勝。409節の優位はこの負荷では再現しなかった。移動最大は準備13.62 ms・反映35.92 msで、put自体も遅くなった。次は同期応答を維持したまま次のログ準備と現在の更新を重ねる余地を調べる。今回は測定のみでライブラリ・証明の変更なし。

404節のC++アダプターとGNU timeを用意し、tools/benchで実行する。

~~~sh
cargo build --locked --release --example forecast --example blob_patch
taskset -c 3 python3 forecast_five.py "${CARGO_TARGET_DIR:-target}/release/examples" "$TMPDIR/blob" measurements/forecast414.csv
python3 plot_forecast_five.py
~~~

### 415. 現在の同期更新中に後続ログを準備する

[実装・証明](https://github.com/YoshiakiNishimura/persist-collections/commit/9f40466)・[全試行](measurements/forecast415.csv)。
414節の準備・反映時間を減らすため、PipelinedRedo::start_fixed_preparation に次の空ログの準備範囲と作業バッファを渡せるようにした。別スレッドが新規ファイルを排他的に作成し、位置指定でゼロを書き、ファイルとディレクトリを同期。現在のputは従来通り各回同期し、checkpoint_preparedで準備完了と現在の版の公開を待って切り替える。結合時の失敗は書き手を停止する。明示した範囲は次の1本だけに適用。

413節と同じWSL ext4・CPU 3・release・単一クライアント、272件×8組。最初は全方式とも全域準備。残り5区間は直列の全域準備か、後続ログの0・半分・全域を別スレッドで準備する。最終区間では後続ログを作らない。Claudeの助言で準備量別のp99も比較した。

|方式|件/s [最小–最大]|put p50 / p99 µs|準備呼出 / 反映合計 ms|準備書込 KiB|対直列倍率・勝数|
|---|---:|---:|---:|---:|---:|
|直列全域|1476 [890–1667]|434 / 1414|16.63 / 34.85|12288|基準|
|後続ゼロ書込なし|804 [619–1087]|1097 / 2703|2.87 / 30.03|2048|—|
|後続半分|1575 [1166–1668]|457 / 1768|3.37 / 29.50|7168|1.05・7/8|
|後続全域|1596 [848–1827]|439 / 1485|2.77 / 28.03|12288|1.08・6/8|

![後続ログ準備中の処理量](measurements/forecast415.svg)

各試行統計の中央値。件/sは準備呼出・put・反映込み。準備呼出は初回の同期準備とワーカー起動、反映にはワーカー待ちを含む。CSVのactualは準備済みログに切り替えた区間では未観測を表す0。倍率は入力別の比の中央値。後続全域で処理量は改善したがp99は増え、最低処理量も低かったため選択制を維持した。

8,704更新の通常試行32件、プロセス途中終了24件で再読一致。準備中・準備完了・交代後の終了試験を追加。LeanのpreparedPrefixHandoffでは、ゼロ書込途中の後続ログが旧ログの再生に何も追加せず、交代後は新しい内容を復元することを証明。公開順序・OSの同期動作は別の前提。既存Aeneas対象は再抽出一致、新規ワーカー自体は抽出対象外。Rustライブラリ303件・関連統合テストとClippy通過。412節の両Pythonコマンド末尾にspareを付け出力をforecast415.csvに変更する。

### 416. 後続ログの並行準備を5エンジンで再比較

[実行コード](https://github.com/YoshiakiNishimura/persist-collections/commit/82196e3)・[全試行](measurements/forecast416.csv)。
Claudeと相談し414節の全方式を残し、415節の後続半分・全域を追加。WSL ext4、release、CPU 3、単一クライアント。各方式を各実行位置に2回ずつ配置した16組、変動6区間で272件ずつ4 KiB同期置換。34,816件の更新、全128試行で別プロセスから全バイト一致。各列は試行統計の中央値。件/sには準備呼出・反映・ワーカー待ちを含む。put遅延は個別の同期応答まで。出力ブロックは初期投入・終了込み。

|方式|件/s [最小–最大]|put p50 / p99 µs|出力ブロック|後続全域の相対速度・勝数|
|---|---:|---:|---:|---:|
|pc 後続全域|1542 [311–1760]|460 / 1443|42768|基準|
|pc 後続半分|1468 [304–1777]|463 / 1890|32528|1.03・9/16|
|pc 移動最大|1158 [234–1517]|480 / 1574|26920|1.28・14/16|
|pc 直列全域|1400 [262–1560]|459 / 1313|42768|1.11・14/16|
|SQLite DELETE/FULL|333 [59–388]|2863 / 5875|19792|4.86・16/16|
|redb Immediate|1412 [360–1874]|624 / 1676|23816|1.02・10/16|
|RocksDB sync・非圧縮|831 [166–944]|1127 / 2046|6552|1.87・16/16|
|LMDB 既定同期|973 [184–1103]|965 / 2053|214844|1.65・16/16|

![並行準備を含む5エンジンの全試行](measurements/forecast416.svg)

後続全域は準備呼出と反映の合計比率が直列全域の28.26%から19.10%に減った。一方、直列全域に対してp99は悪化。倍率は同じ入力ごとの比の中央値で、redbとの差は約2%。最後の3組（seed 13–15）は全エンジンで大幅に低下し、全件を集計に含めた。低下原因は特定できず、redbへの安定した優位は確認できない。414節の両Pythonコマンド末尾にspareを付け、出力をforecast416.csvに変更すると再現できる。415節以降ライブラリ・証明対象の変更なし。

### 417. 4 KiB値の同期確定を1・4・8件にまとめた比較

[アダプター・集計](https://github.com/YoshiakiNishimura/persist-collections/commit/b60d087)・[全試行](measurements/blob417.csv)。
WSL ext4、release、CPU 3、単一クライアント。1 MiB中、8件連続する12ブロックを無作為に選び、同じ96件の同じ値を同順で上書き。12組でエンジンの実行位置を均等化し、幅の順も変更（各方式で幅の実行位置は不均等）。全216試行、20,736件更新、別プロセスで全バイト照合。Claudeとのレビューに基づき、一括確定と独立更新を分けて報告する。

|原子的な一括更新|1件時の値/s|4件時の値/s|8件時の値/s [最小–最大]|8件時 p50 / p95 µs|8件時の対単件倍率|
|---|---:|---:|---:|---:|---:|
|pc COW|320|1408|2821 [630–3731]|2744 / 3782|7.98|
|SQLite DELETE/FULL|256|1075|2303 [482–3096]|3463 / 4239|7.57|
|redb Immediate|1264|4160|5970 [1189–9277]|1181 / 2586|4.53|
|RocksDB sync・非圧縮|728|2903|5311 [1389–7809]|1482 / 1862|7.31|
|LMDB 既定同期|884|3194|5362 [1213–7782]|1288 / 2452|6.52|

独立更新用のpc Fixed全域準備は1件1534、4件3764、8件2979 [1112–6125] 値/s。8件のp50 / p95は941 / 4167 µs、倍率3.13。put_groupは同期を共有し、途中障害では完全な先頭部分だけが復元される場合がある。原子的な一括更新が必要な用途には使えない。

![一括更新と独立更新の処理量](measurements/blob417.svg)

各列は試行統計の中央値。倍率は同じ入力の速度比の中央値。処理量はグループ時間の合計にFixedの準備と末尾反映を加算。遅延はグループ全体で、要求の到着待ちは含まない。8件時は1試行12標本なのでp95は試行内最大。ばらつきが大きく、倍率と中央値同士の比には差がある。複数クライアントの待ち行列は未測定。COWは8件でもredbの半分以下で、確定の固定費が課題。ベンチのみ変更、Clippy通過。404節のC++アダプターを再ビルドして以下を実行する。

~~~sh
cargo build --locked --release --example blob_commit --example blob_patch
taskset -c 3 python3 blob_groups.py "${CARGO_TARGET_DIR:-target}/release/examples" "$TMPDIR/blob" measurements/blob417.csv
python3 plot_blob_groups.py
~~~

### 418. 独立した更新を一つのログバッファに直接エンコード

[実装と証明](https://github.com/YoshiakiNishimura/persist-collections/commit/bd81cbe)・[全試行](measurements/encode418.csv)。
417節の独立更新で、各レコードごとに一時バッファを作り直して結合する処理を削減。連続バッファ上にヘッダーと末尾CRCの領域を確保し、全件のサイズとキー制限を検証してから各フレームのオフセットを確定する。失敗時は公開前にバッファを破棄。既存の同期・応答・グループの復旧単位は維持した。

Claudeと検討し、旧方式をテスト専用に残した。同一プロセスで旧・新の順番を交替。WSL CPU 3、release、Postcard BinaryValue、初回を除く12組。計測はログフレーム作成のみでファイルI/Oと固定長への物理変換は除外。各試行で16 Bは65,536件、4 KiBは8,192件を指定幅で分割。時間はグループあたりの平均経過時間の中央値、倍率は試行ごとの比の中央値。

|値×件数|旧 ns|新 ns [最小–最大]|倍率・勝数|
|---|---:|---:|---:|
|16 B × 4|456|299 [293–352]|1.52・12/12|
|16 B × 8|944|576 [565–626]|1.63・12/12|
|16 B × 64|7295|3905 [3815–4302]|1.85・12/12|
|4 KiB × 4|32102|31061 [30380–33244]|1.03・11/12|
|4 KiB × 8|65045|62710 [60610–66932]|1.04・10/12|
|4 KiB × 64|520747|494182 [484258–510644]|1.05・12/12|

![連続バッファでのグループ作成速度](measurements/encode418.svg)

小さい値で効果が大きい。4 KiB×8件での短縮は約2.3 µsに留まり、417節の同期時間の差は説明できない。次の切り分け対象はCRC計算。Rustで重複キー・制限・交代有無を含め旧方式とバイト列・エラーを照合。ライブラリ304件成功、関連統合テストとClippy通過。LeanのRedoFrames.sameBytesはフレーム長の契約の下で、個別結合と予約済みスライス方式のオフセット・出力列一致を証明。RustのアロケータやCRC実装は証明対象外。既存Aeneas対象は再抽出一致。

リポジトリ直下で次を実行し、cpuで始まる行のうち試行1〜12を集計する。図はtools/benchでplot_encoding.pyを実行して再生成する。

~~~sh
taskset -c 3 cargo test --locked --release --all-features --lib group_encoding -- --include-ignored --nocapture --test-threads=1
~~~

### 419. CPUに応じたCRC32実装と同期更新の切り分け

[変更前](https://github.com/YoshiakiNishimura/persist-collections/commit/9a9e110)・[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/6c5e99d)・[計算時間](measurements/crc419.csv)・[同期操作](measurements/sync419.csv)。
418節の4 KiB値で処理時間の大半が残ったため、Claudeと相談してIEEE CRC32を分離計測した。既定のchecksum機能が有効なら既存依存のcrc32fast 1.5.6に実装選択を委ね、無効なら従来の表引きを使う。対象は永続B+木のアンカー、変更履歴、redo等で使う共通関数。形式、同期方法、復旧時の検査は維持した。

WSL Linux、Core i7-1355U（PCLMULQDQ利用可能）、CPU 3、release。実際の命令列は未確認。CRC単体は同一プロセスで先頭を1バイトずらした入力を反復、実行順を交替し初回を除いた12組。フレーム生成は新旧バイナリを4組交互に起動し、各起動で初回を除く12反復を採用。計48組は独立した48プロセスではない。各試行の平均経過時間の中央値、倍率はペアごとの比の中央値。

|処理|旧 ns|新 ns [最小–最大]|倍率|
|---|---:|---:|---:|
|CRC 24 B|18.1|3.3 [3.2–3.5]|5.42|
|CRC 4 KiB|7317|60.9 [60.6–105.2]|120.62|
|CRC 32 KiB|61097|465 [461–469]|132.30|
|16 B × 8件の生成|569|406 [393–468]|1.41|
|4 KiB × 8件の生成|62250|1356 [1300–1723]|45.75|
|4 KiB × 64件の生成|498584|10368 [9920–19130]|48.21|

![チェックサムとフレーム生成の高速化](measurements/crc419.svg)

417節の入力を使ったFixed全域準備・独立更新では、初期投入後の準備・同期・末尾反映を含め、各幅12組を交互に測定。値/sは試行の中央値、遅延は12試行の全グループを合わせた同期応答。8件幅のp99は144組中2番目に遅い値で変動が大きい。

|幅|旧 値/s [範囲]|新 値/s [範囲]|旧→新 p50 / p99 µs|ペア倍率・勝数|
|---|---:|---:|---:|---:|
|1|1805 [1620–2022]|1809 [1142–2058]|439 / 1147 → 425 / 1237|1.020・7/12|
|8|5583 [3535–6617]|5820 [4484–6995]|608 / 1711 → 541 / 1789|1.048・9/12|

CRC計算の削減は生成時間に大きく効いたが、同期込みの改善幅は小さく、p99の改善は見られなかった。旧版と新版を入れ替えて別プロセスで全48試行の全バイト一致を確認。チェックポイント後の再読なので未反映ログの相互再生は未確認。長さ0〜256と境界付近から64 KiBまでを開始位置64通りで両実装と照合。Rustライブラリ305件成功、関連統合テスト・Clippy・checksum無効の表引きテスト通過。LeanのRedoFrames.sameBytesを再確認し既存Aeneas対象も再抽出一致。CPU別CRCの実装同値はテストによる確認で、形式証明の対象外。

再現は両コミットでリリース版blob_commitと全機能有効のライブラリテスト実行ファイルをビルドし、ネイティブTMPDIRに旧版をold419・oldtest419、新版をnew419・newtest419として配置。tools/benchでtaskset -c 3 python3 crc_dispatch.pyを実行し、出力CSVをmeasurementsにコピーしてplot_crc_dispatch.pyで集計する。

### 420. 一括更新を原子的に確定するPCR2ログと5エンジン比較

[実装と証明](https://github.com/YoshiakiNishimura/persist-collections/commit/c83901b)・[全試行](measurements/blob420.csv)。
417節のCOWの一括確定と独立更新の差を受け、Claudeと協議してRedoTreeとPipelinedRedoにput_atomicを追加した。各組を1個のPCR2フレームにまとめ、件数・各行長と既存コーデックのタプル列を一括検証する。必要なら組の前にログを切り替える。既存のputとput_groupはPCR1のまま。事前の読取りに依存しない更新専用で、読取り集合の検証や複数ライターの制御は含まない。

417節と同じWSL ext4、CPU 3、release、単一クライアント。4 KiB×96件の同一更新を幅1・4・8で測定し、各方式で幅の全順列を2回ずつ実行。12組、20,736更新、216試行すべて別プロセスで全バイト一致。pc PCR2はFixed全域準備と末尾反映を処理量に含む。各列は試行統計の中央値。遅延は一括同期応答のみで、8件幅のp95は試行内12標本の最大。

|原子的な確定|幅1 値/s|幅4 値/s|幅8 値/s [最小–最大]|幅8 p50 / p95 µs|幅8 出力ブロック|
|---|---:|---:|---:|---:|---:|
|pc COW|392|1545|3137 [2509–3556]|2454 / 3285|3800|
|pc PCR2|1764|4567|5858 [5520–7111]|552 / 1287|9096|
|SQLite DELETE/FULL|317|1352|2460 [1728–3131]|3062 / 4361|4496|
|redb Immediate|1430|4180|6468 [5436–9018]|977 / 2545|6448|
|RocksDB sync・非圧縮|824|3114|5892 [3443–7729]|1334 / 1791|3056|
|LMDB 既定同期|964|3742|6184 [5189–7115]|1086 / 2092|12104|

![原子的な確定の処理量](measurements/blob420.svg)

幅8でPCR2はCOWに対して入力別倍率中央値1.82倍、12組全勝。redbの0.88倍で3勝。出力ブロックは初期投入と終了を含むGNU timeの値でCOWより多い。417節以降CRC実装も変わったため、同じ試行内で比較した。再現は417節の両Pythonコマンド末尾にatomicを付け出力をblob420.csvとする。

AppendとFixedのサンプルで全バイト境界の途切れ、重複キー、内部破損、上限前後、同期失敗時の停止、切替直後のプロセス終了を検査。旧419バイナリが未反映PCR2を変更せず拒否し、新版が未反映PCR1を再読することも確認した。初回の末尾ビット反転試験ではFixedの最後の非ゼロ桁が0になり、未完了の追記として扱われた。確定済みバイトが変化する障害は保証外で、このケースを検出できない。内部ビット反転の拒否は別に検証した。

LeanのatomicFrameCutとatomicPipelineRecoveryで完全なフレームの復号契約と旧版の公開順序の下、追記途中なら旧状態、全体が残れば全件反映となることを証明。CRC・デコーダ・OSの実装そのものは未証明。既存Aeneas対象は再抽出一致。Rustライブラリ306件成功、redo_exit 6件、関連テスト・Clippy通過。

### 421. 反映間隔が変動する原子的一括更新の5エンジン比較

[コード](https://github.com/YoshiakiNishimura/persist-collections/commit/1aa398a)・[生データ](measurements/atomic421.csv)。
Claudeと検討し、420節の一括更新を連続6区間に拡張。1 MiBのうち連続する4 KiB値を4件または8件まとめ、同じ入力順で同期確定。WSL ext4、release、CPU 3、単一クライアント。8・32・96件を各2回シャッフル。pcは各区間の末尾で反映し、他方式は既定の内部保守。各方式の実行位置を均等化し幅の先行順を交替。12組、39,168件更新、全144試行で別プロセスから全バイト一致。

|方式|幅4 値/s [最小–最大]|幅8 値/s [最小–最大]|幅8 put p50 / p99 µs|幅8 出力ブロック|
|---|---:|---:|---:|---:|
|pc PCR2 直列全域|3229 [1671–3589]|3820 [2312–4263]|565 / 3118|35144|
|pc PCR2 後続全域|3678 [2948–4177]|4561 [3723–5220]|666 / 2612|35144|
|SQLite DELETE/FULL|1331 [730–1606]|2458 [1035–2898]|3204 / 12693|8368|
|redb Immediate|5112 [2728–5623]|7939 [4790–9920]|874 / 4522|10500|
|RocksDB sync・非圧縮|2958 [1734–4118]|5865 [2972–7996]|1341 / 3307|4640|
|LMDB 既定同期|3703 [2186–4616]|6489 [4748–7749]|1044 / 3139|32224|

![変動間隔の一括確定](measurements/atomic421.svg)

値/sは準備と反映を含む試行ごとの中央値。遅延は幅8で全408回の一括応答を集計。GNU timeの出力ブロックは初期投入と終了込み。図のdenseは直列、fullは後続ログの並行準備。幅8で後続全域は直列比で入力別中央値1.21倍、11/12勝だが、準備・反映が総時間の53.21%を占める。個別の同期応答が速くても、反映待ちが続くためredbに及ばない。次は後続ログの準備に加えて木への反映も次区間の更新に重ねる。

今回はベンチのみ変更。420節の保証範囲を維持。確定済みの末尾そのものが失われた場合、ログ内の連番だけでは検出できず、外部の確定記録などが必要。404節のC++アダプターは417節以降のコードからビルドし、tools/benchで以下を実行する。

~~~sh
cargo build --release --locked --example forecast --example blob_patch
taskset -c 3 python3 atomic_epochs.py "${CARGO_TARGET_DIR:-target}/release/examples" "$TMPDIR/blob" measurements/atomic421.csv
python3 plot_atomic_epochs.py
~~~

### 422. 木への反映を次区間の更新と重ねる

[実装と検証](https://github.com/YoshiakiNishimura/persist-collections/commit/c28655c)・[全試行](measurements/atomic422.csv)。
421節では準備と反映が幅8の計測時間の過半を占めた。PipelinedRedo::start_checkpoint で前回の作業を待ち、現在のログを封印してワーカーへ渡せるようにした。start_checkpoint_preparing_fixed は旧ログの削除とディレクトリ同期の後に限り、さらに次の空ログを準備する。空のときはfalse。trueは処理の開始を意味し、木への反映完了はwait_for_preparation、最新の更新まで含む反映はcheckpointで確認する。同期更新への応答条件は同一。ワーカー失敗後は再オープンする。

421節と同条件。WSL ext4、CPU 3、単一クライアント、release。値は4 KiB。幅4・8で全144試行、39,168更新、全バイト再読一致。今回のfullは後続ログのみ並行準備、pipelineは木への反映も重ねる。最終区間は両方式で全反映を待った。

|方式|幅4 値/s [最小–最大]|幅8 値/s [最小–最大]|幅8 put p50 / p99 µs|
|---|---:|---:|---:|
|pc full|3784 [2650–4101]|4773 [2289–5054]|709 / 2807|
|pc pipeline|3859 [2826–4142]|4804 [3999–5442]|788 / 2496|
|SQLite DELETE/FULL|1203 [910–1504]|2651 [1302–2886]|3073 / 9154|
|redb Immediate|5070 [3295–5669]|8538 [5520–9658]|836 / 2839|
|RocksDB sync・非圧縮|3280 [2057–3882]|6186 [4682–7505]|1248 / 2362|
|LMDB 既定同期|3935 [2335–4273]|7392 [5064–8264]|1016 / 2410|

![後続ログのみと反映も重ねた処理量](measurements/atomic422.svg)

値/sは準備と反映待ちを含む12試行の中央値。遅延は幅8で合計408回の同期応答。pipelineの入力別速度比中央値は幅4で1.053倍（8/12勝）、幅8で1.006倍（7/12勝）。幅8の準備・反映呼出の時間比率は52.52%から41.27%へ下がったが、put中央値が増え、全体の差は小さい。別スレッドも同じCPUとストレージを共有しており、競合要因の分離は未実施。既定は変更していない。

Claudeとのレビューで世代数、再利用前の同期、失敗時の停止を重点確認。複数回の明示切替、後続準備失敗、公開開始直後・次の確定後・ワーカー待機後・最終反映後のプロセス終了を試験。LeanのexplicitCheckpointRecoveryで完了済みの任意個のログ列と進行中の世代対について、公開・削除・次世代作成順序の下で同時に残るログが最大2本、再生結果が直列適用と一致することを証明した。スレッド実装とOSは前提。既存Aeneas対象は再抽出一致。RustテストとClippy通過。再現は421節の両Pythonコマンド末尾にpipelineを付け出力をatomic422.csvに変更する。

### 423. 同期確定を保ちながら任意の反映要求をまとめる

[実装・証明](https://github.com/YoshiakiNishimura/persist-collections/commit/d93bd60)・[全試行](measurements/atomic423.csv)・[途中終了後の再開](measurements/reopen423.csv)。
422節で並行化の効果が小さかったため、Claudeと協議してRedoTreeとPipelinedRedoにcheckpoint_ifを追加。呼び手が渡す関数で、未反映の異なるキー数と論理ログ長から今反映するかを決定する。例は `db.checkpoint_if(|_, bytes| bytes >= budget)?`。見送り時も各put_atomicの同期確定は維持する。これは任意の反映機会に使う。必須の反映には従来のcheckpointを使う。

421節と同じWSL ext4・CPU 3・release・単一クライアント。1 MiBのうち4 KiB値を272件、8・32・96件の各2区間をシャッフル。fullは各区間を反映。coalesceは論理1 MiBのセグメント上限の1/4を実験上の閾値とし、最終区間だけ無条件に反映。両方式とも全域準備を後続ログで並行実行。キー数・バイト数の強制切替は常に優先。上限は1本あたりで、並行処理では最大2本が共存し、Fixedの物理長は論理上限の2倍。256 KiBは復旧量の上限ではない。

|方式|幅4 値/s [最小–最大]|幅8 値/s [最小–最大]|幅8 put p50 / p99 µs|幅8 最大RSS MiB|幅8 出力ブロック|
|---|---:|---:|---:|---:|---:|
|pc full|3602 [2735–4164]|4439 [3572–5322]|683 / 2407|5.26|35144|
|pc coalesce|4687 [3484–5239]|6377 [4811–7319]|632 / 1955|5.29|26460|
|SQLite DELETE/FULL|1373 [1133–1475]|2642 [2173–3093]|2920 / 9030|8.10|8368|
|redb Immediate|5559 [3493–6102]|8906 [5405–9639]|797 / 2902|8.36|10500|
|RocksDB sync・非圧縮|3169 [2395–3947]|6265 [4149–7645]|1259 / 2518|20.84|4640|
|LMDB 既定同期|3597 [2826–4697]|7715 [4836–8964]|1005 / 2495|16.54|32224|

![反映要求をまとめた場合の処理量](measurements/atomic423.svg)

全144試行・39,168件更新を別プロセスで再読照合。各列は12試行の中央値、put遅延は幅8の408回を合算。値/sは準備と最終反映までを含む。RSSと出力ブロックはGNU timeで初期投入と終了も含む。反映回数中央値は6から3。入力別速度比の中央値は幅4で1.30倍（11/12勝）、幅8で1.40倍（12/12勝）。幅8で反映呼出合計の中央値は28.33 msから14.77 ms、試行内最長呼出の中央値は5.83 msから5.46 ms。

別試行で幅8の第3区間の最終確定直後、反映前にプロセス終了。全24試行とも2本のログが残り、再開後の1 MiBが期待値と一致。open_with_layout単体はfull 10.43 ms [8.15–19.33]、coalesce 11.33 ms [8.43–22.49]。OSキャッシュを消去しておらず電源断時の所要時間は未検証。書込性能と復旧コストの両方を見て選ぶ必要がある。

LeanのhintedCheckpointExactとhintedRecoveryで任意の反映判断列に対する直列適用との一致を確認。ログ公開後の回収順と確定済みバイト保持を仮定。強制切替中のプロセス終了・古い読み取りビューも検査した。ライブラリ307件、redo_exit 8件、Clippy通過。既存Aeneas対象は再抽出一致。追加のRust述語自体は抽出対象外。

421節の両Pythonコマンド末尾にcoalesceを付け、出力をatomic423.csvに変更。再開測定は次の通り。

~~~sh
taskset -c 3 python3 checkpoint_reopen.py "${CARGO_TARGET_DIR:-target}/release/examples/forecast" measurements/reopen423.csv
~~~

### 424. 固定長ログの復旧時にゼロ埋めをまとめて検査

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/3dfffcc) · [生データ](measurements/reopen424.csv)

![復旧時間の中央値](measurements/reopen424.svg)

WSL ext4、CPU 3、release。第423節の終了画像を旧版129d1f6で生成し、同一画像を各版専用に複製してから交互順に再開。各方針12組、計1808件ずつ確定。全48回で1 MiBの読み戻しが期待値と一致した。

|反映方針|旧 open ms 中央値 [範囲]|新 open ms 中央値 [範囲]|ペア倍率中央値|短縮|
|---|---:|---:|---:|---:|
|full|12.40 [10.16–16.94]|10.54 [9.16–19.93]|1.17倍|9/12|
|coalesce|12.23 [10.62–19.49]|10.91 [9.68–16.78]|1.11倍|9/12|

複製直後のキャッシュが温まった状態でopenだけを測定。電源断や低温時の測定ではなく、前節との直接比較はできない。fullの最長時間は増えた。同期と保存形式は従来通り。Claudeと境界条件を検討し、奇数桁を次の読み込みに引き継ぎ、ゼロ以後も末尾まで検査。確定済みの接頭辞が保たれる前提は残る。

LeanのpaddingOrExactとpaddingBlocksExactで各ブロックのOR検査と全バイトのゼロ判定の同値性を証明。全切断位置、短い読み込み、割り込み、後続の不正値とI/OエラーをRustで検査。Clippy、ライブラリと関連統合テスト通過。既存Aeneas対象の再抽出一致を確認。今回のRust読み取りループ自体は抽出対象外。

両版のforecastを別名で保存し、新版のスクリプトで実行する。

~~~sh
taskset -c 3 python3 checkpoint_reopen.py "$TMPDIR/old424" measurements/reopen424.csv "$TMPDIR/new424"
~~~

### 425. 容量による自動切替と最終反映だけで運転する場合

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/ec49989) · [更新](measurements/atomic425.csv) · [同期](measurements/sync425.csv) · [再開](measurements/reopen425.csv)

![同期一括更新の比較](measurements/atomic425.svg)

423節と同じWSL ext4、CPU 3、release、初期1 MiB、各試行272値、4 KiB/値。順序を入れ替え12組、計144試行で全件再開照合。capacityは既存のPipelinedRedoで予備ログを先に準備し、任意の反映を省くベンチ用構成。論理1 MiBの上限でグループ単位に自動交代し、前ログを並行反映。最後は必ず反映完了まで計時。ライブラリ既定値は不変。各エンジンの内部保守と終了処理の負担は同一ではない。

|方式|幅4 値/s 中央値 [範囲]|幅8 値/s 中央値 [範囲]|幅8 put p50/p99 µs|
|---|---:|---:|---:|
|pc coalesce|4480 [2640–5373]|6334 [4157–7270]|618/4458|
|pc capacity|5404 [2542–6401]|7434 [5051–8224]|656/2740|
|SQLite|1401 [1140–1641]|2834 [1968–3255]|2880/6383|
|redb|5295 [4509–5740]|8602 [7313–9787]|817/2562|
|RocksDB|3286 [2333–4052]|6102 [4844–7814]|1246/2111|
|LMDB|3912 [1939–4529]|7080 [4093–8787]|1019/4372|

capacityの対coalesce倍率中央値は幅4で1.174倍（9/12勝）、幅8で1.180倍（10/12勝）。幅8の明示反映合計中央値14.59→8.83 ms、出力ブロック26460→17112。自動切替はput時間に含む。CSVのpublishedは明示反映だけを数える。最大RSS中央値5.32→6.51 MiB。第3区間確定直後の強制終了24試行は全件一致、再開中央値8.35→9.51 ms。電源断は未測定。

Claudeの提案で同期を別試行で追跡。幅8の4組すべてでログのfdatasyncは34回のまま。初期化込みのfsyncはログ7→6、本体12→10、ディレクトリ6→4。反映を減らしても各バッチの同期は残る。追跡時の時間には計測負荷と並列区間があるため実行時間への寄与率は未確定。

LeanのcheckpointScheduleIndependentで同じ変更列を異なる位置で区切っても復旧結果が一致することを確認。公開後の回収と確定済みログ保持が前提。Rust関連テスト、Clippy、既存Aeneas対象の再抽出一致を確認。ベンチ側の制御は抽出対象外。

~~~sh
bin="$CARGO_TARGET_DIR/release/examples"
taskset -c 3 python3 atomic_epochs.py "$bin" "$TMPDIR/blob417" measurements/atomic425.csv capacity
python3 plot_atomic_epochs.py capacity
CAPACITY=1 taskset -c 3 python3 checkpoint_reopen.py "$bin/forecast" measurements/reopen425.csv
taskset -c 3 python3 trace_checkpoint.py "$bin/forecast" /tmp/pc265/usr/bin/strace measurements/sync425.csv
~~~

### 426. 終了時に残す同期済みログの上限を指定する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/051e695) · [更新・再開の生データ](measurements/atomic426.csv)

![一括更新と終了を含む速度](measurements/atomic426.svg)

Claudeの提案を基に PipelinedRedo::close_with_replay_budget を追加。必ず先行作業の完了を待ち、エラーを呼び出し側へ返す。残りの符号化済み論理バイト数が予算以内なら同期済みログを残し、超過なら全反映する。成功時は残したバイト数を返す。再開にはログを含むディレクトリ全体が必要。上限は正常終了時に適用し、途中のクラッシュや物理ファイルサイズ、復旧時間を制限しない。

425節と同じWSL ext4、release、CPU 3、4 KiB×272値、順序を変え12組。drainは予算0、boundedはこの試験用に論理容量の1/8（128 KiB）。両方とも終了を含めて計時。ほか4製品は従来通り更新まで。全144試行で再開後1 MiBが一致した。

|方式|幅4 値/s 中央値 [範囲]|幅8 値/s 中央値 [範囲]|幅8 put p50/p99 µs|
|---|---:|---:|---:|
|pc drain|5532 [5000–5773]|7646 [5059–8493]|584/2525|
|pc bounded|6025 [4793–6660]|9122 [7518–9997]|562/2245|
|SQLite|1274 [1093–1522]|2657 [2137–2968]|3018/5530|
|redb|5320 [4385–5817]|8183 [7134–9909]|832/2763|
|RocksDB|3190 [3072–3845]|6185 [4637–7040]|1258/1897|
|LMDB|3941 [2520–4250]|7366 [6563–7916]|989/2044|

幅8は11/12組で改善（ペア倍率中央値1.156）。終了中央値8.34→3.30 ms、残存中央値98,708 B。再開は4.18→7.43 ms、更新・終了・再開合計は39.65→37.03 ms。幅4は9/12組で改善したが、合計53.37→52.88 msと差は小さくput p99も1878→2289 µsへ悪化。再開はopen単体でプロセス起動や全件照合を除外。短い試行で終了コストが大きく、定常性能への外挿はできない。

Lean boundedCloseで先行反映完了後の残量上限と再生結果を証明。入力サイズと同期の正しさは前提。RustでFixedとAppendの予算境界、同一キー上書きと再開を検査。ライブラリ309件、関連統合テスト、Clippy通過。既存Aeneas対象の再抽出一致。新しい終了API自体は未抽出。

~~~sh
taskset -c 3 python3 atomic_epochs.py "$CARGO_TARGET_DIR/release/examples" "$TMPDIR/blob417" measurements/atomic426.csv bounded
python3 plot_atomic_epochs.py bounded
~~~

### 427. 同期一括更新と直後の点検索を交互に行う5製品比較

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/a6e05a9) · [操作別生データ](measurements/mixed427.csv)

![混合負荷の値数毎秒](measurements/mixed427.svg)

Claudeと検討し、同一シードの操作列、同期確定、各読み取り時点の正解を固定した。WSL ext4、CPU 3、release、単一クライアント。初期256値×4 KiB。8値を一括同期更新してから一様ランダムに72回、独立に所有バイト列を取得。34回繰り返し、計272書込値＋2448読取値を測定時間で割った。毎秒のトランザクション数とは異なる。12組で順序を入れ替え、全176,256検索と72回の再開後の全バイトを参照画像と照合した。

|方式|値/s 中央値 [範囲]|get p50/p99 µs|一括更新 p50/p99 µs|検索合計中央値 ms|
|---|---:|---:|---:|---:|
|pc reuse|67670 [62853–73765]|4.65/24.61|564/3736|9.67|
|pc cached|84755 [68900–89860]|0.26/14.50|553/3928|1.72|
|LMDB|68872 [43193–76372]|0.45/2.24|1025/4036|1.31|
|redb|77493 [54287–91253]|1.03/3.48|822/3638|2.81|
|RocksDB|53614 [48469–66595]|1.29/6.10|1332/2068|3.92|
|SQLite|20668 [17950–22724]|5.10/49.77|3161/5367|21.42|

両pc構成は426節のboundedと所有者のlookup_reusedを使用。reuseはデコード済みページ保持を無効化、cachedは初期画像相当の1 MiB・256ページを上限に保持して切替時も引き継ぐ。全12組でcachedの混合速度が改善した。一方、検索p99はLMDBの約6.5倍。一括更新p99も改善していない。小さい画像で総メモリ上限は統一していない。比較対象は各アダプターの設定に限る。計時は操作ごとで照合と初期投入を除き、pcはログ準備と終了も含む。分位点は全試行の操作をまとめて算出。

ライブラリ変更なし。Rustテスト、比較用Clippy、既存のLean上の読み取り・公開・復旧証明とAeneas再抽出一致を確認。比較ドライバーは証明対象外。

~~~sh
cargo build --release --locked --example forecast --example blob_patch
g++ -std=c++20 -O3 -Wall -Wextra -Werror -I/tmp/pc265/usr/include blob_patch.cc -lrocksdb /tmp/pc265/usr/lib/x86_64-linux-gnu/liblmdb.a -pthread -o "$TMPDIR/blob427"
taskset -c 3 python3 mixed_atomic.py "$CARGO_TARGET_DIR/release/examples" "$TMPDIR/blob427" measurements/mixed427.csv
python3 plot_mixed_atomic.py measurements/mixed427
~~~

### 428. 確定済みの探索経路を先にキャッシュする

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/d3f2e5b) · [操作別生データ](measurements/mixed428.csv)

![準備時間を含む混合負荷](measurements/mixed428.svg)

ReadSession::warm_path は指定キーの候補葉まで通常の検証とキャッシュ登録を行い、値の複製を省く。PipelinedRedo::warm_lookup_paths は新しい読み取り用キャッシュの準備が成功した後に交換する。先行版の反映中は拒否する。確定した本体のみを読み、以後の参照では未反映の更新を優先する。交換中は旧キャッシュ分もメモリを使う。

427節と同じWSL ext4、CPU 3、release、12組。warmは投入後に既知の256キーを昇順で指定。将来の検索列は使わない。両方とも1 MiB・256ページ上限。全176,256検索と72回の再開結果が一致した。

|方式|混合値/s 中央値 [範囲]|検索 p50/p99 µs|8値同期更新 p50/p99 µs|
|---|---:|---:|---:|
|cached|80954 [42390–92651]|0.30/15.33|594/4777|
|warm|79551 [60235–97839]|0.29/11.18|589/4014|
|LMDB|69561 [56078–75209]|0.44/2.24|1021/2612|
|redb|73055 [55336–84732]|1.04/3.77|866/3064|
|RocksDB|54421 [26631–68832]|1.32/6.60|1296/4631|
|SQLite|20307 [12231–22724]|6.25/48.87|3123/9522|

検索p99は各方式29,376件の合算で27%短縮。試行別でも12組中11組で短縮。検索時間合計の中央値は1.92→1.29 ms。一方ログ準備を含む準備時間は2.71→3.39 msで、混合速度では4組だけ改善した。短い試行で事前準備を回収できるとは限らず、既定では無効。Claudeと検討した容量競合の有無はこの比較だけでは判定できない。

Lean warmedPathsExactでは同じ不変のページ列に任意の事前参照を追加してもキャッシュを介した解決結果が一致することを確認。経路の生成や実際のRustキャッシュ実装は抽出対象外。Rustでは空の木、欠番、更新優先、反映中の拒否と反映後の再取得を検査。ライブラリ310件、関連統合テスト、Clippy通過。既存Aeneas対象は再抽出一致。

427節のビルド後に実行する。

~~~sh
taskset -c 3 python3 mixed_atomic.py "$CARGO_TARGET_DIR/release/examples" "$TMPDIR/blob427" measurements/mixed428.csv warm
python3 plot_mixed_atomic.py measurements/mixed428
~~~

### 429. 値の合計とページの保存サイズの差で起きる追い出し

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/2185b68) · [通常測定](measurements/fit429.csv) · [診断](measurements/diag429.csv) · [検索ごとのカウンタ差分](measurements/diag429.csv.detail.csv)

![検索p99](measurements/fit429-tail.svg)
![混合速度](measurements/fit429.svg)

初期画像は1,048,576 B。これをページ予算にすると全ページの計上額1,049,729 Bに1,153 B足りない。warmは全キーを先読みしてもページ単位の追い出しが発生する。fitは初期投入直後の本体の末尾位置1,049,745 Bを予算とする。上限の増分は1,169 B。ページ数上限は共通で256。実メモリ使用量とは異なり、更新後のファイルには不要ページも含まれるため、常時この値に追従する設定にはしていない。

Claudeと検討し、通常測定とは別にlookup_statsで現行・反映中の読み取りビューのカウンタを各検索直後に取得した。各方式29,376検索、うち12,759件はページを参照せず更新分で解決した。ミスはデコード済みキャッシュにないことを表し、物理ディスク読み出しの回数は未測定。

|事前準備|予算|ミスを含む検索|検索中の追い出し|
|---|---|---:|---:|
|なし|値合計|531|352|
|あり|値合計|383|387|
|なし|本体末尾|191|0|
|あり|本体末尾|0|0|

428節と同じWSL ext4、CPU 3、release、12組。通常測定の検索p99は10組で短縮。試行別p99の範囲はwarm 1.28–15.07 µs、fit 1.12–1.77 µs。混合速度は5組で改善し中央値は1.4%低下。効果は主に検索遅延のばらつきに表れた。

|方式|混合値/s 中央値 [範囲]|検索 p50/p99 µs|8値同期更新 p50/p99 µs|
|---|---:|---:|---:|
|warm|81004 [69232–87850]|0.29/12.58|563/3855|
|fit|79871 [55896–92658]|0.32/1.43|593/4114|
|LMDB|67977 [57917–76412]|0.44/2.08|996/2592|
|redb|74504 [66797–85321]|1.06/3.93|849/2624|
|RocksDB|54314 [49244–57762]|1.45/6.75|1309/2084|
|SQLite|21036 [18571–22831]|6.88/47.26|3054/4624|

通常と診断の計120試行で各検索と再開後全件が一致。Lean lookupBudgetsEqualで同じページ列に対して予算と事前参照を変えても内容が一致することを確認。Rustライブラリ310件、関連統合テスト、Clippy通過。既存Aeneas対象は再抽出一致。新しい観測APIや速度は証明対象外。

427節のビルド後に実行する。

~~~sh
for mode in diag fit; do
  taskset -c 3 python3 mixed_atomic.py "$CARGO_TARGET_DIR/release/examples" "$TMPDIR/blob427" "measurements/${mode}429.csv" "$mode"
done
python3 plot_mixed_atomic.py measurements/fit429
python3 plot_probe_tail.py measurements/fit429 measurements/diag429.csv.detail.csv
~~~

### 430. 現行ルートから到達できるページだけを計上して事前に読み込む

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/6f5c237) · [初期投入直後](measurements/live430.csv) · [計上額](measurements/live430.csv.charges.csv) · [更新後](measurements/aged430.csv) · [更新後の計上額](measurements/aged430.csv.charges.csv)

![初期投入直後](measurements/live430.svg)
![6回の更新後](measurements/aged430.svg)

PipelinedRedo::try_warm_live_base(pages, bytes) は固定した本体のルートから子をたどり、キー一覧なしで各ページを一度だけ登録する。収まればページ数と符号化後の合計を返し、超過時は旧キャッシュを維持してNoneを返す。未反映の値は引き続き優先する。先行版の反映中は拒否。新旧プールと走査用領域の一時的な共存に注意。Claudeと検討した世代ごとのカウンタ永続化は未実装で、今回の会計には走査が必要。

429節と同じWSL ext4、CPU 3、release、各12組。fitは全キーを指定、liveは到達可能ページを直接走査。両方式とも上限は256ページ・本体末尾。更新後は同一値で先頭6キーを順に上書きし、毎回反映してから計時。初期状態は17ページ1,049,729 B。更新後はファイル末尾1,443,909 Bに対し有効17ページ1,049,731 Bだった。差394,178 Bにはヘッダーも含む。両方式で計上額が一致し、実メモリ削減を示す数値ではない。

|条件|混合値/s 中央値 [範囲]|事前準備中央値 µs|検索p99 µs|8値更新p99 µs|
|---|---:|---:|---:|---:|
|初期 fit|83473 [68255–94842]|542|1.31|3752|
|初期 live|81689 [77436–96170]|620|1.27|4070|
|初期 LMDB|69202 [63533–74064]|対象外|2.14|2990|
|初期 redb|75558 [61953–97286]|対象外|3.26|2773|
|初期 RocksDB|57486 [43920–66735]|対象外|5.77|2573|
|初期 SQLite|21670 [20489–27070]|対象外|43.24|4213|
|更新後 fit|76732 [51823–88991]|779|1.48|4138|
|更新後 live|77587 [71298–94388]|616|1.49|4087|

liveの混合速度は初期5/12組、更新後6/12組で改善。速度の優位は確認できない。全96試行で各検索と再開結果を照合。Lean fillLiveExactで容量内の検証済みフレーム列が追い出しなしに格納されることを証明。列挙とサイズ取得は前提。Rustで反映4回、上限ちょうどと1ページ・1 B不足、旧プール保持、全件ヒットを検査。関連テストとClippy通過。既存Aeneas対象は再抽出一致。追加したRust走査は未抽出。

427節のビルド後に実行する。

~~~sh
for mode in live aged; do
  taskset -c 3 python3 mixed_atomic.py "$CARGO_TARGET_DIR/release/examples" "$TMPDIR/blob427" "measurements/${mode}430.csv" "$mode"
  python3 plot_mixed_atomic.py "measurements/${mode}430"
done
~~~

### 431. 混合負荷を4回の自動ログ切替まで延長する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/e5620e4) · [キャッシュ継承](measurements/rotate431.csv) · [ログ準備](measurements/prepared431.csv)

![ログ切替と更新時間](measurements/prepared431-rotations.svg)
![混合性能](measurements/prepared431.svg)

429節のfitを基準に、各試行136バッチ（8値更新、72検索）、12組、WSL ext4、CPU 3、release。論理1 MiBのPCR2ログは31バッチで交代。各比較は別試行。全144試行で検索と再開後の画像が一致した。

Claudeと検討した[固定ページの継承](measurements/rotate431-rotations.svg)は[毎秒58,050→55,155値](measurements/rotate431.svg)で改善4/12組。検索p99も1.69→1.89 µs。更新中央値は初回区間555 µsから以後1,266 µsに増加（区間先頭を除外）。そこでログを準備する処理を別に比較した。

|方式|混合値/s 中央値 [範囲]|検索p99 µs|同期更新 p50/p99 µs|
|---|---:|---:|---:|
|fit|59895 [55097–73894]|1.58|1195/3631|
|prepared|68603 [54323–79076]|1.58|1072/2446|
|LMDB|73982 [66305–87873]|1.87|966/2101|
|redb|85753 [62737–95376]|3.24|762/2828|
|RocksDB|57325 [45211–68971]|5.88|1197/2868|
|SQLite|22929 [18343–26691]|40.66|2867/5899|

preparedは最初の予備ログ全域を事前に書き、以降は既存の先頭1バイト準備を使用。9/12組で改善し、切替バッチ中央値は3,313→1,944 µs。一方、各区間先頭を除く更新中央値は586、580、1,247、1,229、1,280 µs。全域を準備した2区間の後に遅くなった。物理デバイス内部の割り当ては未観測。

427節のビルド後に実行。既存のRust戦略を組み合わせ、比較用Clippyを通過。

~~~sh
for mode in rotate prepared; do
  taskset -c 3 python3 mixed_atomic.py "$CARGO_TARGET_DIR/release/examples" "$TMPDIR/blob427" "measurements/${mode}431.csv" "$mode"
  python3 plot_mixed_atomic.py "measurements/${mode}431"
  python3 plot_rotations.py "measurements/${mode}431"
done
~~~

### 432. 予備ログを切替のたびに同じ範囲まで準備する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/c235a13) · [全操作](measurements/repeat432.csv) · [切替前後のプロセス終了](measurements/exit432.csv)

![一括更新中央値の推移](measurements/repeat432-rotations.svg)
![5製品比較](measurements/repeat432.svg)

431節で第3区間から再発した遅延に対し、PipelinedRedo::repeat_fixed_preparation で以降の自動切替でも準備範囲を指定できるようにした。Claudeと検討し、入力を検証してからゼロ化したバッファを共有する。最初の予備ログはstart_preparationで開始。単発の明示指定を優先する。旧ログの反映・削除・ディレクトリ同期後に次を作る順序、同時2本の上限と各バッチの同期を維持。既定は変更しない。

431節と同じ条件で再測定。repeatは毎回論理1 MiB分を全域準備。WSL ext4、CPU 3、release。1試行136バッチで1,088値を同期更新し9,792値を検索、12組。準備と終了を含む。全72試行で検索ごとの内容と再開後全件が一致した。

|方式|混合値/s 中央値 [範囲]|検索p99 µs|同期更新 p50/p99 µs|
|---|---:|---:|---:|
|prepared|65843 [50793–72122]|1.73|1126/2831|
|repeat|95742 [56367–107583]|1.68|597/2863|
|LMDB|71415 [54101–86825]|2.03|1014/2361|
|redb|86356 [74464–93160]|3.24|798/2473|
|RocksDB|56921 [35467–70596]|6.73|1256/3784|
|SQLite|21511 [19853–23269]|42.31|2929/6091|

対preparedで11/12組改善。初回区間を除いた通常バッチ中央値は1,181→595 µs。切替バッチは1,921→2,033 µs、更新p99もわずかに増えた。短い試行や異なる媒体で同様の利得は保証できない。

別試行で各切替の直前・直後・次の確定後に終了し24/24回で復旧画像が一致した。再開中央値24.60→25.61 ms。12試行の出力ブロック合計298,360→371,920（約25%増）。初期投入込みで終了時点までのプロセス会計。物理SSDの書込量や電源断耐性は未測定。

Lean repeatedSpareReplayで各準備が任意の接頭辞で中断された空き領域に完全なログが置かれた場合の反復再生を証明。世代の公開順と確定済みバイト保持は前提。Rustで8回の投入、予備ログのゼロ内容、不正設定の拒否と再開を検査。ライブラリ312件と関連統合テスト、Clippy通過。既存Aeneas対象の再抽出一致。新設定自体は抽出対象外。

427節のビルド後に実行する。

~~~sh
bin="$CARGO_TARGET_DIR/release/examples"
taskset -c 3 python3 mixed_atomic.py "$bin" "$TMPDIR/blob427" measurements/repeat432.csv repeat
taskset -c 3 python3 rotation_exit.py "$bin/forecast" measurements/exit432.csv
python3 plot_mixed_atomic.py measurements/repeat432
python3 plot_rotations.py measurements/repeat432
~~~

### 433. 予備ログの領域予約とゼロ書き込みを比較

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/6f472f8) · [操作別](measurements/storage433.csv) · [出力ブロックとRSS](measurements/storage433.csv.blocks.csv) · [強制終了](measurements/exit433.csv)

![予備ログの準備方法別の混合速度](measurements/storage433.svg)

PipelinedRedo::reserve_fixed_spares でLinuxのfallocate（KEEP_SIZE）を選択可能にした。対象は新規作成しゼロ拡張した固定長の予備ログだけ。単発の明示指定は優先し、未対応や空き容量不足はワーカー合流時にエラーとして返す。再開が必要。既定と同期順序は変更していない。

432節と同じWSL ext4、CPU 3、release、136バッチ、12組。最初のログは全方式で全域に書き込む。以降の予備ログについて準備方法を交互に変更した。出力ブロックは初期投入・未使用の予備ログを含むプロセス会計の中央値で、SSD内部の書き込み量は測定していない。

|予備ログ|混合値/s 中央値 [範囲]|8値更新 p50/p99 µs|検索p99 µs|出力ブロック|
|---|---:|---:|---:|---:|
|全域ゼロ|93906 [65622–104559]|612/2574|1.67|53868|
|前半ゼロ|74089 [55629–80952]|909/2608|1.81|43628|
|領域予約|56780 [36801–69585]|1233/3805|1.91|33388|
|長さのみ設定|59135 [44689–67538]|1231/2975|1.77|33388|

Claudeと検討した切替時の同期競合だけでは遅延を説明できない。切替後の各区間で、先頭を除いたバッチ番号1–14と15以降の更新中央値は、前半ゼロで707→1,302 µs、全域ゼロで692→561 µs。予約だけでは前半も1,420 µsだった。この環境で全域ゼロは他3方式を各12組すべてで上回った。未書込領域の変換コストは仮説で、カーネル内訳は未測定。

48試行の検索・再開画像と別の48回の強制終了後の全件が一致。Lean reservedSpareReplayは領域予約で論理バイトが変わらない前提で再生結果を証明。OSの割当機構および新Rust API自体は未抽出。Rustで予約後のゼロ内容、再開、追記形式への誤指定を検査。関連テスト、Clippy、既存Aeneas対象の再抽出一致を確認。

427節のビルド後に実行する。

~~~sh
bin="$CARGO_TARGET_DIR/release/examples"
taskset -c 3 python3 mixed_atomic.py "$bin" "$TMPDIR/blob427" measurements/storage433.csv storage
taskset -c 3 python3 rotation_exit.py "$bin/forecast" measurements/exit433.csv reserve sparse half full
python3 plot_mixed_atomic.py measurements/storage433
~~~

### 434. 固定長ログでゼロとFFだけをエスケープする

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/ad10b3c) · [混合負荷](measurements/encoding434.csv) · [出力ブロック](measurements/encoding434.csv.blocks.csv) · [終了・再開](measurements/exit434.csv)

![混合負荷の速度](measurements/encoding434.svg)

Claudeと検討したRedoLayout::Escapedを選択肢に追加。00をFF 01、FFをFF 02に変換し、ほかのバイトはそのまま保存する。末尾の単独FFは未完了として扱う。ゼロ以降の非ゼロ、未知のエスケープ、論理上限超過を拒否する。CRCとオフセットの検査は復号後に実施。最後の完全なフレームまでのエスケープ数から物理追記位置を復元する。

新規ディレクトリで選択し、再開も同じ方式を指定する。拡張子は.escaped。既存ログの変換は行わず、異なる方式での再開を拒否する。公開列挙型の網羅的なmatchには新しい分岐が必要。最悪時に全バイトが2倍になるためファイル長は従来と同じ。既定のAppendは変更していない。

433節と同じWSL ext4、CPU 3、release、136バッチ、12組。均一乱数の値なら期待膨張率は1＋2/256。expectedはこの仮定から事前にゼロを書く量を決める。ヘッダーや実データの偏りは見込んでいない。予測を超えても通常の同期書き込みを続ける。

|符号化と準備|混合値/s 中央値 [範囲]|8値更新 p50/p99 µs|検索p99 µs|出力ブロック中央値|
|---|---:|---:|---:|---:|
|従来・全域|97247 [83188–107643]|591/2288|1.42|53868|
|Escaped・全域|102278 [79088–111121]|559/2476|1.44|45208|
|Escaped・expected|105296 [67145–120951]|559/2212|1.50|33016|
|Escaped・予備は長さのみ|61596 [41055–70723]|1166/3111|1.70|24728|

expectedは従来比9/12組で高速化、中央値で出力ブロック38.7%減。最低速度は従来を下回った。出力ブロックはプロセス会計で、物理SSDの書込量は未測定。48試行の検索と再開画像、24回の確定直後の強制終了で全件一致。再開中央値は従来10.33 ms、expected 10.06 ms。

Lean escapedPrefix・escapedCut・escapedBoundsで往復、末尾に残るマーカー、非ゼロ性と長さ上限を確認。Rustで全256値と小さな原子バッチの全切断位置を走査し、修復後の追加・再開を確認。同期済み部分の保持と接頭辞書き込みは前提。関連テストとClippy通過、既存Aeneas対象は再抽出一致。新しいRust符号器自体は未抽出。

427節のビルド後に実行する。

~~~sh
bin="$CARGO_TARGET_DIR/release/examples"
taskset -c 3 python3 mixed_atomic.py "$bin" "$TMPDIR/blob427" measurements/encoding434.csv encoding
taskset -c 3 python3 rotation_exit.py "$bin/forecast" measurements/exit434.csv full expected
python3 plot_mixed_atomic.py measurements/encoding434
~~~

### 435. 直前に確定したログの符号化倍率から予備ログの準備量を決める

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/8e914b4) · [全30条件の中央値・範囲・遅延・出力](measurements/skew435.csv) · [操作ごとの圧縮CSVと出力ブロック](measurements/skew435/) · [強制終了](measurements/exit435.csv)

![固定予測と自動予測の混合速度](measurements/skew435.svg)

PipelinedRedo::predict_escaped_spares は自動切替時に直前のログの書き込み位置と論理長を取得する。容量をL、物理長をP、論理長をNとし、2バイト単位の準備量を min(L, ceil(L×P/(2×N))) とする。観測できないときは設定した初期値を使う。準備済みの次のログには手を加えず、その次から反映。論理容量、最大物理長、確定応答、復旧規則は共通で、予測状態は永続化しない。

Claudeの提案を受け、WSL ext4、CPU 3、releaseで更新値の分布を5通りにした。初期1 MiBは均一乱数。136回の8値同期更新と各72検索、各条件12組。固定側と予測側の初期倍率はともに129/128。50%は偶数位置、99%はバッチ先頭から指定割合を上書きし、残りは乱数。切替条件は68バッチ後に均一から99%ゼロへ変更。全360試行で検索ごとの値と再開時全件が一致した。

|更新値|固定 値/s|予測 値/s|予測が速い組|LMDB|redb|RocksDB|SQLite|
|---|---:|---:|---:|---:|---:|---:|---:|
|均一|107799|105822|5/12|69710|84068|59162|21481|
|50%ゼロ|45046|48234|10/12|61299|84964|52011|20310|
|99%ゼロ|73203|77777|7/12|68513|84165|54947|22462|
|99% FF|15955|17520|10/12|13923|23895|13729|5135|
|途中切替|18796|19252|6/12|14457|23995|14182|4984|

同じ分布内で実行順を交代した。分布ごとにまとめて実行したため、後半のFFと途中切替では全製品で大幅な低速化が重なっている。行間の差をデータ分布だけでは説明できない。

99%ゼロでは予測側の同期更新中央値が953→726 µs、p99は2.15→3.76 ms、出力ブロック中央値は41,544→49,576。均一では混合速度が1.8%低下した。出力量や遅い更新を優先する場合に不利なため選択制とした。

ログ切替前後に更新値を偏らせた別試験でもプロセス終了24回すべてで復旧内容が一致。Lean scaledPrefixBound、escapedPadded、scaledSpareReplay で準備上限とゼロ初期化中断後の完全な符号列の復元を確認。実際の長さ取得と同期済みバイト保持が前提。新しいRust予測器の抽出や速度の保証は含まない。 Rustの関連試験とClippyを通過し、既存のAeneas対象の再抽出結果も一致した。

427節のビルド後に実行する。公開した生データは操作別CSVのみgzip圧縮している。

~~~sh
bin="$CARGO_TARGET_DIR/release/examples"
for mode in zero uniform half ff switch; do
  taskset -c 3 python3 mixed_atomic.py "$bin" "$TMPDIR/blob427" "$TMPDIR/${mode}435.csv" skew "$mode"
done
python3 plot_skew.py "$TMPDIR" measurements/skew435
taskset -c 3 python3 rotation_exit.py "$bin/forecast" measurements/exit435.csv expected predict
~~~

### 436. 残りの一括更新件数で予備ログの準備量を抑える

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/3d32d61) · [99%ゼロ](measurements/zero436.csv) · [均一](measurements/uniform436.csv) · [ゼロの出力](measurements/zero436.csv.blocks.csv) · [均一の出力](measurements/uniform436.csv.blocks.csv) · [強制終了](measurements/exit436.csv)

![99%ゼロ](measurements/zero436.svg)
![均一](measurements/uniform436.svg)

Claudeと検討し、put_atomic_with_remaining に今回を除く後続バッチ数を渡せるようにした。切替時に今回の符号化前フレーム長から次のログに入る件数を見積もり、さらに先の予備ログが不要なら作らない。必要なら残量でゼロ書き込みの予測を制限する。予測を超えたら通常どおり切り替える。入力が可変長の場合やキー上限が先に効く場合、予測が小さいと次の切替で作成待ちが生じうる。既存の予備ログは保持し、確定応答と回収順は不変。

435節と同条件で自ライブラリの3構成を交互に12組ずつ再測定。単一CPU、WSL ext4、release、1試行136バッチ。上限付きは後続件数だけを参照し、将来の値は参照しない。

|更新値・方式|混合値/s 中央値 [範囲]|更新 p50/p99 µs|出力ブロック中央値|
|---|---:|---:|---:|
|99%ゼロ 固定|70116 [41806–81273]|1043/3265|41544|
|99%ゼロ 予測|81375 [59936–87650]|692/2917|49576|
|99%ゼロ 上限付き|81421 [44188–87346]|703/3342|42968|
|均一 固定|104877 [83006–118234]|546/2149|33016|
|均一 予測|105758 [89432–118542]|549/2033|33048|
|均一 上限付き|106317 [63743–121208]|541/2010|29688|

上限付きの出力ブロックは予測比で99%ゼロ13.3%減、均一10.2%減。プロセス会計でありSSDの実書込量は未計測。混合速度の改善は順に5/12組、7/12組。速度差は明確でなく、99%ゼロでは更新p99が悪化した。

全72試行の検索・再開照合と、別の切替前後24回のプロセス終了で復旧内容が一致。Rustでは残数ゼロの後も更新を続ける場合と最大値を検査。Lean noUnusedSpare、hintedSpareReplay で同じ長さなら収まる場合の不要判定と、予測にかかわらず容量内の完全な符号列を復元できることを確認。新APIのRust抽出は対象外。Rust関連テスト、Clippyおよび既存Aeneas対象の再抽出一致を確認した。

427節のビルド後に実行する。

~~~sh
bin="$CARGO_TARGET_DIR/release/examples"
for mode in zero uniform; do
  taskset -c 3 python3 mixed_atomic.py "$bin" "$TMPDIR/blob427" "measurements/${mode}436.csv" skew "$mode" tail
  python3 plot_mixed_atomic.py "measurements/${mode}436"
done
taskset -c 3 python3 rotation_exit.py "$bin/forecast" measurements/exit436.csv predict tail
~~~

### 437. MVCCで同じ範囲を読み書きする場合と範囲が独立する場合

[比較コード](https://github.com/YoshiakiNishimura/persist-collections/commit/1a70940) · [待機の有無](measurements/mvcc437.csv) · [集計](measurements/mvcc437-summary.csv) · [4並行](measurements/ordered437-4.csv) · [集計](measurements/ordered437-4-summary.csv) · [8並行](measurements/ordered437-8.csv) · [集計](measurements/ordered437-8-summary.csv)

![4並行の比較](measurements/ordered437-4.svg)
![8並行の比較](measurements/ordered437-8.svg)

Claudeと検討し、WSL ext4、release、CPU 2–5に固定。全キーを0で初期化し、初期版を保持しながら合計256回、64キーの範囲の合計を取得して自分のキーを1増やし同期確定する。sharedでは全員が同じ範囲を読み、書くキーだけ異なる。partitionでは各自が別の範囲を扱う。6反復で各方式が各実行位置を一度ずつ占める。再試行・待機を含み、初期化と再開照合は除外。全216試行の応答合計列、初期版、再オープン後の全キーを検査した。

[4並行での開始前待機の比較](measurements/mvcc437.svg)では、共有範囲のグループ確定に開始前待機と待機数の通知を加えると、再試行中央値が340→0回、試行別p99の中央値が41.52→20.81 ms、速度は559→527件/s。再試行削減だけでは直列化のコストが残る。

次に待機付きMVCCと、サーバーで同じ操作を順に評価してグループ内の中間結果を使い回す方式を比較した。表は件/sの中央値、括弧内は応答p99の中央値ms。試行別速度範囲は上記集計を参照。

|方式|4並行 独立|4並行 共有|8並行 独立|8並行 共有|
|---|---:|---:|---:|---:|
|待機付きMVCC|1971 (4.15)|589 (9.40)|900 (20.58)|127 (94.34)|
|順序付き範囲更新|910 (15.73)|1062 (5.58)|427 (37.06)|423 (34.04)|
|RocksDB|1237 (5.42)|794 (102.60)|757 (21.49)|187 (771.01)|
|SQLite WAL|621 (80.06)|625 (92.93)|159 (1035.37)|151 (1039.47)|
|LMDB|545 (137.97)|575 (157.53)|129 (981.08)|127 (876.88)|
|redb|748 (68.59)|768 (74.65)|176 (596.43)|181 (584.92)|

共有では順序付きが4・8並行とも6/6組で優勢、独立では待機付きMVCCがともに6/6組で優勢。順序付きの適用範囲は同じコマンドをサーバー側で実行できる処理に限る。各製品の同期や読み取りAPIは異なり、RocksDBは固定キー集合で各キーをGetForUpdateする。動的な挿入によるファントムは対象外。特に8並行の途中で全製品の速度が変動したため、並行数間の倍率は比較しない。各試行256標本のp99も不確かさが大きい。

ライブラリの変更なし。既存LeanのadmissionSerialとorderedRangesはそれぞれの直列実行との一致を扱う。実行順序が異なる場合の個別応答の一致は仮定していない。 Rust関連テスト、Clippy、既存Aeneas対象の再抽出一致を確認した。

~~~sh
cargo build --release --locked --example contend
g++ -std=c++20 -O3 -Wall -Wextra -Werror -I/tmp/pc265/usr/include contend.cc -lrocksdb /tmp/pc265/usr/lib/x86_64-linux-gnu/liblmdb.a -pthread -o "$TMPDIR/contend437"
bin="$CARGO_TARGET_DIR/release/examples/contend"
taskset -c 2-5 python3 mvcc_compare.py "$bin" "$TMPDIR/contend437" measurements/mvcc437.csv 4
for n in 4 8; do
  taskset -c 2-5 python3 mvcc_compare.py "$bin" "$TMPDIR/contend437" "measurements/ordered437-$n.csv" "$n" ordered
done
for stem in mvcc437 ordered437-4 ordered437-8; do python3 plot_mvcc_compare.py "measurements/$stem"; done
~~~

### 438. 読み取り範囲と更新キーから実行前に方式を選ぶ

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/7381ec2) · [生データ](measurements/mvcc438.csv) · [速度範囲・遅延・選択時間](measurements/mvcc438-summary.csv)

![範囲別の自動選択](measurements/mvcc438.svg)

Claudeと検討し、admission::RangeAccess::new(low, high, write) で閉区間とその中の更新キーを宣言する。RangePlan::choose は全員の宣言を比較し、書き込み同士または読み書きが一組でも競合すればOrdered、それ以外はGroupedMvccを返す。読み取り同士の重なりは許容する。追加割り当てなし、最悪時の比較数は n(n−1)/2。混在時の連結成分分割は未実装。

ライブラリは方式を提案し、比較用のauto-rangeが実際に対応する実行器へ振り分ける。同じ決定的な範囲操作を両方式で実行できる場合に限る。宣言は検証の代わりにはならない。一般のトランザクションや実行途中の移行は対象外。

437節の条件で自ライブラリの3構成を各6反復。全108試行で応答列、初期版と再開後の値を検査した。速度は宣言構築・選択を含む中央値（件/s）。自動選択の時間中央値は条件ごとに0.45–2.93 µsで、256操作につき一度だけ発生する。

|並行数・範囲|待機付きMVCC|順序付き|自動 [最小–最大]|自動 p99 ms|
|---|---:|---:|---:|---:|
|2 独立|1153|1168|1092 [258–1385]|6.04|
|2 共有|541|1076|1112 [242–1234]|6.68|
|4 独立|2178|2328|2298 [2242–2516]|2.60|
|4 共有|579|2394|2365 [1952–2787]|2.76|
|8 独立|3958|4494|4379 [2710–4609]|3.82|
|8 共有|581|5007|4346 [2208–5457]|3.12|

共有範囲では順序付きの効果が大きい。独立範囲では前節と異なり固定の順序付きが中央値で優勢だった。全方式で試行間のばらつきがあり、競合の有無だけでは常に最速の方式を選べない。

Lean independentPlan で非競合の全ペア条件と選択の一致を証明した。rangeProgramSerial と selectedRangeSerial で両方式が同じ受理順なら同じ直列実行の最終状態になることを示した。MVCC側には確定時の検証済み履歴が必要。実行順の異なる個別応答の一致までは保証しない。Rustで端点、重複キー、不正な宣言と既存の待機処理を検査。関連テスト、Clippy、既存Aeneas対象の再抽出一致を確認。追加したRustの選択関数は未抽出。

~~~sh
cargo build --release --locked --example contend
taskset -c 2-5 python3 mvcc_auto.py "$CARGO_TARGET_DIR/release/examples/contend" measurements/mvcc438.csv
python3 plot_mvcc_auto.py measurements/mvcc438
~~~

## 439. 読み手の世代が重なるときの履歴回収

[計測コード](https://github.com/YoshiakiNishimura/persist-collections/commit/018ded0) · [全4608更新](measurements/staggered439.csv)

WSL Linux の ext4、CPU 3 固定、release 全機能。history_latency のテストバイナリを staggered.py に渡し、3方式の全6順列で各方式6回。単一スレッドで同じキーを256回同期更新し、16更新ごとに読み手を追加、最大4世代を同時に保持。終端以外は64更新後に解放。全16件で旧値の再読と確定時の競合、最後に履歴256件の回収、空ディレクトリ、再オープン後の最新値を照合。回収上限8件、保持余裕0、throttle は解放時にリセットし最大16回延期。

|方式|更新/秒（最小〜最大）|回収回数|更新中の累積GC ms|更新 p50 / p99 ms|最終回収 ms|
|---|---:|---:|---:|---:|---:|
|paced|125.89（119〜137）|256|394.28|6.98 / 15.92|22.06|
|selective|130.56（123〜144）|256|380.66|7.05 / 14.78|18.82|
|throttle|139.02（129〜144）|152|229.08|6.45 / 15.64|20.09|

![更新中の累積GC時間](measurements/staggered439.svg)

各試行の中央値。更新時間は同期確定とGC呼び出し、更新/秒は読み手の開始・検証・解放と最終回収も含む。各更新直後の未回収は最大64件、うち回収可能分は最大12件で全方式同じ。throttle は paced 比で累積GC時間が42%減り、更新/秒が10%増えた。実行1回あたりは約1.5 msで、主な差は回数。試行別p99はthrottleで12.70〜30.78 msと振れ、裾の改善は確認できない。短い重複期間の診断で、並列実行や長期運転、個別のロック試行数は未測定。Claudeとの検討を踏まえ、次は解放通知と満杯バッチを組み合わせた場合を比較する。

## 440. 読み手の解放通知と履歴の一括回収

[計測と証明](https://github.com/YoshiakiNishimura/persist-collections/commit/75d2805) · [全4608更新](measurements/staggered440.csv)

439節と同じWSL ext4・CPU 3・release、16世代の読み手、各試行256同期更新。staggered.py にバイナリと throttle full wake を指定し、全6順列で比較した。前節とは実行速度が大きく異なるため同時期の再測定値だけで比較する。full は throttle の回収量を最大8件まで詰め、wake はさらに HistoryReleaseGate で解放時に起床し、8件未満なら最大16回延期する。既存の選択肢を組み合わせ、既定動作は維持した。

|方式|更新/秒（試行範囲）|回収回数|累積GC ms|更新 p50 / p99 ms|最終回収 ms|回収可能な残件の最大 / 延べ件数|
|---|---:|---:|---:|---:|---:|---:|
|throttle|37.93（36.64〜39.36）|152|846.10|25.67 / 49.44|75.95|12 / 444|
|full|40.47（38.51〜42.00）|92|511.57|23.64 / 51.88|73.89|8 / 96|
|wake|42.44（39.58〜46.30）|40|222.81|22.38 / 49.58|70.79|8 / 96|

![更新中の累積GC時間](measurements/staggered440.svg)

各指標は6試行の中央値。残件は更新直後に数え、延べ件数は256回分の合計。wake は throttle 比で更新中の累積GC時間が74%減り、最終回収込みの更新/秒が12%増えた。未回収総数のピークは全方式64件。p99の改善は見られず、wake でも43〜65 msにばらついた。全試行で旧値、競合、全件回収、再起動後の値を照合。通知をすべて落とす miss も別途1回実行し、連続延期が16回以内に収まることを確認した。

Lean 4 の gateDrains は初回が実行可能で新たな解放も失敗もなく、毎回上限まで回収できる場合、n回後の残件が初期件数から n × 上限を引いた値（下限0）に一致することを示す。通知欠落時の実行機会は gateProgress による。実時間の上限やOSの挙動は含まない。Aeneas は既存の証明カーネルの再抽出照合で、今回の計測ループは対象外。

検証時、並列のライブラリテストで既存の escaped_prefix_repair_and_atomic_append が一度 WouldBlock を返した。直列再実行は317件成功、4件無視。原因は未特定で、並列時の問題は未解決。

## 441. 遅い更新のうち履歴回収に使った時間

[集計コードとテスト分離](https://github.com/YoshiakiNishimura/persist-collections/commit/dd19743) · [抽出した54件](measurements/tail441.csv) · [元データ](measurements/staggered440.csv)

440節の実測を再集計した。各試行256件から更新時間上位3件を選び、同じ更新のGC呼び出し時間とそれ以外を分けた。各方式18件の平均で、別々の分位点を引いた値ではない。

|方式|実際に回収処理を呼んだ件数|GC内 ms|GC外 ms|GC内の時間比|全256件のGC外p99の中央値（範囲）ms|
|---|---:|---:|---:|---:|---:|
|throttle|16/18|10.12|42.22|19.34%|43.93（41.07〜47.13）|
|full|10/18|6.07|54.30|10.05%|45.99（39.38〜76.19）|
|wake|7/18|5.87|50.88|10.35%|43.57（39.14〜59.82）|

![遅い更新の内訳](measurements/tail441.svg)

wake の遅い18件中11件は回収を延期していた。GC内には延期判定も含む。GC外には同期確定・計測・OSの待ち時間などが含まれ、過去のGCによるI/Oの影響も切り分けていない。次に同期先ごとの時間を調べる。

前節の WouldBlock については、並列テストが子プロセスを起動するとき、実行ファイルの切り替えまで別スレッドのロック付きファイルを継承し得る。原因の断定はできないため、即時再オープンを繰り返すテストだけを専用プロセスで実行し、最後まで走ったことを親で照合するようにした。製品のロック取得や再試行条件は変更していない。

## 442. 同期先ごとの時間と計測負荷

[計測コード](https://github.com/YoshiakiNishimura/persist-collections/commit/ac88c81) · [3072更新の個別値](measurements/sync442.csv)

440節の wake を WSL ext4、CPU 3、release 全機能で再実行。sync_phases.py に history_latency と strace のパスを渡し、追跡あり・なしを各6回、組ごとに先後を反転した。旧値・競合・回収・再オープンの照合を全試行で通過。処理量は初回と最終回収を含む256更新から算出した。分位点と内訳はアリーナ初期化を伴う最初の更新を除いた各255件が対象。

|条件|更新/秒|p50 ms|p99 ms|
|---|---:|---:|---:|
|通常|41.48（25.47〜43.45）|23.36（21.69〜23.76）|54.35（44.59〜340.04）|
|strace|32.85（31.81〜33.73）|29.35（28.70〜30.71）|53.94（51.41〜59.60）|

各試行の中央値（最小〜最大）。追跡時の更新/秒は約21%低い。通常実行で生じた極端な遅延は追跡中に再現していない。

|追跡対象の平均 ms|履歴ファイル|履歴ディレクトリ|親ディレクトリ|ページ|アンカー|その他|合計|
|---|---:|---:|---:|---:|---:|---:|---:|
|全1530件|5.82|5.28|5.07|5.71|5.69|2.13|29.70|
|各回の遅い3件、計18件|10.41|9.59|11.54|13.12|8.52|5.74|58.91|

![追跡中の更新時間に占める同期先の割合](measurements/sync442.svg)

strace -f -T -yy で fsync と fdatasync を記録し、履歴一時ファイルから始まる5呼び出しの順序と成功を検査した。その他にはGC、通常の書き込み、追跡の負荷も含む。同期中の経過時間が全体の92.8%、遅い18件の90.3%を占めた。これはデバイス単体の処理時間ではなく、待機やスケジューリングも含む。通常時に同率の改善が得られるとはいえない。次は既存の PCDELTA2 で履歴をページと同時に同期し、削減できる時間とアリーナに残る容量を測る。

## 443. 読み手が重なる期間の履歴配置と回収後の容量

[実験コード](https://github.com/YoshiakiNishimura/persist-collections/commit/3c46f25) · [全4608更新](measurements/staggered443.csv)

WSL Linux ext4、CPU 3、release 全機能、追跡なし。staggered.py に history_latency と --layouts を渡し、3方式の全6順列で各6試行した。440節の wake を共通にし、同じキーを256回同期更新。16件の読み手が最大4世代重なる。別ファイルは通常の commit、埋め込みは commit_inline_history、交互は奇数回だけ埋め込む。単一の u64 変更と索引が十分収まるよう実験上の上限を1 KiBとした。既定値は変更していない。

|履歴配置|更新/秒（最小〜最大）|更新 p50 / p99 ms|最後の回収 ms|回収した別ファイル数|回収後の pages.0 バイト|
|---|---:|---:|---:|---:|---:|
|別ファイル|41.09（38.85〜43.29）|22.99 / 50.26|77.41|256|20,400|
|交互|54.86（53.05〜57.93）|16.02 / 44.02|55.71|128|24,975|
|埋め込み|84.53（81.50〜88.34）|10.52 / 34.31|3.45|0|29,540|

![回収込み更新速度とアリーナ長](measurements/staggered443.svg)

各試行の中央値。読み手の開始と検証、解放、最終回収まで含めた速度は埋め込みで2.06倍。更新p99は32%短縮した。全試行で旧値の再読、競合拒否、別ファイルの削除件数、履歴ディレクトリが空であること、再オープン後の最新値を照合。埋め込みだけでも解放後のピンが残るため、全方式で削除件数がゼロになるまで回収した。

埋め込みではアリーナのファイル長が9,140バイト（45%）増えた。これは物理占有量やDB全体の増加率ではない。埋め込み部分を解放するアリーナのコンパクションは計測外で、長期運用時の速度差は未確定。旧形式しか読めないプロセスとの混在は不可。Lean の inlineRolling と inlinePublication は完全な符号化の往復などを前提に配置混在時の検証を扱う。今回の比較は通常の再オープンまでで、新規のクラッシュ注入や計測コード自体の形式検証は含まない。

## 444. 履歴の埋め込みをアリーナ内の位置で制限する

[実装とLean証明](https://github.com/YoshiakiNishimura/persist-collections/commit/4b6523d) · [全4608更新](measurements/staggered444.csv)

WriteBatch と Transaction で `commit_inline_history_below(limit, ceiling)` を選べる。limit は本文と索引の合計バイト上限。ceiling はアリーナ先頭から履歴フッターの末尾までの許容バイト数で、等しい場合も埋め込める。どちらかを超えると通常の別ファイルに戻る。マニフェスト、データページ、別ファイル用フッターは引き続き伸びるので、**DB全体やアリーナのサイズ制限には使えない**。圧縮後に空きができると再び埋め込める。既定の commit は維持し、埋め込み利用時は全読み手に PCDELTA2 対応が必要。

443節と同じ WSL ext4・CPU 3・release、wake、256同期更新、全6順列。staggered.py と layout_summary.py で --bounded を指定。別の予備実行で全埋め込み時の128件目のフッター末尾を測り、比較用の境界を14,448バイトとした。本文と索引は前節と同じ1 KiB。実運用向けの推奨値ではない。

|方式|最終回収込み更新/秒（範囲）|更新 p50 / p99 ms|最終回収 ms|別ファイル回収数|最終アリーナ長 B|
|---|---:|---:|---:|---:|---:|
|別ファイル|41.52（40.75〜43.61）|22.42 / 49.26|79.05|256|20,400|
|位置制限あり|55.35（53.50〜57.97）|14.97 / 48.47|82.82|128|24,805|
|全埋め込み|83.31（78.41〜87.47）|10.71 / 35.13|6.11|0|29,540|

![回収込み更新速度とアリーナ長](measurements/staggered444.svg)

6試行の中央値。位置制限ありは別ファイル比で速度が33%増え、アリーナ長は22%増えた。p99は37.85〜63.27 msとばらつき、改善は確認できない。前半だけ埋め込むため終盤に残る別ファイルの最大数は通常と同じ64件。コンパクションの時間は含めていない。

両APIで境界一致、1バイト不足、上限ゼロ、競合、再オープンを検査した。Lean 4 の fitsHistoryExact は単一ブロックでの残容量判定と2上限の同値性を、fitsHistoryRead は許容範囲内の完全なエントリを読み戻せることを示す。既存の inlineRolling は混在時の履歴検証を扱う。Aeneas の再抽出照合は既存カーネルが対象で、追加したRustメソッド自体の抽出証明は含まない。

## 445. グループ確定での履歴配置

[実装とLean証明](https://github.com/YoshiakiNishimura/persist-collections/commit/ab09bb5) · [18試行](measurements/group445.csv)

HistoryPlacement を単独更新とグループ確定で共有する。既定は Sidecar。Inline は本文と索引の合計上限 limit とフッター末尾の許容位置 ceiling を持つ。全読み手の PCDELTA2 対応が必要。判定単位は同時に確定するグループ全体で、大きな変更や位置超過は別ファイルに戻る。ページファイル全体の容量制限ではない。

- WriteBatch と Transaction は commit_with_history、CowPutInbox と CowUpdateInbox は serve_history で指定できる。
- CowTransactionInbox の serve 系と範囲集計の既存の配置引数には HistoryPlacement も渡せる。従来の None は別ファイル、Some(limit) は位置制限なしの埋め込みを意味する。

WSL Linux ext4、CPU 3、全機能の release 版ライブラリテストを group_placement.py に渡した。読み手を1つ固定し、4キーの加算を順にキューへ投入済みの状態から開始。4件ずつ96回同期確定し、384件全ての応答値・世代、旧値と競合拒否、履歴回収数、再オープン後の4キーを照合した。各方式6試行、全6順列。本文と索引は合計1 KiBまで。制限ありでは予備実行の48回目の履歴末尾8,283バイトを境界とした。

|方式|更新/秒の中央値（最小〜最大）|1グループ平均処理 ms の中央値|別ファイル数|最終アリーナ長 B|
|---|---:|---:|---:|---:|
|別ファイル|172.6（154.5〜180.0）|23.09|96|8,158|
|位置制限あり|226.3（189.6〜250.1）|17.57|48|12,377|
|全埋め込み|346.0（325.2〜354.9）|11.48|0|16,599|

![検証と回収を含む処理量](measurements/group445.svg)

更新/秒は消費開始から応答照合・読み手検証・最終回収まで。再オープンは計測外。処理時間は消費側の総時間を96で割った値。別ファイルに比べ位置制限ありは31%増、全埋め込みは約2倍。全埋め込みのアリーナ長も約2倍になった。実際の並行クライアントの待ち時間やコンパクションを含む性能は未測定。

MVCCでは両配置で独立更新、同一キー競合、書き込みスキュー、不在キーへの挿入を検査した。Lean の groupPlacementTrace は完全な符号化の往復と所定のフッター長の下で、公開ごとに配置判断と先行バイト列が変わっても復元した履歴列が一致することを示す。既存の inlinePublication は有効な履歴を前提に処理結果を逐次実行と照合する。Aeneas の再抽出対象は既存カーネルで、RustのキューやOSの同期処理自体は含まれない。

## 446. 独立範囲を並行更新する5エンジン比較

[計測実装](https://github.com/YoshiakiNishimura/persist-collections/commit/267f098) · [84試行](measurements/mvcc446.csv)

437節の partition を再測定した。WSL Linux ext4、CPU 2–5、Rust release と C++ -O3。初期版の読み手を維持しながら、4または8クライアントが各自の64キーの合計を読み、範囲内の1キーを増やして同期確定する。全員で256件。各方式を6回、開始位置を変えて順方向と逆方向を対にした。応答の合計列、初期版、再オープン後の全キーを照合。計測に待機を含み、初期化・再オープン・履歴回収は含めない。明示的な再試行は全試行ゼロ。内部のロック待ちは別に計数していない。

![4・8並行の更新速度、線は最小から最大](measurements/mvcc446.svg)

|方式|4並行 件/s（範囲）|p50 / p99 ms|8並行 件/s（範囲）|p50 / p99 ms|
|---|---:|---:|---:|---:|
|別ファイル|193（182–207）|19.01 / 45.72|302（266–351）|23.87 / 57.38|
|位置制限あり|261（255–265）|13.57 / 37.37|379（342–541）|15.16 / 57.38|
|全埋め込み|438（409–493）|8.15 / 18.90|742（495–988）|9.40 / 29.56|
|SQLite WAL|157（147–161）|5.32 / 436.96|141（126–159）|5.19 / 1185.90|
|redb|159（134–182）|6.06 / 440.47|169（153–176）|5.63 / 622.73|
|LMDB|118（107–127）|7.70 / 638.39|121（112–133）|7.79 / 796.49|
|RocksDB|332（297–381）|11.47 / 24.08|705（442–757）|10.67 / 25.40|

表は試行別指標の中央値。先頭3行は共通の待機制御付きMVCCで、埋め込みの本文と索引上限はOSページサイズ。位置制限は予備実行の全埋め込み最終ファイル長の半分（4並行14,561 B、8並行15,136 B）。別ファイルに戻った確定グループは合計で50.9%と55.5%。アリーナ長の中央値は別ファイル／制限あり／全埋め込みの順に4並行で22,758／25,624／28,810 B、8並行で25,552／28,020.5／30,832 B。別ファイル容量は含まない。

全埋め込みは別ファイルより両並行数とも6組すべてで高速。RocksDBとの比較では4並行で6組、8並行では3組だけ上回った。8並行ではp99もRocksDBの方が短く、全埋め込みの確定回数は理想の32回に対して中央値40.5回。次はグループの充足度と待ち時間を分けて調べる。各製品の読み取りAPIと同期の実装は異なり、RocksDBは固定キーを個別にロックする。競合範囲、動的挿入、長期運用には一般化できない。

再現は437節と同じ方法で contend の両バイナリを作成し、tools/bench で次を実行する。

~~~sh
taskset -c 2-5 python3 mvcc_placement.py "$bin" "$TMPDIR/contend437" > measurements/mvcc446.csv
python3 plot_mvcc_placement.py
~~~

## 447. 要求が続いたときだけグループ確定の待ち時間を延ばす

[実装と証明](https://github.com/YoshiakiNishimura/persist-collections/commit/089aace) · [全54試行](measurements/burst447.csv)

CowTransactionInbox::serve_adaptive は、最初の要求を受けてから初期待ち時間内に2件目が届いたときだけ、直近の確定処理時間をグループ件数上限で割った値まで待機枠を延ばせる。期限の起点は最初の受信時刻のまま。呼び出し側の上限で打ち切り、満員なら即座に検証に移る。前のグループで競合した場合や開始前待機の累積数が変化した場合は、到着済みの要求だけを集める。既存の待機方式・競合判定・同期確定後の応答は維持した。

446節と同じ WSL ext4、CPU 2–5、release、初期版を保持して64キーを読み1キーを更新する256件。全埋め込み、待機制御と統計記録を全方式で有効にした。初期枠180 µs、長い枠1 ms、適応型180 µs〜1 msを全6順列で比較。この2値は比較用の設定。共有範囲では全員の読み取り範囲が同じで書き込みキーは異なる。データは各試行の中央値。

|並行数・範囲|待機枠|件/s（最小〜最大）|p50 / p99 ms|確定回数 / 満員回数|収集累計 ms|
|---|---|---:|---:|---:|---:|
|8 独立|初期|668（507–748）|9.81 / 29.29|41.5 / 15.5|9.59|
|8 独立|長い|838（787–936）|8.63 / 23.02|32 / 32|9.61|
|8 独立|適応|841（759–878）|8.98 / 22.19|32.5 / 31.5|8.51|
|4 独立|初期|441（122–495）|7.73 / 25.13|65 / 62.5|6.29|
|4 独立|長い|439（380–509）|7.78 / 31.97|64 / 64|6.35|
|4 独立|適応|449（295–485）|7.99 / 24.48|64 / 64|7.10|
|8 共有|初期|111（105–122）|70.17 / 100.20|256 / 0|0.49|
|8 共有|長い|109（37–113）|70.39 / 123.04|256 / 0|1.32|
|8 共有|適応|112（105–117）|69.84 / 104.02|256 / 0|0.44|

![処理量と応答時間](measurements/burst447.svg)

8並行の独立範囲では初期枠比で処理量が26%増え、p99が24%短縮した。長い枠と適応型はほぼ同等。4並行は既にほぼ満員で、共有範囲は開始前待機により直列化される。全試行で再試行ゼロ、応答列、初期版、再オープン後の値を照合した。完了を待って次を発行する負荷なので、まばらな到着や外部からの一定間隔の要求への効果は未確認。

Lean の burstBound は待機枠が初期枠以上で指定上限以下となり、ゼロ枠や2件目がない場合は延長されないことを示す。OSの起床時刻は対象外。既存の feedbackSerial は受理順が同じで各グループが検証済みなら最終状態が一致することを扱う。Aeneas再抽出は既存カーネルに限る。再現は tools/bench で release の contend を再構築し、taskset -c 2-5 python3 mvcc_burst.py "$bin" > measurements/burst447.csv を実行後、plot_mvcc_burst.py で集計する。

## 448. 予定到着時刻から測る、まばらな要求と一斉更新

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/b139267) · [全9,216要求の予定時刻からの遅れと応答時間](measurements/arrival448.csv)

447節の8並行・独立範囲・全埋め込みを使い、20 msごとに1件（50件/s）または8件（400件/s）を予定した。各試行256件、全6順列。WSL ext4、CPU 2–5、release。8ワーカーに予定時刻を事前割り当てし、処理が遅れても次の時刻をずらさず全件を実行した。前の要求が終わらない場合は同じワーカー内で待つ。無制限に要求を投入する負荷とは異なる。遅れは予定から実開始まで、応答時間は予定から確定応答まで。初期版、応答列、再開後の全キーと各試行の分位点を照合した。

|20 msごとの件数|待機枠|応答 p50 / p99 ms|試行別 p99 範囲 ms|開始遅れ p99 ms|確定回数|収集合計 ms|
|---|---|---:|---:|---:|---:|---:|
|1|180 µs|10.60 / 27.19|24.46–31.54|0.40|256|78.56|
|1|1 ms|11.50 / 31.78|23.40–985.75|0.44|254.5|289.46|
|1|適応|10.11 / 29.24|22.26–64.02|0.36|256|76.12|
|8|180 µs|11.82 / 31.40|28.59–40.95|11.40|49.5|11.29|
|8|1 ms|10.68 / 27.38|21.49–35.59|7.38|32|10.54|
|8|適応|10.14 / 24.59|17.44–31.53|4.59|33|10.56|

![予定時刻からの応答時間](measurements/arrival448.svg)

中央値。予定期間と完了時間の長い方を分母にした処理量は全方式でそれぞれ50、400件/s。全36試行で明示的再試行なし。予定期間を超えたのは1件・1 ms枠の1試行（51.2 ms超過）と8件・180 µs枠の1試行（4.2 ms超過）。前者の極端なp99の原因は判別できない。外れ値も集計に含めた。

8件一斉の適応型は180 µs枠比でp99が22%短縮した。一方、まばらな場合は収集時間を抑えてもp99が約8%長く、ばらつきも大きい。既定は変更しない。ライブラリ変更なし。Lean の burstBound は待機予算を扱い、実時間の分位点を保証しない。再現には447節の mvcc_burst.py のバイナリ引数の後に --scheduled を付け、出力を measurements/arrival448.csv に保存して plot_mvcc_arrivals.py を実行する。

## 449. 事前読み込みの量だけを変える5エンジン比較

[計測実装](https://github.com/YoshiakiNishimura/persist-collections/commit/8eb6aaa) · [全180試行・各2周](measurements/ram449.csv)

Claudeとの検討を踏まえ、400節の外部プログラム、ファイル順、常駐検査を共通化したまま、事前読み込みなし・先頭約10%・全量を比較。各試行のゲスト常駐ページが開始前にゼロであることを確認した。WSL2 ext4、CPU 3、メモリ上限256 MiB、swapなし。1 KiB値262,144行。90%を10%のキーに集中し、1周目の7/8で人気領域を連続から分散または逆に変更。6シード×2方向、各4096件×2周で、同一入力ハッシュと計1,474,560件の値を照合した。シードごとに準備量3方式の実行順を変えて全順列を試した。

![準備から終了までの総時間](measurements/ram449.svg)

|方式|事前読込なし ms|先頭約10% ms|全量 ms|全量時の総時間範囲 ms|検索時の読込 KiB/件 なし→先頭→全量|
|---|---:|---:|---:|---:|---:|
|persist-collections 密配置|1,782|1,075|398|275–1,060|4.94→2.77→0.82|
|LMDB random|1,274|719|948|738–3,671|3.62→1.93→2.04|
|redb|1,472|930|1,542|1,398–2,429|4.29→3.14→3.91|
|SQLite|1,246|651|950|776–1,329|3.79→2.97→2.41|
|RocksDB|1,470|879|607|478–1,329|5.87→4.55→1.22|

総時間は列挙、準備、常駐確認、起動、検索、検算、終了を含む12試行の中央値。作成と退避は除外。検索中の読込量は準備分を含まない。先頭はパス順の連結バイト列で32 OSページ幅に切り下げ、キー順とは限らない。ゲストの退避でホスト側のキャッシュ状態は保証できない。

密配置は事前読込なしでは最も遅く、全量では最も短かった。全量は準備に126 msを使ったが、事前読込なしに12組全てで勝った。検索部分の中央値は4,630→30,501件/s、1周目のp99中央値は807→384 µs。密配置の全量は約259 MiBで、約539 MiBを読むredbとは準備量も異なる。全量が常に得とはいえず、次は密配置の冷間アクセスで生じる読込量を切り分ける。

再現には400節と同じ環境で preload_order.cc と両エンジン用バイナリを再構築し、pressure.py の --orders を --coverage に替える。集計は python3 plot_coverage.py measurements/ram449.csv。今回は計測側のみの変更で、Lean・Aeneas の確認は既存モデルとカーネルに限る。

## 450. 葉レコードのページ跨ぎとコールド検索

[実装とLean証明](https://github.com/YoshiakiNishimura/persist-collections/commit/6f87743) · [48試行](measurements/ram450.csv)

ReadSession の get_binary_with_span で、検証済みの葉をデコードしたときの長さヘッダー込みのバイト範囲を観測できる。範囲はそのスナップショット内でのみ有効。全ページキャッシュの経路と葉に届く前の不一致では通知しない。検索値・キャッシュ統計の一致と、通知された長さがファイル内ヘッダーと一致することをテストした。

449節と同じ WSL ext4、CPU 3、256 MiB制限、swapなし、1 KiB値262,144件。両配置ともランダム指定のmmapと枝キャッシュ。葉の容量目標をOSページサイズに揃え、境界配置だけが収まる葉の跨ぎを避ける。6シード×人気領域の変化2方向で順序を交替し、全393,216検索で値と入力を照合した。配置と準備を変えた4条件の中央値を示す。

|準備 / 配置|総時間 ms（最小〜最大）|検索/秒|葉跨ぎ率|major fault 数|検索KiB/件|1周目 / 2周目 p99 µs|
|---|---:|---:|---:|---:|---:|---:|
|なし / 密|1,704（1,483〜1,972）|4,838|75.79%|10,215|4.99|919 / 796|
|なし / 境界|1,453（1,079〜2,071）|5,692|0%|7,228|3.53|1,739 / 1,234|
|全量 / 密|477（354〜920）|33,528|75.79%|1,532|0.75|403 / 325|
|全量 / 境界|1,043（728〜1,865）|10,830|0%|4,056.5|1.98|503 / 326|

![準備込み総時間とページフォールト](measurements/ram450.svg)

準備なしでは境界配置で major fault 数が29%減り、総時間の中央値が15%短縮した。ただし個別の勝ちは12組中7組で、p99は両周とも悪化した。ファイルが258.83から342.04 MiBに増え、全量準備時は密配置が12組中11組で速かった。既定の配置は変更しない。跨ぎ率は検索ごとに葉の先頭と末尾のページ番号を比較した実測値。fault 数はプロセスの検査区間全体で、葉以外も含む。配置でファイルサイズも変わるため、差の全てを跨ぎ自体には帰属できない。

Lean の leafSpanOnePage は leafContained と接続し、単位幅以下の正の長さの葉を境界配置した場合、先頭と末尾のページ番号が等しいことを示す。Rustの観測処理そのものは既存Aeneasカーネルの抽出範囲外。再現は449節の --coverage を --spans に替え、更新した release 版 cold で実行する。measurements/ram450.csv を plot_spans.py で集計した。

## 451. 追加できる余白に比率と総量の上限を設ける

[実装とLean証明](https://github.com/YoshiakiNishimura/persist-collections/commit/f864224) · [72試行](measurements/ram451.csv)

`with_leaf_padding_budget(unit, divisor, max_bytes)` を追加した。葉を書き込むごとに、長さヘッダーを含むレコード長を divisor で割って切り捨てた分だけ余白を許す。未使用分は同じページ書き込み処理内で次の葉に繰り越す。物理境界までの隙間を全て埋められる場合にだけ使い、使った余白の合計も max_bytes 以下に保つ。更新や再オープンをまたいで未使用分は繰り越さない。既存の密配置と境界配置は維持した。

450節と同じWSL ext4、CPU 3、256 MiB制限、ランダム指定のmmapと枝キャッシュ。実験では1 KiB値を262,144件格納し、unit はOSページ幅、余白は葉8バイトあたり1バイト、上限はメモリ制限の1/8（32 MiB）とした。比較用の値であり、既定値ではない。配置を巡回し、準備順を反転して6シード×2方向を測定。全589,824件で値と入力を照合した。

|準備 / 配置|容量 MiB|跨ぎ率|総時間 ms（最小〜最大）|検索/秒|major fault 数|1周目 / 2周目 p99 µs|
|---|---:|---:|---:|---:|---:|---:|
|なし / 密|258.83|75.69%|1,976（1,625–3,381）|4,165|10,139|1,506 / 829|
|なし / 制限|290.84|45.37%|1,775（1,389–2,938）|4,658|8,999|1,118 / 1,024|
|なし / 境界|342.04|0%|1,359（1,033–2,115）|6,066|7,219.5|643 / 356|
|全量 / 密|258.83|75.69%|485（347–923）|28,866|1,490.5|429 / 307|
|全量 / 制限|290.84|45.37%|987（698–7,834）|10,711|4,160|677 / 498|
|全量 / 境界|342.04|0%|955（684–2,026）|10,833|3,952.5|418 / 321|

![総時間とページフォールトの中央値](measurements/ram451.svg)

準備なしの制限方式は密配置より12組中8組で速く、総時間の中央値は10%短縮した。全量準備では12組とも密配置より遅い。制限対象は葉の余白だけで、絶対位置を格納する枝などのサイズ変化は含まれない。全量準備ではファイルが大きくなる影響もあり、跨ぎ率だけで採用を決められない。

Lean の paddingCreditBound と paddingCapped は任意の余白候補列で累計使用量が獲得分と総量上限の両方を超えないことを示す。Rustでゼロから最大値までの上限、非2冪の幅、旧版の維持、更新・圧縮後の再オープンを検査。既存Aeneas対象の再抽出と、新しい配置処理自体の抽出証明は範囲が異なる。後者は未実施。再現は450節の --spans を --gap-budget に替え、measurements/ram451.csv に保存し plot_spans.py --gap-budget で集計する。

検証中に固定長Redoの即時再オープンテストで一度 WouldBlock が出た。441節と同じく並列テストのプロセス生成による一時的なロック継承を疑い、固定長とエスケープ形式の両テストをそれぞれ専用プロセスで実行した。製品のロックは変更せず、再実行でライブラリ320件成功、5件無視。元の失敗原因は未確定。

## 452. 密配置のままページ境界を越えて先読みを依頼する

[実装とLean証明](https://github.com/YoshiakiNishimura/persist-collections/commit/d839942) · [72試行](measurements/ram452.csv)

Linux の ReadSession に `prefetch_key_prefixes(keys, bytes)` を追加。キャッシュ内の枝をたどり、最初に見つかった未保持レコードの先頭から指定バイト数までを Linux に依頼する。公開済み範囲の末尾で打ち切る。先にヘッダーを取りに行かないので、対象は枝の場合もあり、葉の正確な長さとは限らない。従来の prefetch_keys は引き続き最初のOSページの末尾まで。どちらも通常の検索経路で結果を検証する。

451節と同じ WSL ext4、CPU 3、256 MiB制限、1 KiB値262,144件。全方式で同じ密配置ファイル（258.83 MiB）を使い、枝キャッシュとランダム指定のmmapで検索した。次の8キーが既知の条件で、8件ごとに先読みなし、先頭ページのみ、レコード先頭からOSページ幅（4 KiB）を比較。依頼時間を8件中の最初の検索に含めた。6シード×2方向、計589,824件の検索値と入力を照合。各方式で葉跨ぎ率は同じで中央値75.42%。1試行8,192件に対し両先読み方式の受理数中央値は8,192件。受理は読み込み完了を意味しない。

|事前準備 / 先読み|総時間 ms（最小〜最大）|検索/秒|major fault 数|検索KiB/件|1周目 / 2周目 p99 µs|
|---|---:|---:|---:|---:|---:|
|なし / なし|1,942（1,725–2,326）|4,243|10,155|4.96|1,022 / 817|
|なし / 先頭のみ|1,566（1,076–2,162）|5,273|7,136|4.96|745 / 933|
|なし / 境界越え|1,445（909–1,789）|5,719|5,285.5|5.40|1,358 / 596|
|全量 / なし|450（353–533）|26,428|1,559.5|0.76|436 / 414|
|全量 / 先頭のみ|393（330–907）|32,118|699.5|0.75|440 / 378|
|全量 / 境界越え|325（248–879）|44,953|221|0.88|334 / 303|

![密配置での総時間とページフォールト](measurements/ram452.svg)

境界越えは先読みなしより準備なしで12組中12組、全量準備で12組中11組速く、準備・検算込み総時間の中央値がそれぞれ26%、28%短縮した。一方、準備なしの1周目のp99は33%増えた。未整列の4 KiBは2ページに及び、検索中の読込量も増えた。単発の検索や全状況での改善を示すものではなく、既定は維持する。

Lean の prefixWithin と prefixCovers は依頼区間の上限と、完全なレコードが指定幅に収まる場合の包含を示す。prefixReads は同一スナップショットの読み取りと正しいキャッシュを仮定して結果列の一致を示す。カーネルの実I/O量・待ち時間は保証しない。Aeneas再抽出は既存の証明対象のみ。再現は450節と同様に更新した cold を使用し、pressure.py と plot_spans.py に --span-hints を指定、出力先は measurements/ram452.csv とする。

## 453. 先読み区間の重複排除とページ予算

[実装とLean証明](https://github.com/YoshiakiNishimura/persist-collections/commit/db4c603) · [72試行](measurements/ram453.csv)

Linux の ReadSession に prefetch_bounded_prefixes と get_binary_batch_with_prefix を追加。未保持レコードごとの先読み範囲をOSページ単位に広げ、重複・隣接する範囲を結合する。低い位置から予算内に入るページを採用し、公開済み範囲の末尾で打ち切る。端数ページも1枚分と数える。指定する unit はOSページサイズ。バッチでは BinaryBatch の Direct、Ahead、Adaptive を引き続き選べる。先読みの予算は1窓ごと。冒頭は2窓が連続して発行され得る。OSが実際に読む量や未完了分の総量は制限しない。

452節と同じ WSL ext4、CPU 3、メモリ上限256 MiB、密配置258.83 MiB。8件ずつの手動先読みで、各レコード先頭からOSページ幅の4 KiBを指定。結合なし、結合して16ページまで、結合して8ページまでの3通りを巡回した。16枚は8件が全て境界を跨いでも収まる。全589,824件の値と入力を照合。下表は各12試行の中央値。受理数は1試行8,192件に対するLinuxの先読み依頼の成功回数で、ページ数とは異なる。

|準備 / 先読み|総時間 ms（最小〜最大）|検索/秒|受理数|検索KiB/件|1周目 / 2周目 p99 µs|
|---|---:|---:|---:|---:|---:|
|なし / 結合なし|1,168（901–2,249）|7,088|8,192|5.39|1,421 / 439|
|なし / 16枚|965（821–2,964）|8,576|7,800|5.39|645 / 413|
|なし / 8枚|1,423（1,117–1,879）|5,858|4,054.5|5.27|1,301 / 559|
|全量 / 結合なし|315（261–1,182）|57,790|8,192|0.87|291 / 188|
|全量 / 16枚|397（236–890）|49,594|7,800|0.89|376 / 199|
|全量 / 8枚|351（276–510）|50,797|4,054.5|0.89|310 / 213|

![準備込み総時間とページフォールト](measurements/ram453.svg)

準備なしの16枚は結合なしに12組中8組で勝ち、総時間の中央値が17%短縮。全量準備では4組だけで、中央値は26%増えた。8枚に絞ると依頼回数は半減するが、準備なしの検索読込量は2%しか減らない。読み込み順も変わるため、改善の全てを重複排除に帰属できない。既定動作は維持した。

Lean の mergeHintCover は1回の結合でページ集合が変わらないこと、cappedHintsExact と cappedHintsBound は結合済み区間から予算分の先頭ページだけを採用し、元が非重複なら結果も非重複であることを示す。Rustで重複区間、境界、最大幅、旧版、欠損キーと重複キーを検査した。ソートを含むRustループ全体はAeneas再抽出の範囲外。再現は452節の --span-hints を --merged に替え、measurements/ram453.csv に保存する。

## 454. 集中先が移るときのバッチ先読み

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/0519c2e) · [生データ](measurements/ram454.csv) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_batch_trace.py)

Linux の `ReadSession::plan_key_prefixes` は、現在キャッシュにある経路から、先読みを依頼する前に重複を除いたページ数と区間数を返す。未読の枝ではその枝までが対象になる。`issue_if` で最小ページ数を満たす計画だけ一度発行する。Claude と検討した窓間の重複排除を試した。既定動作は維持。

WSL ext4、CPU 3、release、256 MiB 制限、swap なし。密配置 258.83 MiB、262144 件、値 1 KiB、random mmap。§453 と同じ準備で pressure.py に 256 4096 3 --batch-trace と順次読込ヘルパーを指定。各試行は 32 件 × 128 バッチ × 2 周。90% をキーの 10% に集中させ、初周の 7/8 で集中域を変更。6 シード × 2 方向で方式の順を回転し、準備条件間で反転。120 試行で 983040 件を照合。各組で入力ハッシュ一致、開始前の対象ファイル常駐と OOM kill はゼロ。ホストのキャッシュ状態は未制御。

![準備込み総時間の中央値](measurements/ram454.svg)

実測。各欄は 12 試行の中央値。総時間は準備・起動・照合・終了込みで括弧内は最小〜最大。検索速度は検索区間のみ。p99 は各周の 32 件単位の遅延。

|準備|方式|総 ms|件/秒|p99 ms 初周 / 次周|
|---|---|---:|---:|---:|
|なし|direct|1802 (1572–3024)|4572|30.46 / 24.58|
|なし|ahead|1310 (1077–2173)|6310|26.23 / 19.07|
|なし|merged|1128 (871–1961)|7342|27.87 / 10.04|
|なし|adaptive|1106 (932–2126)|7526|19.15 / 15.57|
|なし|planned|1160 (857–1711)|7262|25.16 / 11.52|
|全順読|direct|479 (340–911)|30499|3.04 / 3.14|
|全順読|ahead|371 (258–465)|40704|5.29 / 2.02|
|全順読|merged|304 (247–715)|76315|1.91 / 0.92|
|全順読|adaptive|331 (238–690)|59293|3.88 / 1.71|
|全順読|planned|290 (214–968)|66205|4.39 / 1.47|

direct は依頼なし、ahead は先頭ページ、merged は境界をまたぐ 4096 B の接頭部を 8 件ごとに統合、adaptive は同じ統合を時間で選ぶ。planned は 32 件まとめて上限 64 ページ、2 ページ以上で依頼。計画 15184 ページ、依頼 7060.5 区間が試行中央値。全依頼が受理されたが実際の読み込み完了は未確認。CSV 末尾のページ数・発行数・受理数は planned のみ計測し、他の方式はゼロで埋めた。これらと advised_batches、wall_ns は 2 周共通。

planned が merged より総時間で速かったのは準備なしで 5/12、全順読で 8/12。全順読でも検索単体の速度と p99 は悪化しており、一律の切替は見送る。Lean の plannedHintsBound と plannedReads は区間の重複排除と同じ版の読み取りを前提に、閾値適用後の予算・重複なし・結果保存を示す。既存 Aeneas カーネルの再抽出は一致。新しい Rust アダプター自体や OS の先読み効果は証明対象外。

## 455. 次の32件が既知の場合の先読み

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/b9cb5d0) · [生データ](measurements/ram455.csv) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_batch_trace.py)（--pipeline）

Claude と検討し、既に次の8件を先読みする merged に加え、32件をまとめる planned の発行を1バッチ前に移した pipeline を比較した。各周の先頭だけ現在と次の両方を計画し、次周には先回りしない。入力を事前に持つベンチ専用。実際の要求待ち時間を含まない。§454 の --batch-trace を --pipeline-trace に替え、別シードで同じ WSL ext4、CPU 3、256 MiB 制限、258.83 MiB 密配置。各準備条件で6シード×集中域の移動2方向、方式を巡回。全72試行、589824件を照合し、組ごとの入力ハッシュ一致、開始前の常駐と OOM kill ゼロを確認。

![準備込みの総時間](measurements/ram455.svg)

実測中央値。総時間は準備・起動・照合・終了を含み括弧内は最小〜最大。速度は検索区間のみ、p99 は各周128バッチの32件単位。

|準備|方式|総 ms|件/秒|p99 ms 初周 / 次周|
|---|---|---:|---:|---:|
|なし|merged|1077 (818–2553)|7713|26.49 / 8.30|
|なし|planned|990 (732–1598)|8378|19.38 / 7.96|
|なし|pipeline|1080 (746–1751)|7728|21.95 / 12.49|
|全順読|merged|260 (178–653)|63121|3.58 / 1.37|
|全順読|planned|208 (165–503)|91313|2.31 / 0.98|
|全順読|pipeline|213 (159–887)|96741|2.56 / 1.59|

先回りで準備なしの総時間中央値は planned より約9%長くなった。計画時に未読の枝があるため、依頼したページ数も中央値15165.5から15076に変わっており、発行時刻だけの効果とは断定できない。全順読でも両周で p99 が悪化した。既定には採用しない。

Lean の lookaheadOnce は先頭計画と後続計画の列が末尾の空依頼を除き元の列と一致すること、lookaheadBudget は2計画分のページ数上限、lookaheadReads は同一版を返す読み出しで結果順序が保たれることを示す。OS 内の未完了 I/O 量や異なる時点での計画内容の一致は保証しない。Rust テストと既存 Aeneas カーネル再抽出の一致を確認。ベンチ自体は抽出対象外。

## 456. 5エンジンで32件の読み出し順序を比較する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/d856d65) · [全98試行](measurements/ram456.csv) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_five_sort.py)

Claude と検討し、全エンジンに同じ32件を渡して、入力順とキー順を比較した。キー順では元の位置も保持し、重複を省かずに元の位置へ戻す時間も含めた。RocksDB はどちらも MultiGet。PC はページ境界付き、位置指定読み取り、8件先読みの有無と適応型を比較。単一の読み手、静止データ、WSL ext4、CPU 3、各プロセスのメモリ上限256 MiB、swap 無効。release と C++ -O3、pressure.py の引数は 256 4096 3 --five-sort 32 8 16。

値は1 KiB × 262144件。一様乱数で各周4096件、初周の種は固定し次周は試行別。7巡で方式順を回し、入力順とキー順を交互に先行させた。全802816件を入力位置ごとに照合。各試行開始時の対象ファイル常駐と OOM kill はゼロ。ホスト側のキャッシュは未制御。RocksDB は通常オープンを繰り返し、ディレクトリ総量は274518199から274850367 Bへ増えた。初期化・オープン・値の照合は検索時間外。

![2周合算の検索速度](measurements/ram456.svg)

実測。件/秒は2周合算の中央値、括弧は最小〜最大。p99 は初周128バッチ中の32件単位の遅延を7巡で中央値にした。勝数は同じ巡の入力順よりキー順が速かった回数。

|方式|入力順 件/秒|キー順 件/秒|p99 ms 入力順 / キー順|勝数|
|---|---:|---:|---:|---:|
|SQLite|9090 (6571–9568)|8785 (7377–9009)|8.23 / 8.46|2/7|
|redb|7764 (5836–8298)|7715 (6947–7905)|11.68 / 9.10|4/7|
|RocksDB|8201 (7219–8731)|8299 (7040–8394)|5.60 / 5.72|3/7|
|LMDB random|8777 (7366–9410)|8534 (7253–8941)|7.32 / 8.64|0/7|
|PC direct|9453 (7241–10018)|9058 (7742–9299)|7.68 / 9.23|2/7|
|PC ahead|14514 (11949–15590)|14077 (8648–14652)|6.21 / 8.13|3/7|
|PC adaptive|13815 (11371–14135)|13155 (11844–14424)|7.59 / 8.53|2/7|

入力順の PC ahead は direct 比で約54%高速。両者のプロセス読み取り量中央値は31.2 MiBで同じ。I/O 待ちの重なりが寄与した可能性はあるが待ち時間の内訳は未測定。32件の整列は一貫した改善を示さず既定には採用しない。§454 の集中負荷や実アプリの複合検索にこの順位を外挿できない。

Lean の batchScatter は位置の逆写像と同じ版の値を仮定し、重複を含む全入力位置の値の一致を示す。Rust の重複キー・空入力テストと関連テスト、既存 Aeneas カーネルの再抽出一致を確認。Rust と C++ の整列実装自体は未抽出。

## 457. 複合属性の一致とタグ2個の積・和から件数と新着32件を取得

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/6b93275) · [全試行](measurements/facet457.csv) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_facets.py)

Claude と検討し、合成データ32768件に属性ペア2個とタグ3個を割り当て、重複を除いた同一の複合索引を構築。属性2つが同じペアに一致し、指定タグの両方（all）またはいずれか（any）を持つ ID を抽出する。時刻は4件ごとに同じ値。時刻降順、同時刻は ID 降順。実アプリのコード・データは使っていない。

WSL ext4 の一時領域、CPU 3、release の facet_pairs。単一スレッドで静止データを読み、初回64問を除外。8巡で順番を回し、各巡各条件32問を4方式に同じ順序で渡した。初回を含む576問で正確な件数と先頭32件の順序・内容が一致。索引構築と文の準備は計測外。メモリ制限なし、キャッシュ容量は統一していない。

![複合検索の処理量](measurements/facet457.svg)

実測。問/秒は256問の合計時間から計算し、括弧は巡別の最小〜最大。遅延は各問の分布。

|条件|方式|問/秒|p50 / p99 µs|
|---|---|---:|---:|
|all|SQLite INTERSECT|4328 (3123–5573)|205.0 / 571.9|
|all|PC 連結・再整列|8444 (6770–9951)|92.4 / 292.0|
|all|PC マージ|9384 (6998–10603)|80.4 / 268.2|
|all|PC 片側逐次|11870 (7838–15595)|62.7 / 351.8|
|any|SQLite UNION|3228 (2314–3844)|289.5 / 781.3|
|any|PC 連結・再整列|8504 (5716–9603)|88.2 / 377.8|
|any|PC マージ|9335 (6493–11583)|77.8 / 310.0|
|any|PC 片側逐次|12232 (9756–14005)|62.8 / 227.8|

左側を保持し、右側を visit で順次処理し、出力は32件に抑えた。両側を展開するマージ比で処理量は all 約26%、any 約31%向上。ただし all の p99 は悪化した。SQLite は全一致行を Rust で受け取ってから切り詰めるため、DB 内で件数計算と上限適用を行う方式との比較が別途必要。この実験は検索核だけで、登録速度や画面全体の速度を示さない。

Lean の Postings.combineExact と prefixExact は、厳密な順位列から2条件で抽出した列のマージが積・和の述語と一致し、件数と任意長の先頭が保存されることを証明。実装の補数キー変換、索引構築と逐次処理の抽出は対象外。Rust で6順位の全部分集合対×2条件（8192通り）と32件超の打ち切りを検査。関連テストと既存 Aeneas カーネルの再抽出一致も確認した。

## 458. DB 内で件数と上限を指定した場合と、順位だけを保持した場合

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/207bc93) · [全試行](measurements/facet458.csv) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_facets.py)（--bounded）

§457 と同じ合成データ32768件、WSL ext4、CPU 3、メモリ制限なし。release の facet_pairs に PC_FACET_LIMIT=1 を指定。初回64問を除き、各条件32問 × 8巡。問題ごとに4方式を実行し巡ごとに先頭を変更した。初回を含む576問で総件数と先頭32件の時刻・ID・順序が一致。比較対象の変更と環境差があるので改善率は今回の同じ巡のデータから算出する。

Claude と検討し、SQLite から全一致行を受け取る方式に加え、集合演算の結果に COUNT と ORDER BY … LIMIT 32 を別々に適用した。更新のない DB で2文を実行する。PC の compact は両側の範囲を visit で読み、左側は順位だけを格納し、右側を逐次処理する。limit と compact は同じタグの繰り返しを1条件にまとめる。実アプリの検索や画像転送は含まない。

![ウォーム時の検索処理量](measurements/facet458.svg)

|条件|方式|問/秒（巡別の最小〜最大）|p50 / p99 µs|
|---|---|---:|---:|
|AND|SQLite 全一致行取得|5484 (4713–6318)|155.3 / 428.3|
|AND|SQLite 件数＋上限|5005 (4171–5720)|172.7 / 487.1|
|AND|PC 片側逐次|14114 (13160–15387)|56.9 / 163.8|
|AND|PC compact|21800 (17325–25250)|38.0 / 110.4|
|OR|SQLite 全一致行取得|3930 (3384–4306)|214.3 / 522.5|
|OR|SQLite 件数＋上限|4039 (3422–4510)|218.8 / 567.2|
|OR|PC 片側逐次|13907 (12739–15383)|58.7 / 171.3|
|OR|PC compact|22542 (20511–27235)|37.9 / 105.6|

処理量は各条件256問の計測時間合計から算出。compact は片側逐次より AND 54%、OR 62% 向上。順位の格納方法と同一タグの短絡を合わせた効果で、個別の寄与は未分離。SQLite の2方式のうち速い方に対し AND 3.98倍、OR 5.58倍。事前構築した複合索引での結果で、登録時の索引維持費用は含まない。

Lean の sameTag で同一列に対する積・和の冪等性、finishPrefix で残りの件数と未充足分だけの追加が全列を結合して先頭を取る結果に一致することを確認した。Rust の全部分集合対テスト、関連テスト、既存 Aeneas カーネル再抽出の一致を確認。新しい Rust ベンチ本体は未抽出。

## 459. 合成レコードの単件同期登録と直後の読み戻し

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/b957621) · [時間](measurements/register459.csv) · [別走行のシステムコール](measurements/syscalls459.csv) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_registration.py)

Claude と相談し、1 KiB 本体、要求 ID の逆引き、2属性ペア × 3タグの索引を8組のキー・値にした。§458 の検索専用索引とは異なる数値キーの登録実験。SQLite は単一表の主キーと IMMEDIATE トランザクション、WAL、synchronous=FULL。PC は本体と要求の不在を確認し、同じ世代への publish で8組を一括確定する。索引キーは未登録の本体 ID を含む。各確定後に本体を読み、6巡すべてで既存要求と衝突する新規 ID の拒否と通常の再オープン後の全1152組一致を確認した。強制終了試験は含まない。

WSL ext4、CPU 3、release の facet_write。単一書き手。毎巡新規 DB に144件、先行エンジンを巡ごとに交替。最初の16件を除く各768件の確定時間だけで速度を計算した。生成・複製、読み戻し、終了時のチェックポイントは計測外。括弧は巡別の最小〜最大。

![同期登録速度](measurements/register459.svg)

|方式|登録件/秒|登録 p50 / p99 ms|直後の本体取得 p50 µs|
|---|---:|---:|---:|
|SQLite WAL FULL|626 (548–690)|1.45 / 3.70|11.99|
|PC COW|309 (278–363)|2.89 / 8.91|50.84|

別走行で strace -qq -yy -s 1 -T -e trace=fsync,fdatasync,pwrite64,write,writev,pwritev を使用。初期化・競合試験・終了・再オープンも含む各864件。PC はページ864回と既存アンカー858回の fsync を観測し、SQLite の WAL は882回。ページへの write は42288回、約11.27 MB。WAL への pwrite64 は8130回、約16.74 MB。PC はページへの総バイト数が小さくても呼び出しと同期が多い。これはシステムコール上の量で SSD 書込量ではない。時間差のうち同期が占める割合は未分離。次は同じ8組を1つの原子的なログフレームに入れて比較する。

Lean の registrationKeys で32ビット ID と256バケットの条件下で各キー領域の分離、索引キーの単射性、符号付き64ビット上限内を確認。関連 Rust テストと既存 Aeneas カーネル再抽出は成功。ベンチ自体の抽出や SQL 実装の検証は含まない。

## 460. 登録1件を1つの Redo フレームで確定する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/3959736) · [全試行](measurements/register460.csv) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_redo_register.py)

Claude と検討し、§459 の8組を RedoTree の put_atomic で1つのフレームに収めた。ログのロックを保持する単一書き手が本体 ID と要求 ID の両方を先に検査する。put_group は途中まで復旧し得るため使用しない。各件で同期確定してから本体を再取得する。

WSL ext4、CPU 3、release の facet_write、PC_REGISTER_REDO=1。3方式の実行順を6通りに変え、毎巡空の DB に144件。今回は初期費用も含め各864件。登録速度は登録処理の合計時間から算出し、生成・読み戻し・再オープンは除く。CP 込みは各巡末の SQLite WAL TRUNCATE と Redo の checkpoint を各1回加算する。COW は追加処理なし。CSV の checkpoint_ns は同じ巡・方式で共通。CP は毎回 SQLite が先で、順番の影響は分離できない。

![同期登録とチェックポイント込みの速度](measurements/register460.svg)

|方式|登録件/秒|CP 込み件/秒（巡別最小〜最大）|登録 p50 / p99 ms|CP 平均 ms/巡|直後の本体取得 p50 µs|
|---|---:|---:|---:|---:|---:|
|PC COW|345|345 (306–390)|2.565 / 8.309|—|48.68|
|SQLite WAL FULL|691|679 (574–787)|1.289 / 4.069|3.725|12.23|
|PC Redo|764|730 (642–835)|1.145 / 3.676|8.651|0.57|

CP 込みで Redo は COW の2.12倍、SQLite より約7.5%速く6巡中5巡で上回った。SQLite と区間が重なり、長期運用での優位は未確認。Redo は全登録がメモリ上の未反映分に残るため、直後の取得は特に有利。既存データを持つ木への繰り返し反映は別途測る。

全方式で要求 ID 重複を拒否し、再オープン後の1152組を照合。別テストでログ再生後と CP 後に本体または要求だけの重複も拒否し、部分登録がないことを確認した。Lean の registrationMarker は後続索引が要求キーと別で完全フレームが正しく復号できるとき、短い接頭部なら元の要求値、完全なら新しい要求値になることを atomicFrameCut から導く。関連 Rust テストと既存 Aeneas カーネル再抽出は成功。計測コード自体は未抽出。電源断や複数プロセス書き込みは本試験の対象外。

## 461. 反映済みの木を育てながら登録と参照を繰り返す

[計測実装](https://github.com/YoshiakiNishimura/persist-collections/commit/7e8318e) · [全4試行](measurements/cycles461.csv.gz) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_cycles.py)

Claude と検討し、§460 の単件同期登録を144件ずつ6回繰り返した。WSL ext4、CPU 3、release の facet_write に PC_REGISTER_CYCLES=1。各回の末尾で PC Redo は checkpoint、SQLite WAL FULL は自動反映を無効にして TRUNCATE。その後、最初の144件、直近144件、存在しない144キーを交互に照合。初回は最初と直近が同じ。処理順を試行と反映回ごとに反転。全864件の登録後に再オープンし、各方式6912組の完全一致を確認した。単一書き手で、読み取りと更新は同時実行していない。

![反映後の中央値](measurements/cycles461.svg)

|方式|反映込み登録件/秒（試行別最小〜最大）|反映 p50 ms|最初の144件 p50 / p99 µs|直近 p50 / p99 µs|不在 p50 / p99 µs|
|---|---:|---:|---:|---:|---:|
|SQLite|671 (635–718)|2.32|1.63 / 11.41|1.48 / 8.06|1.16 / 5.43|
|PC Redo キャッシュ無効|778 (715–850)|5.49|14.24 / 53.66|14.22 / 40.41|14.09 / 38.28|

登録速度は登録と反映の合計時間から算出し照合・取得は除外。SQLite のページキャッシュは有効で PC のページキャッシュは無効。反映後の取得差を切り分けるため次節で同じ名目予算を与えた。

## 462. ページキャッシュを有効にした反映後の読み取り

[全6試行](measurements/cycles462.csv.gz) · [各世代のキャッシュ統計](measurements/cache462.csv) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_cycles.py)

§461 に PC_COMPARE_CACHE=1 を追加。Claude と検討し、同じ試行中に3方式を実行した。各反映回で全6通りの順序を試行間で入れ替えた。SQLite は cache_size=-2000、4096 B ページ。PC は重複検査と参照の両方で CachePolicy::All を2000 KiB、最大500ページに設定。PC は符号化サイズで課金し、SQLite は目標値なので実メモリ使用量が同一とは限らない。OS キャッシュは未制限。各方式5184登録、各種5184参照を実測。

![反映後のキャッシュ比較](measurements/cycles462.svg)

|方式|反映込み登録件/秒（試行別最小〜最大）|反映 p50 ms|最初の144件 p50 / p99 µs|直近 p50 / p99 µs|不在 p50 / p99 µs|
|---|---:|---:|---:|---:|---:|
|SQLite|560 (499–627)|3.12|1.72 / 16.80|1.62 / 10.14|1.21 / 7.86|
|PC Redo 無効|656 (574–727)|6.00|14.60 / 57.91|14.55 / 48.00|14.34 / 44.75|
|PC Redo 全ページ対象|666 (575–764)|6.12|0.26 / 28.88|0.25 / 24.56|0.13 / 0.96|

最初の144件の中央値はキャッシュ有効時に SQLite を下回ったが、p99 は依然として長い。各反映後の計測終了時は11〜23ページ、追い出しゼロ。世代ごとに10〜22回のページミスが残る。データ全体がメモリを超える条件や長期運用には外挿できない。

Lean の cycleReads は反映スケジュールが変わっても、現在の版と整合するキャッシュと読み出しを使えば、未存在を含む参照列が逐次履歴と一致することを示す。世代切り替え実装そのものは未抽出。関連 Rust テスト、重複拒否テスト、既存 Aeneas カーネル再抽出の一致も確認した。

## 463. 前回の成功キーを再参照して反映直後の待ち時間を減らす

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/ef6588a) · [6試行の全記録](measurements/cycles463.csv.gz) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_warm_cycles.py)

§462 の無効枠を同じキャッシュ予算の先読み枠に変更。Claude と検討し、直前の回で取得に成功したキーだけを記録し、新しい版の公開後に最大288件再参照した。履歴がない初回も集計。重複分も予算に含める。PC_REGISTER_CYCLES=1 PC_COMPARE_CACHE=1 PC_WARM_KEYS=288、WSL ext4、CPU 3、release。各方式6試行 × 6回、1回144登録と432参照。取得順を方式間で交替し、全件の参照結果と再起動後の内容を照合。先読みはベンチ内の選択肢で、ライブラリの既定は維持。

![チェックポイント後の取得 p99](measurements/cycles463.svg)

|方式|初期キー p50 / p99 µs|直近キー p50 / p99 µs|不在 p50 / p99 µs|準備込み432参照 平均 ms（試行別最小〜最大）|
|---|---:|---:|---:|---:|
|SQLite|1.40 / 14.91|1.33 / 4.68|1.00 / 3.34|0.692 (0.608–0.823)|
|PC 通常|0.19 / 32.49|0.17 / 21.58|0.11 / 0.41|0.452 (0.383–0.542)|
|PC 履歴先読み|0.23 / 6.41|0.17 / 21.33|0.11 / 0.46|0.718 (0.580–0.910)|

初期キーの p99 は約80%短縮。新しいキーは履歴にないため直近の p99 はほぼ変わらない。先読み自体は平均0.438 ms。履歴記録は取得時間に含めた。準備を含む合計は通常より約59%長くなる。各参照の p99 は準備中の到着待ちを含まない。登録と反映、先読みの合計では SQLite 556、PC 通常636、PC 履歴先読み635件/秒。初期キーを必ず繰り返す局所性の強い試験で、一般的な改善とは判断しない。

Lean の observedWarmup で、先読み対象が渡された履歴に含まれ要求数が上限以内であること、同一版の読み出しと正しいキャッシュを仮定すると先読み後の結果列が一致することを証明。ページ数・時間の上限や履歴を収集する Rust 自体は未証明。関連 Rust テストと既存 Aeneas カーネル再抽出の一致も確認した。

## 464. 反映直後に読み込むキーを履歴と確定済み登録から選ぶ

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/66c2ee8) · [全記録](measurements/cycles464.csv.gz) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_warm_cycles.py)（--sparse）

Claude と検討し、前回取得に成功したキーに今回登録が成功した本体キーを加えた。昇順で重複を除いた m 件から n = min(32, m) 件を取り、位置は 0 ≤ i < n について ⌊i m / n⌋。初回も登録済みキーがある。§463 の設定で PC_SAMPLE_WRITES=1、PC_WARM_KEYS=32 に変更した。32 はこの実験の要求数上限。ページ数や I/O 量は別。WSL ext4、CPU 3、release、各方式6試行 × 6回。先読みは各回の登録144件の反映後、432参照の前に実行する。

![取得 p99](measurements/cycles464.svg)

|方式|初期キー p50 / p99 µs|直近 p50 / p99 µs|不在 p50 / p99 µs|準備込み432参照 平均 ms（試行別最小〜最大）|
|---|---:|---:|---:|---:|
|SQLite|1.410 / 11.714|1.343 / 5.714|1.000 / 3.240|0.679 (0.592–0.848)|
|PC 通常|0.151 / 31.588|0.148 / 21.910|0.108 / 0.437|0.440 (0.393–0.525)|
|PC 32件先読み|0.229 / 0.899|0.217 / 0.840|0.106 / 0.273|0.695 (0.593–0.875)|

先読み自体は平均0.600 ms。初期と直近の p99 は1 µs 未満に下がったが、準備込みでは通常より約58%長い。個別の p99 は先読み中に到着した要求の待ち時間を含まない。登録・反映・準備の合計で SQLite 625、PC 通常740、PC 先読み741件/秒。既知の連番キーを再訪する合成負荷であり、既定には採用しない。

Lean の sparseIndex と sparseBound で自然数の選択位置が範囲内で、上限を超えず候補外のキーを選ばないことを証明。先読み後の結果保存には§463と同じ版の整合条件が必要。Rust 計測コードは未抽出。全件照合、関連 Rust テスト、既存 Aeneas カーネル再抽出の一致を確認した。

## 465. 反映後も不変な本体だけを保持する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/1d00e53) · [全試行](measurements/cycles465.csv.gz) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_warm_cycles.py)（--retained）

Claude と検討し、追加専用の単一書き手をベンチ内で包んだ。新規本体は登録成功後にだけ保持する。ヒットしなければ現行版を読み、取得できた本体だけを格納する。負の結果は保持しない。登録または反映のエラー時は重複拒否も含めて全破棄し再オープンまで停止する。更新・削除や外部書き手には適用できない。

§462 の設定に PC_RETAIN_KIB=500 を追加。WSL ext4、CPU 3、release。PC 通常は全2000 KiBをページに、保持方式は1500 KiBをページに、残りを1 KiB本体500件の FIFO に割り振る。管理情報や一時複製のメモリは別。各方式6試行 × 6回 × 144登録、毎回反映し432参照。計測は登録・反映と読み取りを分離し、先読みは行わない。方式順を交替し、参照値と再オープン後の全6912組を検査した。

![反映後の取得 p99](measurements/cycles465.svg)

|方式|反映込み登録件/秒|初期キー p50 / p99 µs|直近 p50 / p99 µs|不在 p50 / p99 µs|432参照 平均 ms（試行別最小〜最大）|
|---|---:|---:|---:|---:|---:|
|SQLite|627|1.416 / 13.761|1.341 / 6.999|1.002 / 5.219|0.738 (0.626–0.938)|
|PC 通常|727|0.202 / 36.340|0.197 / 29.922|0.110 / 0.528|0.533 (0.440–0.599)|
|PC 本体保持|727|0.243 / 16.711|0.210 / 0.819|0.130 / 1.036|0.197 (0.174–0.220)|

通常比で432参照の合計は約63%短縮。直近の登録は保持枠に収まる一方、初期キーの p99 は SQLite より長い。中央値は PC 通常が3種類とも短く、不在の p99 も保持によって悪化。固定長本体を繰り返し参照する合成試験であり実サービスの値分布は未検証。

Lean の retainedInsert と retainedCheckpoint はキーがすべて新規で、キャッシュが以前の版の存在する値に限られるとき、追加と反映後に同じ値を返すことを証明する。Rust では小容量での追い出し、登録前の不在、反映、重複拒否後の停止と再オープンを検査。関連テストと既存 Aeneas カーネルの再抽出一致を確認。新しいベンチのラッパーは未抽出。

## 466. 追い出し時に複数回参照された本体を残す

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/4c406c7) · [全記録](measurements/cycles466.csv.gz) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_warm_cycles.py)（--clock）

Claude と検討し、§465 の本体保持に second chance を追加した。挿入時のカウンターは0。実際の読み取りヒット時だけ最大2まで加算し、追い出し時に2なら0に戻して末尾に送る。ほかは先頭から破棄する。全件が2でも一周後の先頭は0なので、満杯時の検査上限は枠数＋1。キー探索には BTreeMap を使う。

PC_REGISTER_CYCLES=1 PC_COMPARE_CACHE=1 PC_RETAIN_KIB=500 PC_SECOND_CHANCE=1。WSL ext4、CPU 3、release の facet_write。PC 2方式とも1500 KiBのページ予算と本体500件を使用。SQLite は2000 KiB目標。各方式6試行 × 6回、毎回144件を同期登録・反映後、初期と直近の各144件、不在144件を参照。実行順を交替し、各参照と再オープン時の全件一致を確認。

![反映後の取得 p99](measurements/cycles466.svg)

|方式|反映込み登録件/秒|初期 p50 / p99 µs|直近 p50 / p99 µs|不在 p50 / p99 µs|432参照 平均 ms（試行別最小〜最大）|
|---|---:|---:|---:|---:|---:|
|SQLite|729|1.356 / 11.288|1.290 / 5.723|0.977 / 4.335|0.689 (0.590–0.884)|
|PC FIFO|862|0.255 / 17.409|0.209 / 0.818|0.127 / 0.695|0.199 (0.171–0.230)|
|PC second chance|857|0.217 / 0.996|0.205 / 0.837|0.127 / 0.696|0.160 (0.141–0.182)|

FIFO 比で432参照の合計は約20%短縮。直近の p99 と登録速度に改善は見られない。初回に初期キーと直近キーが重なり、その後も同じ初期キーを参照するため、2回ヒットで保護する方式に有利。アクセス先が移る場合への外挿はできない。

Lean の clockBound は最初の列で保護される連続要素数に1を足した検査数の上限、clockRead は正しいキャッシュから任意のキーを取り除いても参照結果が変わらないことを示す。Rust の回転ループ自体の抽出は未実施。満杯で全件を一周する場合、1回と2回のヒット、反映後の取得を Rust で検査し、関連テストと既存 Aeneas カーネル再抽出の一致も確認した。

## 467. 古いキーを固定しない場合の追い出し比較

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/7f4b4e8) · [全試行](measurements/cycles467.csv.gz) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_history_trace.py)

Claude と検討し、§466 に PC_SHIFT_HISTORY=1 を追加。WSL ext4、CPU 3、release、単一書き手。最初の144件への参照を、毎回72件ずつ前進する幅144の範囲、または直近の登録分を除く全履歴から復元抽出する擬似一様乱数に変更した。初回だけは既存履歴がないため直近分を使用。2条件を交互に先行させ各6試行、方式順も交替。CSV の trial 番号 r について r + ⌊r/2⌋ が偶数なら移動、奇数なら乱数。各参照の正解と通常の再オープン後の全件を照合した。

![保持枠を超えた段階での古いキーの取得 p99](measurements/cycles467.svg)

履歴が本体500枠を超えた5・6回目（576件・720件の履歴）を集計した。移動条件が参照する範囲自体は144件。旧キーは各方式1728参照。登録速度はチェックポイント込みの試行別中央値。432参照は旧・直近・不在を各144件ずつ含む1回分で、試行内の2回を平均した後の中央値（最小〜最大）。

|履歴|方式|登録件/秒|旧キー p50 / p99 µs|432参照 ms|
|---|---|---:|---:|---:|
|移動|SQLite|747|1.376 / 12.848|0.649 (0.578–0.882)|
|移動|PC FIFO|852|0.379 / 30.629|0.322 (0.269–0.362)|
|移動|PC second chance|869|0.387 / 21.590|0.259 (0.224–0.333)|
|乱数|SQLite|744|1.552 / 15.855|0.726 (0.607–0.833)|
|乱数|PC FIFO|870|0.417 / 32.283|0.682 (0.567–0.700)|
|乱数|PC second chance|874|0.443 / 34.289|0.765 (0.612–0.815)|

移動条件では second chance が FIFO より合計時間を約20%短縮。乱数では約12%長い。どちらの条件でも旧キーの p99 は SQLite が短い。固定キーの結果だけで second chance を既定にする根拠はない。全本体864 KiB は名目予算2000 KiBに収まり、マシンのメモリ不足を再現した試験ではない。

Lean の historyTraceRange で初回以外の2方式の抽出順位が直近登録の手前に収まることを自然数で証明した。乱数品質や実装自体の抽出は対象外。関連 Rust テストと既存 Aeneas カーネル再抽出の一致を確認した。

## 468. 保持予算より大きい初期データで葉ページを残す効果を測る

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/eeff696) · [全試行](measurements/cycles468.csv.gz) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_history_trace.py)（--branch）

Claude と検討し、§467 の実験前に各 DB へ同じ4096件を一括登録した。WSL ext4、CPU 3、release の facet_write。PC_REGISTER_CYCLES=1 PC_COMPARE_CACHE=1 PC_RETAIN_KIB=500 PC_BRANCH_KIB=200 PC_BASE_ITEMS=4096 PC_SHIFT_HISTORY=1。PC は FIFO のまま、全ページ対象1500 KiB＋本体500件と、枝のみ200 KiB＋本体1800件を比較。SQLite は2000 KiB目標。管理費と OS キャッシュは別。1 KiB 本体が名目予算を超えるが、システム全体のメモリ不足は再現していない。

各方式6試行、144件ずつ6回登録・反映、方式順を交替。5・6回目で集計した。乱数は直近の登録前に存在した全4672件または4816件から抽出。移動範囲は幅144件を維持。不在は全登録完了後の最大本体 ID より大きな連続144キー。全応答と通常再起動後の39680組を照合。

![履歴の参照 p99](measurements/cycles468.svg)

|履歴|方式|反映込み登録件/秒|旧キー p50 / p99 µs|432参照 ms（最小〜最大）|不在144件 平均 ms|
|---|---|---:|---:|---:|---:|
|移動|SQLite|654|1.784 / 16.708|0.830 (0.738–1.612)|0.243|
|移動|PC 全ページ対象|807|0.508 / 21.006|0.358 (0.271–0.527)|0.106|
|移動|PC 枝のみ|798|13.307 / 46.085|3.568 (3.195–6.379)|2.606|
|乱数|SQLite|690|2.805 / 13.565|0.996 (0.885–1.087)|0.205|
|乱数|PC 全ページ対象|821|16.003 / 57.480|2.114 (2.017–2.223)|0.077|
|乱数|PC 枝のみ|803|15.826 / 39.786|4.301 (4.090–4.349)|2.236|

登録速度と432参照は試行別の中央値。乱数条件で枝のみの旧キー p99 は改善したが、不在キーの合計が約29倍に増加。葉を残さない方式では不在を調べるため同じ葉を再読込し得る。今回の比較は保持対象と予算配分が同時に変わるので、葉の効果単独とは断定できない。既定は維持する。

Lean の seededTraceRange で初期144件以上の条件下の旧・直近・不在の各キー範囲を検証。Rust テストと既存 Aeneas カーネル再抽出の一致を確認。ベンチ実装自体は未抽出。

## 469. 本体 ID の上限で範囲外の不在検索を省く

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/f2f7432) · [全記録](measurements/cycles469.csv.gz) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_history_trace.py)（--bound）

Claude と検討し、本体 ID の排他的上限を実験用の単一書き手に保持した。0から連続する初期データの投入件数で初期化し、登録前に新 ID＋1 との最大値を取る。登録失敗時は停止。上限以上かつ要求キー領域未満のときだけ不在と判断する。上限内の欠番は通常検索し、任意の再オープン時には上限を使わない。

§468 に PC_BODY_BOUND=1 を追加し、PC 2方式をともに枝200 KiB、本体 FIFO 1800件にそろえた。WSL ext4、CPU 3、release。6試行の5・6回目を集計。不在は最終登録より大きなキーに限定。全参照と再オープン後の39680組を照合。

![範囲外の不在キー p99](measurements/cycles469.svg)

|履歴|方式|反映込み登録件/秒|不在 p50 / p99 µs|432参照 ms（試行別最小〜最大）|不在144件 平均 ms|
|---|---|---:|---:|---:|---:|
|移動|SQLite|739|1.147 / 4.239|0.660–**0.744**–0.818|0.188|
|移動|PC 枝のみ|857|13.294 / 55.292|3.120–**3.312**–3.750|2.180|
|移動|PC 上限あり|841|0.019 / 0.061|1.080–**1.163**–1.267|0.003|
|乱数|SQLite|756|1.155 / 2.883|0.807–**0.902**–1.012|0.204|
|乱数|PC 枝のみ|856|13.312 / 32.638|3.736–**3.949**–4.251|2.107|
|乱数|PC 上限あり|868|0.019 / 0.052|1.757–**1.822**–2.061|0.003|

登録速度と太字は試行別中央値。上限判定だけで終わる19 nsは計時自体の負荷も含む。乱数条件の432参照合計は約54%短縮したが、旧キー144件の平均は1.817 msで SQLite の0.422 msが速い。上限内の欠番や更新を含む一般負荷にこの差を適用できない。

Lean の bodyBoundUpdate と bodyBoundRead は初期の上限が正しく、付随キーが本体領域の外なら、追加後も上限が保たれ判定結果が通常検索と一致することを示す。範囲内の穴を埋める登録、要求キーの取得、反映、再オープンを Rust で検査。関連テストと既存 Aeneas カーネル再抽出も成功。新規ベンチコード自体は未抽出。

## 470. Redo の検索で Postcard の葉から一致した値だけをコピーする

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/b032860) · [全記録](measurements/cycles470.csv.gz) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_history_trace.py)（--decode）

Claude と検討し、RedoTree の lookup_binary_reused を追加。lookup_reused と同じ経路で最新の未反映値を優先し、ミス時だけ固定した版の get_binary に進む。Postcard の BinaryValue が対象。全ページ保持時は通常デコード、枝のみと無効時は葉の各値を借用して検証し、結果を所有値で返す。既定の読み出し方法は維持。

§469 の条件で facet_write を --features binary-probe 付き release でビルドし、PC_COMPARE_DECODE=1、PC_PAGE_UNIT は getconf PAGESIZE の値4096とした。両 PC 方式が同じ BinaryValue、枝200 KiB、本体1800件 FIFO、上限判定を使用。登録時の重複検査はともに通常デコード。WSL ext4、CPU 3、各6試行で方式順を交替。5・6回目の旧キー各1728参照を集計し、全応答と再起動後の全39680組を照合。

![旧キー p99](measurements/cycles470.svg)

|履歴|方式|反映込み登録件/秒|旧キー p50 / p99 µs|432参照 ms（試行別最小〜最大）|旧144件 平均 ms|
|---|---|---:|---:|---:|---:|
|移動|SQLite|778|1.449 / 12.662|0.724 (0.619–0.941)|0.307|
|移動|PC 通常|892|1.671 / 9.450|0.290 (0.250–0.355)|0.254|
|移動|PC 借用|910|1.256 / 8.208|0.248 (0.215–0.331)|0.216|
|乱数|SQLite|769|2.577 / 14.839|0.923 (0.804–1.077)|0.452|
|乱数|PC 通常|894|3.675 / 15.832|0.585 (0.527–0.727)|0.548|
|乱数|PC 借用|906|3.092 / 17.812|0.537 (0.464–0.565)|0.481|

登録速度と432参照は試行別中央値。借用で432参照は通常比で移動約14%、乱数約8%短縮。乱数の旧キー p99 は悪化。全体には保持済みの直近キーと上限外の不在キーも含まれ、乱数の旧キー単独では SQLite の方が短い。§469 は Vec の要素別デコードなので節間の差を借用だけの効果とは解釈できない。

Lean の copySelected と binaryRedoRead で同じ位置が選ばれたときのコピー順序の等価性と、未反映値を優先する結果が逐次更新に一致することを確認した。ミス時の通常検索の正しさを仮定。Rust では3キャッシュ方式、空値・複数ページ相当の値、未反映の上書き、再オープン、反映を検査。関連テスト、Clippy、既存 Aeneas カーネル再抽出も成功。新 API と Postcard 自体は未抽出。

## 471. 反映ごとに読み取り専用マッピングを作り直す費用

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/d74e538) · [全記録](measurements/cycles471.csv.gz) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_history_trace.py)（--mapped）

Claude と検討し、§470 の条件に PC_MAP_BASE=1 を加えた。両 PC 方式とも借用デコード、上限判定、本体 FIFO 1800件、枝200 KiB。位置指定は必要時にセッションを開く。mmap はチェックポイント後に map_lookup でセッションを開き Random を指定する。専用一時領域の単一書き手がファイルを管理し、次の反映前にマッピングを破棄。外部から切り詰めや変更が起こる環境での使用は想定しない。SQLite の mmap_size は0を確認。WSL ext4、CPU 3、release、各6試行、実行順を交替し、全応答と再オープン後の内容を照合。

**速報の訂正**　5・6回目の参照に全6回のマッピング準備を加算していた。該当2回だけに修正し、試行別に対象回の生データから独立に合計して一致することを検査した。乱数条件の432参照は0.670 msから0.551 msに訂正。旧キーの p99 は変更なし。

![旧キー取得の p99](measurements/cycles471.svg)

|履歴|方式|反映込み登録件/秒|旧キー p50 / p99 µs|準備込み432参照 ms（試行別最小〜最大）|
|---|---|---:|---:|---:|
|移動|SQLite|666|1.555 / 14.621|0.828 (0.613–1.154)|
|移動|PC 位置指定|823|1.336 / 8.098|0.307 (0.217–0.384)|
|移動|PC mmap|823|0.554 / 7.248|0.250 (0.208–0.287)|
|乱数|SQLite|687|2.542 / 17.444|0.887 (0.748–1.089)|
|乱数|PC 位置指定|873|3.205 / 25.095|0.559 (0.482–0.645)|
|乱数|PC mmap|867|1.845 / 17.394|0.551 (0.496–0.657)|

登録と432参照は試行別中央値。中間の解放はチェックポイント時間に、最後の明示解放は参照側に含む。位置指定側の最後の通常ドロップは計測外。乱数の準備は平均0.071 ms/回。移動条件の合計は約19%短縮し、乱数は約1%差でばらつきが重なる。既定の変更は見送る。

Lean の mappedRedoRead で固定版のマッピングから有効な経路を読み、検証済みの葉を借用してログを優先する参照結果を逐次更新に接続した。通常デコードの位置とキャッシュ整合性は前提。Rust で複数世代の再マップと上書き、反映後の解放をテスト。関連テストと既存 Aeneas カーネルの再抽出も成功。OS と新規ベンチ自体は未抽出。

## 472. 位置指定と mmap の準備・解放を同じ区間で計測する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/44742d9) · [全試行](measurements/cycles472.csv.gz) · [検算と作図](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_history_trace.py)（--eager）

Claude と検討し、RedoTree に prepare_lookup を追加。任意の時点で位置指定用の新しい読み取りセッションを準備できる。既存のマッピングやページ保持は入れ替わる。通常の遅延オープンも維持する。

§471 に PC_EAGER_BASE=1 を追加。各チェックポイント直後に両方式とも準備し、432参照直後に両方解放した。更新前に既に取得したセッションは次の反映時に破棄される。SQLite は従来どおり接続を保持。WSL ext4、CPU 3、release、各6試行。5・6回目の集計に対象回の準備と解放を各1回含めた。取得単体の p99 には準備と解放を含めない。全応答と再オープン時の39680組を照合した。

![旧キーの取得 p99](measurements/cycles472.svg)

|履歴|方式|反映込み登録件/秒|旧キー p50 / p99 µs|432参照 ms（試行別最小〜最大）|準備 / 解放 平均 µs|
|---|---|---:|---:|---:|---:|
|移動|SQLite|769|1.490 / 17.081|0.815 (0.659–1.187)|—|
|移動|PC 位置指定|901|1.377 / 8.891|0.308 (0.228–0.418)|47 / 2|
|移動|PC mmap|929|0.550 / 7.982|0.278 (0.201–0.292)|64 / 22|
|乱数|SQLite|762|2.609 / 13.793|0.936 (0.777–1.189)|—|
|乱数|PC 位置指定|858|3.264 / 11.951|0.565 (0.492–0.714)|48 / 4|
|乱数|PC mmap|888|1.931 / 15.006|0.616 (0.503–0.701)|62 / 73|

登録と432参照は試行別中央値。乱数条件で mmap は旧キー144件の平均を482から414 µsに短縮したが、準備と解放の合計は位置指定より約83 µs長かった。試行間の幅も重なる。参照のまとまりが短い場合に常に mmap を選ぶ根拠はない。

Lean の Retained.eagerGroup で任意の操作列を準備と解放で囲っても論理的な取得結果が一致することを確認。Rust で未反映値の優先、準備のやり直し、反映と明示解放を検査した。関連テストと既存 Aeneas カーネルの再抽出も成功。新 API と OS 自体は未抽出。

## 473. 5エンジンで単件同期登録と直後の読み取りを比較

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/c4a28e0) · [生データ CSV.gz](measurements/register473.csv.gz) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_register_five.py)

![同期登録のスループットと試行範囲](measurements/register473.svg)

WSL Linux、i7-1355U、CPU 3 に固定、Linux 側 ext4、release、単一ライター。各回空の DB に512件、10回、各実行位置を2回ずつ使用。試行内は同一入力。1件につき本体1 KiB・要求ID・6索引の計8キーを一括確定。登録時間には本体と要求の重複確認を含む。毎回、確定済み本体を1件取得。全50回で衝突拒否と通常終了後の別プロセスからの全4096キーの値を照合。

| エンジン | 登録件/秒（合算） | 試行最小–最大 | 登録 p50 / p99 µs | 読取 p50 / p99 µs | 起動〜終了 件/秒 |
|---|---:|---:|---:|---:|---:|
| SQLite | 1,132 | 1,059–1,207 | 696 / 3,075 | 15.07 / 46.87 | 1,081 |
| redb | 980 | 922–1,053 | 853 / 2,286 | 3.61 / 9.62 | 957 |
| persist-collections | 943 | 852–1,045 | 984 / 2,179 | 0.95 / 2.54 | 935 |
| RocksDB | 906 | 781–992 | 1,023 / 2,448 | 4.31 / 14.65 | 868 |
| LMDB | 769 | 507–926 | 1,054 / 4,297 | 1.71 / 8.51 | 759 |

登録合算は5120件÷登録時間合計。起動〜終了は入力・初期化・読取・衝突試験・出力・終了を含め、再起動照合は除外。CSV の process_ns は各試行・エンジンで一度だけ加算。分位点は切り上げ順位。SQLite WAL FULL、redb Immediate、PC RedoTree、RocksDB 同期 WAL（圧縮なし）、LMDB 既定同期。終了前の強制チェックポイントなし。PC の読取は未チェックポイントのメモリ上の更新が対象。参照順は (7919i+17) mod (i+1) で偏りがある。OS キャッシュ未制御。電源断・並行一意性・長期の書き戻し負担は対象外。

PC の登録は SQLite の83%。読取中央値は最小だが、登録中央値が読取の約千倍で、まず確定回数の削減余地を測る。Lean registeredProbe は補助キー分離を前提に参照範囲と取得値を証明。既存 Aeneas カーネルの再抽出一致を確認。ベンチや外部 DB の実装は証明対象外。

再現は tools/bench で cargo build --locked --release --example register_five、register_native.cc を C++17 -O3 で RocksDB・LMDB・pthread とリンクし、TMPDIR に Linux 側の計測先を設定して taskset -c 3 python3 register_five.py Rust実行ファイル C++実行ファイル 出力.csv 512 を実行。

## 474. 同期確定を1件から8件にまとめた効果

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/1f8f4b7) · [生データ CSV.gz](measurements/register474.csv.gz) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_register_groups.py)

![単件と8件一括の登録件数](measurements/register474.svg)

§473 と同じ環境・入力・同期設定で単件も再測定。各エンジンで1件と8件を隣接実行し、試行ごとに先後を反転。各条件512件×10回。8件では64キーを1トランザクションで確定し、単件と同じ本体参照8回を確定後に実行。全100回で通常終了後の再起動照合に成功。

| エンジン | 単件 件/秒（最小–最大） | 8件一括 件/秒（最小–最大） | 倍率 | 単件 p50 / p99 µs | 8件全体 p50 / p99 µs | 起動〜終了 件/秒（単件→一括） |
|---|---:|---:|---:|---:|---:|---:|
| persist-collections | 930（825–1,040） | 6,478（4,434–8,074） | 6.97 | 1,012 / 1,856 | 1,164 / 2,834 | 921 → 6,132 |
| RocksDB | 898（820–976） | 5,868（4,921–7,921） | 6.54 | 1,050 / 1,911 | 1,338 / 2,013 | 862 → 4,665 |
| SQLite | 1,120（848–1,289） | 5,287（3,424–6,871） | 4.72 | 659 / 3,181 | 1,395 / 5,546 | 1,072 → 4,418 |
| LMDB | 823（739–886） | 4,133（2,762–5,001） | 5.02 | 1,042 / 2,431 | 1,740 / 5,819 | 813 → 3,923 |
| redb | 826（499–990） | 3,871（2,302–5,232） | 4.69 | 1,047 / 4,466 | 1,698 / 6,005 | 809 → 3,528 |

PC は確定回数を512から64にすると登録合算が最大になった。試行範囲は重なり、単件の合算は SQLite が上。PC の p99 は一括で延びた。8件が揃うまでの待ち時間、独立した要求の同時確定、再起動時間、強制チェックポイントは含まない。入力はバッチ内で重複しない合成キーに限定。各バッチは一体で成功・失敗する。同期回数以外にトランザクション準備も減るため、同期だけの寄与は分離できない。

Lean groupRun は変更列の連結と順次適用の一致、groupedProbe は後続の変更が既存の本体キーに触れない条件下で遅らせた参照の正しさを示す。既存 Aeneas 再抽出一致。実機の耐障害性や外部エンジンは証明対象外。再現は §473 の実行引数末尾に 1 8 を追加。CSV の id はグループ番号、point_ns はグループ内の参照時間合計。

## 475. 8件一括登録後の正常終了と強制終了からの再開

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/938108a) · [生データ](measurements/register475.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_register_recovery.py)

![再オープンと34件の読取時間](measurements/register475.svg)

§474 と同条件の WSL Linux・CPU 3・ext4・release。512件を8件ずつ同期確定し各組の参照を終えた直後に、通常終了または親が完了通知を受けて SIGKILL。空DBから各30回、終了方式の先後を交互にし、エンジン順を回転・反転。別プロセスで open 開始から先頭・末尾・固定順32件の本体照合までを計時し、続けて全4096キーをバイト照合。300回すべて一致した。

| エンジン | 正常再開 p50 / p95 ms | 強制終了後 p50 / p95 ms | 登録＋正常再開 件/秒 | 登録＋強制終了後再開 件/秒 |
|---|---:|---:|---:|---:|
| LMDB | 0.107 / 0.183 | 0.099 / 0.125 | 3,272 | 3,853 |
| SQLite | 0.620 / 1.394 | 1.190 / 1.298 | 3,711 | 4,310 |
| persist-collections | 3.427 / 7.103 | 2.067 / 2.605 | 4,231 | 5,755 |
| redb | 1.133 / 2.904 | 3.488 / 4.318 | 3,220 | 4,069 |
| RocksDB | 19.991 / 22.996 | 18.959 / 30.361 | 3,377 | 3,763 |

合算は15,360件÷（登録プロセス起動から終了まで＋再開34件）の累計。再開プロセスの起動・入力・残りの照合は除外。p95 は昇順29番目。強制終了は終了処理を省き、通知・プロセス制御も異なるので、正常終了との合算差を復旧処理だけには帰属できない。CSV の files_bytes は再開直前の全ファイル論理長合計。OSキャッシュは温かいまま、電源断や更新途中の破損は対象外。

PC の合算は両条件で最大。一方、強制終了後の再開中央値は SQLite の約1.74倍。ログ読込・デコード・索引再構築を切り分ける余地がある。Lean acknowledgedReads は既存のチェックポイント公開・削除順の条件下で復旧後の任意のキー列が確定済みグループの逐次適用と一致することを証明。既存 Aeneas カーネル再抽出一致。OS や各 DB の実装そのものは証明範囲外。

再現は §473 と同じビルドで taskset -c 3 python3 -B register_recovery.py Rust実行ファイル C++実行ファイル 新規出力.csv を実行。

## 476. Redo の連続読み取りとフレーム領域の再利用

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/f22cf17) · [単件](measurements/register476one.csv) · [8件](measurements/register476eight.csv) · [予備試行](measurements/register476.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_replay_io.py)

![再開順序別の比較](measurements/register476.svg)

追記ログの再生で標準 BufReader を使い、ペイロードとCRCを同じ領域にまとめて読み込む。領域は最大フレーム分まで再利用。末尾の切り詰め位置は検証済みバイト数から計算する。同期・整合性検査・保存形式は維持。別走行の strace -yy -e read で puts.redo の read 回数は単件で1,536→79、8件で192→77（各1回、seed 473、正常終了後）。物理ディスクアクセス回数は未計測。

§475 と同じ環境で旧版 86916eb が512件登録した同一ディレクトリを新旧で順に開き、順序は交互に反転。各終了方式30試行。先に開く側の同期費用が異なるため、初回と2回目を分けて各15観測ずつ集計。再開は open と34件の照合まで。全240回で4096キーを照合。8件の予備試行は先後を2試行ずつ変えており、本表から除外。

| 確定単位 | 終了 | 再開 | 旧中央値 ms（最小–最大） | 新中央値 ms（最小–最大） | 再開回/秒 旧→新 |
|---|---|---|---:|---:|---:|
| 1 | 強制 | 初回 | 2.284（2.034–3.430） | 2.070（1.748–3.149） | 423→461 |
| 1 | 強制 | 2回目 | 1.417（1.297–1.924） | 1.091（0.976–1.650） | 685→888 |
| 1 | 正常 | 初回 | 2.762（2.221–5.958） | 2.225（1.939–4.389） | 316→388 |
| 1 | 正常 | 2回目 | 1.495（1.305–2.986） | 1.133（0.967–2.548） | 630→766 |
| 8 | 強制 | 初回 | 1.978（1.717–2.491） | 2.049（1.820–3.251） | 493→468 |
| 8 | 強制 | 2回目 | 1.119（0.991–1.301） | 1.126（0.972–1.216） | 880→897 |
| 8 | 正常 | 初回 | 3.795（1.967–9.563） | 2.454（1.980–5.670） | 237→327 |
| 8 | 正常 | 2回目 | 1.196（0.993–2.849） | 1.417（0.985–5.096） | 672→601 |

単件の初回中央値は強制終了後9.4%、正常終了後19.4%短縮。8件の強制終了後は初回が約3.6%延び、改善は一貫しない。OSキャッシュは温かい状態。各回の時間合計で15を割った再開回数はプロセス起動を除く。再現は §475 の引数に新版 Rust 実行ファイルを追加し REGISTER_WIDTH=1 または 8 を指定する。

Lean coalescedFrame は完全に読めたフレームと先読み部分を分離したときのペイロード・CRC・後続列の一致を証明。Rust では大小混在、CRC末尾欠落、再追記後の再開を試験。既存 Aeneas カーネル再抽出一致。標準ライブラリの内部動作は証明範囲外。

## 477. Redo 復旧時の同期と再生を並行する選択肢

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/1132330) · [CPU 3](measurements/register477.csv) · [CPU 2–3](measurements/register477two.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_replay_io.py)

![直列と並行の再開時間](measurements/register477.svg)

Linux の RedoTree::open_with_recovery で RedoRecovery::Serial（既定）と Overlap を選択できる。書き込み側の RedoSync は独立。空でない追記ログの排他ロックを保持し、複製したファイル記述子で同期する間に呼出側がログを検証・再生。双方が成功してから末尾を修復し、長さを変更したら再同期。最後のディレクトリ同期まで成功した場合だけハンドルを返す。

§476 と同じ再開順序別の測定。512件を8件ずつ同期確定。同一バイナリで各方式・順序15観測。WSL が報告する CPU 2 と3は同一コアの SMT 兄弟。各行で直列→並行を示す。時間は再開から34件照合まで、回/秒は観測数÷時間累計。

| 論理CPU数 | 終了 | 再開 | 中央値 ms | 最小–最大 ms | 回/秒 |
|---:|---|---|---:|---:|---:|
| 1 | 強制 | 初回 | 2.062→2.314 | 1.888–5.038→1.998–6.905 | 431→368 |
| 1 | 強制 | 2回目 | 1.162→1.276 | 0.986–3.295→1.066–2.977 | 775→706 |
| 1 | 正常 | 初回 | 3.022→3.149 | 2.095–5.868→2.211–6.912 | 290→267 |
| 1 | 正常 | 2回目 | 1.425→1.516 | 1.083–2.427→1.107–7.055 | 662→505 |
| 2 | 強制 | 初回 | 2.057→1.565 | 1.890–4.478→1.230–1.733 | 451→643 |
| 2 | 強制 | 2回目 | 1.034→0.923 | 0.942–3.384→0.860–1.403 | 818→1,013 |
| 2 | 正常 | 初回 | 2.933→1.632 | 1.966–6.219→1.398–3.759 | 294→494 |
| 2 | 正常 | 2回目 | 1.082→0.956 | 0.936–2.135→0.883–2.217 | 811→918 |

2論理CPUで初回中央値は強制終了後24%、正常終了後44%短縮。1論理CPUでは全条件で中央値が悪化したため自動切替は行わない。温かいOSキャッシュで全240回の4096キー照合に成功。電源断や任意のストレージでの効果は未検証。再現は §476 の新旧両方に同じ実行ファイルを渡し、COMPARE_OVERLAP=1、REGISTER_WIDTH=8、taskset -c 3 または 2-3 で実行。集計には --overlap を指定。

Lean overlapPublication と overlapSerial は復旧結果を公開できる条件と先行同期成功時の判定の一致を示す。Rust では両処理の成否4通り・ワーカーのパニック・末尾欠落後の再追記・上限での上書き・CRC破損を試験。既存 Aeneas カーネルの再抽出一致。OSの同期保証と実際のスレッド実行は証明範囲外。

## 478. 2論理CPUで5製品の登録から復旧までを再比較

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/1132330) · [生データ](measurements/register478.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_register_recovery.py)

![正常終了と強制終了後の再開時間](measurements/register478.svg)

§475 の全エンジンを同じ CPU 2–3（WSL が報告する SMT 兄弟）に固定し、PC は §477 の Overlap で復旧。512件を8件ずつ同期確定し、再開時に本体34件を照合。各終了方式30回、順序を交互に反転。全300回で4096キーの内容が一致した。

| エンジン | 正常再開 p50 / p95 ms | 強制終了後 p50 / p95 ms | 登録＋正常再開 件/秒 | 登録＋強制終了後再開 件/秒 |
|---|---:|---:|---:|---:|
| LMDB | 0.114 / 0.183 | 0.100 / 0.140 | 3,548 | 4,299 |
| SQLite | 0.755 / 1.520 | 1.269 / 1.865 | 3,901 | 4,820 |
| persist-collections | 2.087 / 4.860 | 1.505 / 2.373 | 4,212 | 5,731 |
| redb | 1.099 / 2.814 | 3.458 / 5.387 | 3,376 | 3,990 |
| RocksDB | 20.694 / 24.290 | 19.031 / 22.236 | 3,531 | 4,113 |

PC の強制終了後の再開中央値は SQLite より0.236 ms長く、登録を含めると約19%多く処理できた。正常終了の合算でもPCが最大。再開単独では LMDB が最短。合算は登録プロセス全体と再開34件の累計を分母にした値で、再開プロセス起動や残りの照合は除外。同期設定は §473 と同じで、各製品のOS呼出や電源断時の保証の同一性は未検証。OSキャッシュは温かい。単一論理CPUでは §477 の通り並行化で遅くなる。再現は §475 に REGISTER_OVERLAP=1 を指定し taskset -c 2-3 で実行、集計は --overlap を付ける。

## 479. 5製品の再開後の範囲検索と値のコピー

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/2a53960) · [生データ](measurements/register479.csv.gz) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_register_ranges.py)

![範囲長別の中央値、各パネル独立スケール](measurements/register479.svg)

§478 と同じ CPU 2–3、WSL ext4、release、各製品10試行。512件の本体（1 KiB）と補助キーを8件ずつ登録し、通常終了後に別プロセスで再開。読み取りセッションを保持し、同じ開始位置で両端を含む連続範囲を昇順に取得。1,024回の予熱後に1・8・32・256件を交互に各256回。キーと値を所有する配列の生成までを計時し、照合と解放は除外。全51,200クエリで順序・件数・バイト列が一致した。

| エンジン | 1件 µs | 8件 µs | 32件 µs | 256件 µs | 32件の検索回/秒（最小–最大） |
|---|---:|---:|---:|---:|---:|
| persist-collections | 0.459 / 0.942 | 0.571 / 1.041 | 1.248 / 2.336 | 29.680 / 63.262 | 729,739（549,538–820,534） |
| LMDB | 0.526 / 1.126 | 0.672 / 1.285 | 2.052 / 3.857 | 32.185 / 67.105 | 454,596（395,137–490,603） |
| redb | 0.563 / 1.340 | 1.337 / 2.307 | 4.848 / 14.256 | 31.970 / 67.632 | 195,285（177,292–210,812） |
| RocksDB | 1.452 / 8.647 | 3.086 / 8.564 | 10.082 / 23.714 | 71.987 / 195.585 | 90,995（77,870–98,536） |
| SQLite | 4.591 / 15.817 | 7.957 / 18.166 | 22.113 / 41.820 | 157.148 / 280.966 | 42,082（37,888–45,034） |

各セルは p50 / p99。検索回/秒は2,560回÷計時合計。PC は全幅で中央値が最小だが、256件では redb との差が約7%まで縮む。PC は未チェックポイントの変更を再生したメモリ上の BTreeMap を参照し、セッション作成時の複製を含まない。SQLite は準備済み文、LMDB・RocksDB はカーソルまたはイテレータ、redb は読取表を再利用。キャッシュ容量・内部形式・言語間のコピー費用は異なる。大容量データやディスク上の B+木の性能には外挿できない。

Lean Overlay.scanBounds は範囲端点と半開区間の対応、Overlay.scannedKeys は整列済みの基本列と変更列のマージ結果が指定キー列で逐次適用と一致することを示す。Aeneas 既存カーネル再抽出一致。各DBのカーソルは証明対象外。再現は §473 のビルドで taskset -c 2-3 python3 -B register_ranges.py Rust実行ファイル C++実行ファイル 新規出力.csv を実行。

## 480. チェックポイント後の範囲検索

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/3e5e983) · [生データ](measurements/register480.csv.gz) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_register_ranges.py)

![チェックポイント後の範囲長別中央値](measurements/register480.svg)

§479 と同じ温かい OS キャッシュ・CPU 2–3・入力生成・検索条件で各製品30試行。PC は checkpoint 後に保留キー0を確認し、SQLite は WAL TRUNCATE、RocksDB は待機付き Flush を行ってから通常終了。LMDB と redb は追加操作なし。別プロセスで開き、計153,600回の結果を照合。各幅7,680回の p50 / p99 を示す。

| エンジン | 1件 µs | 8件 µs | 32件 µs | 256件 µs | 32件の検索回/秒（最小–最大） |
|---|---:|---:|---:|---:|---:|
| LMDB | 0.556 / 1.096 | 0.672 / 1.193 | 2.043 / 3.602 | 32.181 / 68.770 | 451,996（342,241–505,075） |
| redb | 0.568 / 1.387 | 1.335 / 2.414 | 4.834 / 14.831 | 31.840 / 74.098 | 193,241（148,832–209,643） |
| persist-collections | 2.776 / 8.088 | 2.899 / 9.816 | 6.035 / 17.749 | 29.397 / 79.532 | 153,162（108,403–170,644） |
| RocksDB | 1.418 / 7.305 | 3.078 / 7.693 | 10.117 / 23.465 | 72.127 / 147.097 | 88,684（50,830–99,105） |
| SQLite | 4.812 / 18.011 | 8.061 / 21.812 | 22.311 / 60.811 | 159.758 / 304.341 | 39,984（27,342–45,201） |

PC の32件中央値は §479 の1.248 µs から6.035 µs へ増加し、LMDB の約2.95倍。256件では中央値が最短だが p99 は redb と LMDB が短い。現行の PC range はデコード済みページキャッシュを迂回する。短い検索の固定費を調べるため、次にキャッシュを選べる経路を比較する。

検索時間から除外した追加操作の p50 / p95 は PC 8.820 / 13.673 ms、SQLite 3.037 / 5.022 ms、RocksDB 6.517 / 9.560 ms。操作の内容は異なり、各製品の内部キャッシュや常駐量も統一していない。CSV の drain_ns は各製品・試行につき一度だけ数える。再現は §479 に REGISTER_DRAIN=1 を指定し、集計には --drain を付ける。

## 481. 範囲検索でもデコード済みページを再利用する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/80b4fa3) · [生データ](measurements/register481.csv.gz) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_register_ranges.py)

![キャッシュを利用する場合と迂回する場合の範囲検索](measurements/register481.svg)

ReadSession と RedoReadSession に range_cached を追加。単件検索と同じ固定版・検証・追い出し規則を使い、隣接する子のリンクを逆順に積んで左から走査する。葉で二つの境界を探し、該当行だけを複製する。従来の range は引き続きキャッシュを迂回できる。

§480 の全製品を再測定。PC は同一のチェックポイント済みファイルを別プロセスで開き、迂回と CachePolicy::All（最大512ページ・符号化サイズ合計1 MiB）を交互に先行させた。各条件30試行。各幅7,680回、全184,320回のキー・値・順序が一致。

| 範囲長 | 迂回 p50 / p99 µs | 再利用 p50 / p99 µs | 中央値の高速化 | 再利用時の検索回/秒（最小–最大） |
|---:|---:|---:|---:|---:|
| 1 | 2.759 / 5.533 | 0.203 / 0.735 | 13.59倍 | 3,376,177（1,559,416–5,840,215） |
| 8 | 2.865 / 6.727 | 0.437 / 1.084 | 6.56倍 | 1,975,385（1,410,336–2,727,583） |
| 32 | 6.022 / 14.876 | 1.430 / 2.895 | 4.21倍 | 631,243（437,300–777,492） |
| 256 | 29.277 / 74.177 | 10.180 / 48.455 | 2.88倍 | 61,143（22,816–109,484） |

| 32件検索 | p50 µs | p99 µs | 検索回/秒 |
|---|---:|---:|---:|
| persist-collections 再利用 | 1.430 | 2.895 | 631,243 |
| LMDB | 2.026 | 3.741 | 455,628 |
| redb | 4.840 | 14.416 | 190,824 |
| persist-collections 迂回 | 6.022 | 14.876 | 160,037 |
| RocksDB | 10.101 | 29.437 | 90,900 |
| SQLite | 22.317 | 63.130 | 40,444 |

対象の本体は合計512 KiBで、予熱・セッション準備を除外。PC の1 MiBは論理予算でありプロセスの実メモリや他製品のキャッシュ量は統一していない。データが予算を超える場合や単件検索のページを追い出す場合の効果は別途測定する。

Lean Overlay.siblingStack と cachedSlice は兄弟の訪問順序と、境界で分割された葉の中央部分が範囲フィルタと一致することを示す。Rust では空集合、逆順、複数葉、1ページ予算、上書きとチェックポイントをまたぐ版固定を検証。既存 Aeneas カーネル再抽出一致。新しい走査全体の機械抽出は対象外。再現は §480 に COMPARE_CACHE=1 を追加し、集計は --cache を指定。

## 482. 1 MiB のページ予算を超えたときの範囲検索と単件検索

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/708f386) · [生データ](measurements/register482.csv.gz) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_range_pressure.py)

![32 MiB の混合負荷でのキャッシュ利用と迂回](measurements/register482.svg)

WSL Linux ext4、release、CPU 2–3。B+木に u64 キーと1 KiB の値を一括ロード。値合計0.5・2・8・32 MiB、単件確率0・50・90%、範囲は一様または90%を先頭256 KiBに集中、残り一様。単件は全域一様。各6シード、方式を交互に実行。毎回新しい固定版セッションで1,000回予熱後1,000回測定。全288,000回の結果を元のキーと値に照合。単件は常に共有プールを利用し、32件範囲だけ迂回か共有かを変える。予算は符号化サイズで、OSキャッシュや割当管理領域は別。

| 値合計 | 範囲 | 単件確率 | 検索回/秒 迂回→共有 | 範囲 p50 / p99 µs 共有 | 単件ページ命中率 迂回→共有 | 追い出し数 迂回→共有 |
|---:|---|---:|---:|---:|---:|---:|
| 0.5 MiB | 一様 | 50% | 333,938→1,313,142 | 1.081 / 1.527 | 100→100% | 0→0 |
| 8 MiB | 一様 | 50% | 186,514→199,609 | 7.506 / 14.178 | 69.6→64.7% | 3,710→13,661 |
| 32 MiB | 一様 | 50% | 136,145→137,704 | 10.520 / 26.154 | 56.1→50.3% | 5,374→17,737 |
| 32 MiB | 集中 | 50% | 193,568→278,216 | 1.446 / 14.451 | 56.2→53.6% | 5,330→8,089 |
| 32 MiB | 一様 | 90% | 219,880→213,349 | 10.893 / 25.444 | 56.1→54.7% | 9,543→12,001 |

32 MiB の一様・単件50%では共有時の試行別検索回数は119,022–146,768回/秒、迂回は115,907–151,489回/秒。集計は総呼出数÷計時合計で、検算・解放・統計取得を除外。命中率は内部ページを含む。共有時に再利用されない葉まで格納すると単件のページを追い出す。再現は tools/bench で TMPDIR を Linux 側に設定し、release の range_pressure を taskset -c 2-3 で実行。CSV を gzip 圧縮し plot_range_pressure.py 482 で集計。

## 483. 二度目の参照で葉をキャッシュに入れる選択肢

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/9b2a820) · [生データ](measurements/register483.csv.gz) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_range_pressure.py)

![迂回・共有・二度目の参照で格納する方式の比較](measurements/register483.svg)

ReadSession::range_with_admission は検証済みの葉がキャッシュにない場合にだけ格納可否を問い合わせる。SecondTouchFilter は同じ位置を再び見たら印を消して格納を許可する。衝突時は以前の印を忘れる。固定版を替えるときは clear で履歴を消せる。印は値を保持せず、通常の容量制限とページ検証は常に有効。単件の格納規則は従来通り。

§482 の条件で3方式を各実行位置2回ずつ再測定。1,024スロットの履歴はページ予算の外。全432,000回で結果が一致。表は32 MiB のデータ、検索回/秒と追い出し数はいずれも従来の共有→二度目の順。

| 範囲 | 単件確率 | 検索回/秒 | 追い出し数 | 二度目方式の範囲 p50 / p99 µs |
|---|---:|---:|---:|---:|
| 一様 | 0% | 95,220→98,138 | 24,639→9,958 | 9.806 / 26.720 |
| 一様 | 50% | 133,433→141,019 | 17,737→9,993 | 9.742 / 30.238 |
| 一様 | 90% | 191,256→230,957 | 12,001→10,136 | 9.840 / 25.293 |
| 集中 | 0% | 444,546→460,344 | 3,137→351 | 1.226 / 11.423 |
| 集中 | 50% | 271,962→297,929 | 8,089→6,649 | 1.657 / 11.086 |
| 集中 | 90% | 266,772→248,551 | 10,824→10,288 | 5.996 / 20.286 |

一様・単件50%で追い出しが44%減り、単件ページ命中率は50.3%から57.3%に上昇。集中・単件50%の試行別検索回数は共有239,255–313,138回/秒、二度目259,308–325,171回/秒で重なる。集中・単件90%では逆に約7%低下し、一様・単件90%の単件 p99 も7.350→13.509 µs に延びた。既定動作は維持する。

Lean secondTouch は印の消費、filteredSound と filteredRead は任意の衝突・初期印・操作列でも容量と固定版の読取結果を保つことを既存のプールモデルで証明。Rust では衝突、最大アドレス、印の消去、ヒット時の判定省略、単件との共有を確認。既存 Aeneas カーネルは再抽出一致。新規ハッシュ処理と Rust 全体の同値性は未証明。再現は §482 と同じ手順で集計引数を483に変更する。

## 484. 同じ予算内でB+木の内部ページを優先して保持

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/2c60c1d) · [生データ](measurements/register484.csv.gz) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_range_pressure.py)

![32 MiB の混合負荷と5通りのキャッシュ戦略](measurements/register484.svg)

DurableBPlusTree::read_session_with_eviction で PageEviction::BranchPriority を選ぶと、内部ページと葉を別々のFIFOで管理する。両方に共通のページ数・バイト数上限を適用。葉は内部ページを残した空き容量に収まる場合だけ格納する。内部ページを追加する際は葉から先に追い出し、足りなければ古い内部ページも回収する。既定は従来の単一FIFO。§483 の二度目の参照で葉の格納を許可する戦略と併用できる。

§482 と同条件で5方式の順序を回転・反転し各位置2回ずつ、10シードで再測定。1,200,000呼出の全結果を照合。表は32 MiB のデータに対しキャッシュ予算1 MiB、単件確率50%、範囲32件。命中率は単件検索で調べた全ページに対する比率。

| 範囲 | 方式 | 検索回/秒（最小–最大） | 単件 p50 / p99 µs | 範囲 p50 / p99 µs | 単件命中率 | 追い出し数 |
|---|---|---:|---:|---:|---:|---:|
| 一様 | 共有FIFO | 121,440（93,726–141,660） | 3.999 / 16.304 | 11.198 / 33.904 | 50.2% | 29,734 |
| 一様 | 内部優先 | 136,137（118,162–155,903） | 3.424 / 12.936 | 10.399 / 32.932 | 75.7% | 19,105 |
| 一様 | 内部優先＋二度目 | 141,169（130,030–153,113） | 3.393 / 15.157 | 9.937 / 26.221 | 75.7% | 8,853 |
| 集中 | 共有FIFO | 253,908（219,063–315,712） | 3.948 / 18.850 | 1.503 / 19.886 | 53.6% | 13,184 |
| 集中 | 内部優先 | 278,949（201,690–323,060） | 3.518 / 15.531 | 1.430 / 16.288 | 75.7% | 8,032 |
| 集中 | 内部優先＋二度目 | 273,800（232,412–305,322） | 3.486 / 16.931 | 1.691 / 19.831 | 75.7% | 6,201 |

一様で併用すると共有FIFO比で検索回数が16.2%増え、追い出し数は70.2%減った。集中時は内部優先単独の合算が最大。試行範囲は重なり、0.5 MiB の一様・単件50%では共有FIFO 1,655,368回/秒に対して内部優先は1,582,788回/秒だった。追加キューや印の管理領域は符号化ページ予算の外。実メモリ上限やディスク帯域の比較は含まない。

Lean keepBranches と priorityGood は残余容量に収まる葉を追加したときの内部ページ保持と、キューの並べ替え後の容量・固定版整合性を示す。Rust は容量ゼロ、小容量、混合検索、内部ページ同士の追い出しを検証。既存 Aeneas カーネル再抽出一致。新たなキュー操作全体の抽出同値性は未証明。再現は §482 の手順で集計引数を484に変更する。

## 485. 5製品で32 MiBの単件・範囲混合読み取り

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/e9b7902) · [生データ](measurements/register485.csv.gz) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_mixed_reads.py)

![単件と32件範囲を交互に実行した検索回数](measurements/register485.svg)

WSL Linux ext4、CPU 2–3、Rust release / C++17 -O3。8バイト昇順キーと1 KiB の値32,768件を一括登録し、書き手終了後に別プロセスで固定版を開く。全域一様の単件と連続32件を交互に4,096組予熱後、4,096組計測。10シード、製品順を回転・反転。所有する結果の生成まで計時し、全983,040呼出のキー・順序・値を計時外で照合した。件数は行数でなく呼出数。

| 製品 | 1 MiB指定 回/秒（最小–最大） | 32 MiB指定 回/秒（最小–最大） | 1 MiB 単件 p50 / p99 µs | 1 MiB 範囲 p50 / p99 µs |
|---|---:|---:|---:|---:|
| LMDB（OS管理） | 441,831（360,998–510,665） | 432,263（348,765–477,508） | 0.557 / 1.501 | 3.540 / 9.589 |
| PC 内部優先 | 144,043（134,283–157,202） | 409,329（363,034–447,839） | 3.424 / 6.972 | 10.050 / 23.824 |
| PC FIFO | 134,380（125,383–148,445） | 385,526（337,425–441,216） | 3.909 / 8.824 | 10.526 / 26.560 |
| redb | 111,908（105,466–116,905） | 122,345（103,963–142,085） | 2.164 / 4.395 | 15.097 / 32.822 |
| RocksDB | 71,819（60,835–78,812） | 90,345（75,777–101,223） | 2.783 / 12.504 | 22.123 / 68.946 |
| SQLite | 35,883（33,049–39,657） | 34,448（28,162–38,699） | 10.359 / 27.149 | 42.050 / 95.179 |

PC の内部優先は1 MiBでLMDBの約33%、32 MiBで約95%。指定したのはPCの符号化ページ予算、redb のキャッシュ、SQLite の cache_size（mmap無効）、RocksDB のブロックキャッシュ（圧縮なし）。LMDB は両列とも OS の mmap 管理。OSキャッシュやプロセス実メモリの上限は統一していない。LMDB の列間の違いは反復時の変動。登録・再開・初回読み込みは対象外。

再現は tools/bench で cargo build --locked --release --example mixed_reads、mixed_reads.cc を C++17 -O3 で RocksDB・LMDB・pthread とリンク。Linux側 TMPDIR で taskset -c 2-3 python3 -B mixed_reads.py Rust実行ファイル C++実行ファイル 新規出力.csv を実行し、gzip 圧縮後 plot_mixed_reads.py 485 で集計。

## 486. mmap と内部ページだけを保持する戦略の組み合わせ

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/34b0a95) · [生データ](measurements/register486.csv.gz) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_mixed_reads.py)

![32 MiB の単件・範囲混合読み取り](measurements/register486.svg)

§485 と同じ負荷で5製品を再測定。PC では位置指定読み取りと mmap、内部優先での全ページ格納と内部ページ限定を組み合わせた。書き込み終了後の変更されない専用ファイルに限定し、各試行で順序を回転・反転。全1,310,720回の結果が一致。いずれも温かい OS キャッシュで、マッピング作成と予熱時間は除外。

| 方式 | 1 MiB指定 回/秒（最小–最大） | 32 MiB指定 回/秒（最小–最大） | 1 MiB 単件 p50 / p99 µs | 1 MiB 範囲 p50 / p99 µs |
|---|---:|---:|---:|---:|
| LMDB（OS管理） | 431,018（314,118–521,602） | 441,365（361,824–497,712） | 0.558 / 1.463 | 3.639 / 8.112 |
| PC mmap 内部限定 | 337,580（312,768–384,179） | 330,972（293,398–378,184） | 1.323 / 2.465 | 4.236 / 7.771 |
| PC mmap 全ページ | 269,123（236,623–288,175） | 453,537（364,756–548,517） | 1.699 / 3.089 | 5.304 / 15.062 |
| PC 位置指定 内部限定 | 160,729（112,920–180,205） | 163,553（142,173–174,092） | 2.871 / 9.562 | 8.545 / 28.025 |
| PC 位置指定 全ページ | 144,946（136,050–156,247） | 443,130（380,842–519,796） | 3.383 / 8.368 | 9.923 / 26.839 |
| redb | 110,349（103,508–116,879） | 132,678（119,595–148,959） | 2.158 / 3.966 | 15.115 / 39.870 |
| RocksDB | 73,245（67,293–77,690） | 100,424（85,595–109,097） | 2.768 / 10.786 | 22.082 / 70.726 |
| SQLite | 36,694（34,031–38,704） | 35,865（33,629–38,986） | 10.141 / 25.242 | 41.374 / 91.815 |

1 MiB指定では mmap 内部限定が位置指定全ページの2.33倍、LMDB の約78%。32 MiB指定では mmap 全ページと LMDB が近く試行範囲は重なる。mmap の常駐量は指定予算外。マッピング中に外部から切り詰めや変更があり得る場合は使えない。既存の選択肢を比較し、ライブラリの既定は変更していない。再現は §485 の実行引数末尾に --mapped を追加し、集計引数を486に変更する。

## 487. Postcard の葉から範囲内の値だけを複製する

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/cbb91f5) · [生データ](measurements/register487.csv.gz) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_mixed_reads.py)

![単件だけの借用と範囲も借用する方式の比較](measurements/register487.svg)

ReadSession の BinaryValue / Postcard 向けに range_binary を追加。内部ページ限定またはキャッシュ無効の場合、葉の値を借用したままページ全体の形式・境界・順序を検証し、両端を含む範囲の値だけを所有する結果にコピーする。全ページ格納時は既存の range_cached を使う。ファイル形式は変更していない。

§485 の32 MiB、温かい OS キャッシュ、10試行、単件と32件範囲を交互に実行。全1,474,560呼出を照合。PC は内部ページのみ保持。借用単件には既存の get_binary を使用。1 MiB指定の試行別最小–最大と合算、32 MiB指定の合算を示す。

| 方式 | 1 MiB指定 回/秒（最小–最大） | 32 MiB指定 回/秒 | 1 MiB 単件 p50 / p99 µs | 1 MiB 範囲 p50 / p99 µs |
|---|---:|---:|---:|---:|
| LMDB（OS管理） | 457,655（421,253–513,074） | 455,904 | 0.527 / 1.306 | 3.624 / 6.144 |
| PC mmap 両方借用 | 356,176（278,150–428,738） | 385,906 | 1.081 / 2.323 | 4.206 / 8.886 |
| PC mmap 単件だけ借用 | 352,013（318,309–378,295） | 347,610 | 1.110 / 2.162 | 4.234 / 7.671 |
| PC mmap 全値複製 | 343,123（314,989–375,152） | 333,370 | 1.329 / 2.530 | 4.207 / 7.605 |
| PC 位置指定 両方借用 | 181,268（153,615–191,811） | 186,223 | 2.673 / 5.307 | 7.831 / 18.318 |
| PC 位置指定 全値複製 | 163,033（145,483–175,407） | 159,482 | 2.954 / 6.324 | 8.774 / 22.138 |
| redb | 111,381（102,773–117,372） | 132,160 | 2.168 / 3.998 | 15.028 / 34.777 |
| RocksDB | 75,123（69,526–80,774） | 84,439 | 2.752 / 8.514 | 22.021 / 55.070 |
| SQLite | 40,515（37,389–44,455） | 39,406 | 9.552 / 25.401 | 37.206 / 84.724 |

1 MiB指定の位置指定読み取りでは両方借用で合算が11.2%向上。mmap では単件だけ借用した場合に対して範囲も借用する効果は合算約1.2%で、範囲 p99 は悪化。ばらつきも大きく、範囲の借用単独での安定した改善は確認できない。両方借用でも LMDB の約78%。各キーのデコードと検証は繰り返している。

Lean copyLeafRange と copyLeafRanges は検証済みの葉で範囲抽出とコピーの順序を入れ替えても、複数葉にまたがる結果が等しいことを示す。Rust では空・逆順・値長0・大きな値・複数葉・マッピング解放後の所有権を確認。Aeneas 既存カーネルは再抽出一致。Postcard 自体や mmap の不変性は証明外。再現は §485 の実行引数末尾に --borrow を追加し集計引数を487に変更する。

## 488. mmap 固定版のキーと値への参照をまとめて索引化

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/c836dce) · [生データ](measurements/register488.csv.gz) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_mixed_reads.py)

![固定版索引と読み取りごとのデコードを比較](measurements/register488.svg)

Linux の mmap・Postcard 有効時に、Copy キーと BinaryValue の ReadSession から mapped_binary_index を選択できる。固定版の全ページを一度検証し、昇順キーと値を指す借用スライスを連続配置する。葉をまたぐ順序と総件数も照合し、予算不足は None、形式不正はエラー。索引はセッションの寿命に束縛され、公開ファイルの形式は変わらない。mmap の不変性・切り詰め禁止の条件は §486 と同じ。

§485 の32 MiB、単件と32件範囲を交互に実行。CPU 2–3、10試行。各製品とも結果を所有する配列に複製してから計時を終了し、全983,040回で一致した。PC の比較対象は §487 の mmap 両方借用。下表は予熱後の検索のみ。

| 方式 | 1 MiB指定 回/秒（最小–最大） | 32 MiB指定 回/秒 | 1 MiB 単件 p50 / p99 µs | 1 MiB 範囲 p50 / p99 µs |
|---|---:|---:|---:|---:|
| PC 固定版索引 | 764,484（662,436–840,677） | 700,918 | 0.390 / 1.107 | 2.023 / 3.498 |
| LMDB（OS管理） | 417,178（325,423–498,354） | 440,773 | 0.538 / 1.518 | 3.704 / 13.854 |
| PC 読むたびにデコード | 365,119（260,356–449,112） | 362,340 | 1.030 / 2.346 | 4.047 / 14.899 |
| redb | 106,428（87,817–115,337） | 132,160 | 2.190 / 7.840 | 15.007 / 46.890 |
| RocksDB | 73,978（62,816–80,968） | 84,439 | 2.766 / 12.484 | 21.956 / 68.240 |
| SQLite | 41,353（38,427–44,058） | 39,406 | 9.345 / 25.058 | 36.004 / 81.186 |

**実測**　1 MiB指定で従来比2.09倍、LMDB 比1.83倍。索引構築は中央値2.729 ms（2.565–3.004 ms）。各試行の8,192回分に構築時間を一度加えた合算は608,464回/秒。起動、マッピング作成、予熱は除外。キーとスライスの配列は24バイト×32,768件で768 KiB、ページプールは無効。両予算で索引は同一なので列間の差は変動。OS管理のページと構築中の作業領域は予算外。

**推定**　1 MiB条件の平均構築時間を、従来との1呼出あたり平均時間差で割ると約1,921回で構築費を回収する。同じ固定版を繰り返し読む場合の目安で、更新が頻繁な場合や冷えた状態の保証はない。

Lean mappedRange・mappedPoint は検証済みの葉列を平坦化した場合の範囲制限と最初の一致の保存、mappedBudget は予算判定の同値性を示す。二分探索実装やOSは証明外。Rust で未マップ、容量境界、空値、キー欠落、範囲端、更新後の旧版参照を検証。既存 Aeneas カーネルの再抽出一致。再現は §485 の実行引数末尾に --index を追加し、集計引数を488に変更する。CSV の index_ns は試行・予算ごとに一度だけ集計する。

## 489. 256 MiB の固定版に対する葉単位の疎な索引

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/3146018) · [生データ](measurements/register489.csv.gz) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_mixed_reads.py)

![256 MiB の単件・32件範囲混合検索](measurements/register489.svg)

§488 の全件索引は262,144件で6 MiBを要する。追加した mapped_leaf_index は構築時に全ページと葉間の順序・総件数を検証してから、各葉の先頭キーと位置だけを残す。今回の保持領域は **256 KiB**。get は候補の葉を一つ、visit は範囲と交わり得る葉を順にデコードする。固定版と寿命を共有し、予算不足時は None を返す。

§485 のデータ量を8倍に変更。WSL ext4、CPU 2–3、release、単件と32件範囲を交互に各4,096回予熱後、同数を計測。10シード、順序を回転・反転。PC の2方式は同一ファイルで先後を交替。計983,040呼出の結果が一致。下表は構築を除いた検索のみで、予熱後も OS キャッシュへの全データ常駐は確認していない。

| 方式 | 1 MiB指定 回/秒（最小–最大） | 32 MiB指定 回/秒 | 1 MiB 単件 p50 / p99 µs | 1 MiB 範囲 p50 / p99 µs |
|---|---:|---:|---:|---:|
| LMDB（OS管理） | 272,546（191,327–359,800） | 244,723 | 1.073 / 6.130 | 4.737 / 22.409 |
| PC 葉単位索引 | 250,003（185,951–323,863） | 234,346 | 1.561 / 6.973 | 5.081 / 24.513 |
| PC mmap 内部限定・借用 | 202,579（119,897–311,580） | 211,442 | 1.702 / 10.034 | 5.900 / 33.938 |
| redb | 80,774（45,932–105,573） | 59,721 | 3.122 / 16.581 | 15.893 / 83.511 |
| SQLite | 25,094（14,612–33,125） | 20,831 | 15.416 / 89.398 | 46.972 / 218.852 |
| RocksDB | 17,805（2,715–61,777） | 24,687 | 4.355 / 239.878 | 27.337 / 1,384.189 |

1 MiB指定で PC は内部限定方式より約23%多く処理し、LMDB の約92%。試行範囲は大きく重なる。葉索引の構築時間は中央値26.676 ms、最小20.789 ms、最大 **7,475.763 ms**。最大は初回で、これを含む構築＋検索合算は10,175回/秒まで落ちた。32 MiB指定では構築中央値24.213 ms、最大42.943 ms、合算132,898回/秒。索引サイズは両列とも同じ。差の原因をこの測定だけで特定できない。合算にマッピング作成・予熱は含まない。OS 管理のファイルページや構築時の一時メモリは予算外。

Lean sparseInterval は全体が厳密に整列し、選択区間の下限と除外する後続葉の先頭が条件を満たすとき、前後の葉を省いても範囲結果が一致することを示す。境界探索の Rust コード自体は証明外。Rust では全件索引と照合し、キーの隙間・空値・更新後の旧版保持・容量不足を検証。既存 Aeneas カーネル再抽出一致。再現は §485 の実行引数末尾に --large を追加し、集計引数を489に変更する。

## 490. 初回の索引構築で先読みを有効にし、検索時に切り替える

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/ab6f986) · [生データ](measurements/register490.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_cold_index.py)

![初回の葉索引構築にかかった時間と通常・順次の拡大図](measurements/register490.svg)

§489 の初回7.48秒に近い遅延を再現した。Linux の ReadSession::advise_mapping で、同じマッピングと借用中の索引を維持したまま先読みの指定を変更できる。今回の昇順一括ロードでは、構築時に Normal を選び、構築後に Random に切り替えると、最初から Random の場合に比べ構築中央値が **7,595 ms から96 ms** に短縮した。既存の指定や既定動作は変更していない。

| 構築時の指定 | 構築中央値 ms | 四分位範囲 ms | 最小–最大 ms | メジャーフォールト中央値 | 構築後の検索回/秒 |
|---|---:|---:|---:|---:|---:|
| Random | 7,594.8 | 6,968.8–8,192.3 | 6,475.7–8,804.0 | 66,274 | 308,085 |
| Normal | 96.3 | 86.7–129.5 | 77.2–160.1 | 2 | 322,617 |
| Sequential | 112.7 | 81.5–130.8 | 76.5–254.7 | 3 | 308,834 |

WSL2 Linux 6.18.58.1、ext4、CPU 2–3、release。各方式18回、順序を回転・反転。新しいプロセスごとに専用の合成データファイルだけを POSIX_FADV_DONTNEED の対象にし、起動前に mincore で全66,275ページの常駐数が0、終了後は全ページ常駐と確認。値合計256 MiB、疎な索引256 KiB。ホスト側やSSDのキャッシュは制御していない。

全54回で構築区間の Linux read_bytes は271,458,304バイト。読み取った量は等しく、Random ではほぼ各ページで読み込み待ちが生じた。構築計時はファイルを開きマッピングを作成した後から、全ページの検証と検索用 Random 指定まで。構築後はどの方式でも検索区間の追加 read_bytes とメジャーフォールトは0。単件と32件範囲を交互に各4,096組予熱・4,096組計測し、計442,368回の計測結果を照合した。検索回数は計測対象の呼出時間合計で算出。断片化や同じマッピングを共有する並行読者の影響は未計測。

Lean advisedReadsExact と adviceSwitch は固定ファイルに対する任意の先読み列を既存のキャッシュモデルに挿入しても同一の要求列なら読取結果が変わらないことを示す。OSの実際の先読み範囲や速度は保証しない。Rust では稼働中の全件・葉単位索引と借用値を保ったまま複数回切り替え、位置指定読み取りに戻した後も確認した。既存 Aeneas カーネル再抽出一致。再現は §485 の Rust 実行ファイルで taskset -c 2-3 python3 -B cold_index.py Rust実行ファイル 新規出力.csv を実行。集計は plot_cold_index.py。

## 491. 索引構築と検索の先読みを分け、ファイルの断片化を比較

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/8f2c3b2) · [80回の測定](measurements/register491.csv)

Linux の IndexAccess で密な索引と葉ディレクトリの構築時・検索時のヒントを個別指定できる。従来の API は維持。ヒントは同一マッピングの利用者に共有される。構築ヒント成功後は予算不足やデコード失敗でも検索ヒントを試し、最初のエラーを返す。パニック時の復元は対象外。

| ext4 の extent 数 | 構築 → 検索 | 葉索引構築中央値 ms（第1–第3四分位） | 構築時 major fault 中央値 | 検索回/s |
|---:|---|---:|---:|---:|
| 1 | Normal → Random | 148.79（120–218） | 2 | 275,139 |
| 1 | Sequential → Random | 147.98（126–196） | 3 | 265,529 |
| 1,036 | Normal → Random | 130.79（101–159） | 2 | 276,319 |
| 1,036 | Sequential → Random | 146.06（110–170） | 3 | 262,475 |

![構築時間の中央値](measurements/register491.svg)

WSL ext4、release、CPU 2–3。cold_index.py に実行ファイル、出力先、--fragmented を渡し plot_cold_index.py 491 で集計。256 MiB の値を持つ同一内容のページファイルを 256 KiB ごとのランダム順事前割り当てで複製し SHA-256 と filefrag で確認。論理順は固定。各条件20回、新規プロセス、順序を回転・反転。専用ファイルだけ DONTNEED 後、mincore で79回は常駐ゼロ、1回は66,275ページ中8ページ常駐のまま含めた。ホストキャッシュ、SSD 上の配置、更新による論理順の乱れは検証外。

構築時の読み込み中央値はいずれも271,458,304バイト。検索は予熱後の点取得と32行範囲を各4,096回、時間の合計で算出。全値を照合し各試行の入力列も一致。検索段階の追加ディスク読み込みは全条件ゼロ。四分位範囲が重なり、断片化が有利とも Sequential が常に速いとも判断できない。

Claude の提案を受け失敗順序8通りと生存中の借用を検査。Rust の fmt、Clippy、ライブラリ・関連統合・対象ドキュメントテスト通過。Lean の phaseFailure と phaseExact は同じ参照列・不変ファイル・同じ検証関数の下でエラー優先順位と成功時の結果一致を扱う。OS の挙動は仮定外。Aeneas の既存カーネル再抽出は一致し、新 API 自体の抽出は未実施。

## 492. 起動直後のランダム点検索を5エンジンで比較

[計測実装](https://github.com/YoshiakiNishimura/persist-collections/commit/a451d76) · [72試行](measurements/register492.csv)

| 方式 | 準備 ms | 1件 ms | 32件 ms | 1,024件 ms（四分位範囲） | 検索件/s | 入力 MiB |
|---|---:|---:|---:|---:|---:|---:|
| persist-collections 位置指定 | 0.47 | 1.21 | 17.11 | 385.39（338–413） | 2,593 | 65.26 |
| persist-collections mmap・枝キャッシュ | 0.51 | 1.48 | 26.26 | 634.17（571–818） | 1,512 | 18.73 |
| SQLite | 0.79 | 3.99 | 74.14 | 1,373.88（1,238–1,566） | 709 | 62.27 |
| LMDB | 0.74 | 14.76 | 118.09 | 214.22（211–220） | 4,702 | 342.87 |
| redb | 2.32 | 3.06 | 14.57 | 255.90（236–269） | 4,089 | 7.13 |
| RocksDB | 17.00 | 17.25 | 22.36 | 189.92（171–222） | 5,493 | 9.21 |

![起動と点検索の合計時間、列ごとに別尺度](measurements/register492.svg)

WSL ext4、CPU 2–3、単一読者。各方式12回、順序を回転・反転。Claude の提案で準備と検索を分離。件数列はDBオープン・読取準備と先頭N件の呼び出し時間の和の中央値。プロセス起動、検算、終了は除外。件/s は全試行の検索時間のみで算出。入力は子プロセス全体の Linux ru_inblock × 512 の中央値。準備には範囲検索用の準備も含む。各プロセス前に専用ファイルを同期して DONTNEED を要求。常駐ゼロは未確認でホストキャッシュも残り得る。12回なので裾の推定は避けた。

262,144件 × 1 KiB、8バイト昇順キー。同じ重複なし乱数列で全値を照合。キャッシュ指定は1 MiB（LMDB はOS管理、プロセス全体の制限なし）。SQLite は WITHOUT ROWID・WAL・mmap無効、RocksDB は圧縮なし・LRU、PC 位置指定は全ページ対象、mmap は Random・枝のみ・借用デコード。後者は複数要因が異なる。全件事前索引は両者とも使わない。

1件では位置指定が最短。1,024件では RocksDB の約2倍の時間と約7倍の入力。mmap では major fault 中央値4,793回。次は葉サイズと読み方を分けて測る。今回は計測器だけを変更し、ライブラリとLean・Aeneas対象は491節のまま。Rust例の Clippy とテストビルド通過（例の単体テストは0件）。

再現は485節と同じ release と C++17 -O3 の実行ファイルを使い、WSL側 TMPDIR で taskset -c 2-3 python3 startup_points.py Rust実行ファイル C++実行ファイル measurements/register492.csv（新規出力）、python3 plot_startup_points.py。

## 493. ランダム点検索で葉のバイト予算をOSページサイズに合わせる

[計測実装](https://github.com/YoshiakiNishimura/persist-collections/commit/f898832) · [72試行](measurements/register493.csv)

| 読み方 | 葉予算 | 準備＋1,024件 ms 中央値（四分位範囲） | 検索件/s | 入力 MiB | major fault |
|---|---|---:|---:|---:|---:|
| 位置指定・全ページキャッシュ | 既定 | 358.66（315–486） | 2,646 | 19.55 | 0 |
| 同上 | OSページ | 261.94（232–295） | 3,835 | 7.59 | 0 |
| 位置指定・枝のみ | 既定 | 349.66（316–480） | 2,510 | 19.55 | 0 |
| 同上 | OSページ | 263.86（250–284） | 3,795 | 7.58 | 0 |
| mmap・枝のみ | 既定 | 676.87（656–758） | 1,403 | 18.73 | 4,793 |
| 同上 | OSページ | 262.44（241–311） | 3,460 | 7.06 | 1,806 |

![葉予算と読み方別の起動直後の点検索](measurements/register493.svg)

Claude の提案に沿い全方式に Random を指定。Linux の mmap.PAGESIZE（今回4,096バイト）を load_sorted_with_leaf_budget に渡した。葉の開始位置は詰めたまま。ページファイルは271,460,013から274,282,237バイトへ約1.04%増えた。位置指定・全ページで時間は27%短縮、mmap で61%短縮。mmap のフォールト減少と整合するが、木の高さやファイル配置も変わり得る。更新・範囲検索への効果は未測定。既定値は維持した。

492節の全キー列と照合し各回1,024件の値を検算。WSL ext4、CPU 2–3、各12回、順序を回転・反転。各プロセス前に専用ファイルを同期し DONTNEED、主ページファイルの常駐ゼロを mincore で全回確認。ホストキャッシュは制御外。集計は492節と同じ。先読み指定と実行時期が異なるため492節との直接比較は避ける。

再現は492節のRust release例とWSL側 TMPDIR で taskset -c 2-3 python3 -B leaf_points.py Rust実行ファイル measurements/register493.csv（新規出力）、python3 plot_startup_points.py 493。例の Clippy・テストビルドと関連統合151件通過、4件無効。計測器のみ変更。491節からライブラリ・Lean・検証対象に差分なし。既存Aeneas再抽出物の一致を再確認した。

## 494. 葉の境界またぎをなくすと、時間と容量はどう変わるか

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/a8eec25) · [128試行](measurements/register494.csv)

| 配置 | ページファイル MiB | 境界またぎ葉数 | 位置指定 ms（四分位範囲） | mmap ms（四分位範囲） | 位置指定 / mmap 件毎秒 | mmap major fault |
|---|---:|---:|---:|---:|---:|---:|
| 詰める | 261.58 | 66,496 | 250.20（225–288） | 217.71（202–244） | 4,068 / 4,396 | 1,803 |
| 追加上限16 MiB | 277.58 | 60,455 | 225.37（194–256） | 208.96（186–243） | 4,457 / 4,606 | 1,656 |
| 追加上限32 MiB | 293.59 | 56,371 | 245.05（224–290） | 220.27（189–242） | 3,852 / 4,619 | 1,641.5 |
| 全葉を境界内に配置 | 513.76 | 0 | 185.49（175–203） | 194.09（170–217） | 5,353 / 5,158 | 1,440.5 |

![葉の配置による容量と検索時間の比較](measurements/register494.svg)

全葉を境界内に収めると位置指定の準備＋1,024件の中央値は26%短縮、入力中央値は7.55から5.63 MiB、試行ごとの単件p99の中央値は804から529 µsになった。一方ファイル長は96%増えた。上限と速度の関係は単調でなく、既定設定は維持する。葉以外のリンクの符号化長も変わり得るためファイル長の差とパディング量は区別する。物理占有量は未測定。

Claude の提案で4配置とも全262,144件を再読・検算。get_binary_with_span で長さヘッダー込みの葉範囲を列挙し、昇順・非重複と葉数131,072の一致を確認。4,096バイトのOSページを葉予算と境界に使用。上限付きでは符号化した葉サイズの1/16、1/8をそれぞれ積み立て、値総量256 MiBの同じ比率を総額上限にした。

493節と同じWSL ext4、CPU 2–3、枝キャッシュ1 MiB、Random、借用デコード。8条件を回転・反転し各16回、毎回別プロセス。主ページファイルの常駐ゼロを確認、ホスト側は未制御。各回1,024件の同一キー列・値を照合。中央値は準備込み、件毎秒は検索時間のみで合算。493節の leaf_points.py に --placement を追加し plot_placement.py で集計。例のClippyとテストビルド通過（単体テスト0件）。測定後に監査用除算の非ゼロ型を直接使用するよう修正。ライブラリ・Lean・Aeneas対象の変更なし。

## 495. 葉の充填率を上げ、境界内配置の容量増加を抑える

[実装と証明](https://github.com/YoshiakiNishimura/persist-collections/commit/fa040e2) · [構築32回](measurements/register495-build.csv) · [検索128回](measurements/register495.csv)

| 分割・配置 | 葉数 | ファイル MiB | バイト/行 | 構築 ms | 位置指定 ms（四分位範囲） | mmap ms（四分位範囲） | 位置指定 / mmap 件毎秒 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 二分・詰める | 131,072 | 261.58 | 1,046 | 432.64 | 346.44（261–410） | 260.70（238–318） | 2,979 / 3,628 |
| 二分・境界内 | 131,072 | 513.76 | 2,055 | 788.90 | 203.13（186–214） | 201.45（191–248） | 4,873 / 4,336 |
| 予測・詰める | 87,382 | 260.55 | 1,042 | 472.95 | 284.10（268–306） | 291.02（269–309） | 3,291 / 3,314 |
| 予測・境界内 | 87,382 | 342.49 | 1,370 | 504.31 | 212.69（178–230） | 196.38（182–249） | 4,894 / 4,524 |

![二分と予測、詰める配置と境界内配置の比較](measurements/register495.svg)

境界内配置のまま既存の with_predicted_leaf_budget を使うと平均2行から約3行に増え、ファイル長は33%減少、構築中央値は36%短縮。検索の四分位範囲は重なる。mmap の単件p99の試行中央値は537から752 µsへ悪化した。予測・詰める配置よりなお約31%大きいため、既定設定は維持した。

Claude の提案に沿い分割と配置の2要因を分離。構築は毎回新規ディレクトリで起動から終了まで各8回、順序を回転・反転。Linux wait4 の出力ブロック換算中央値は表順に261.59、513.77、260.56、342.50 MiB、最大RSSの中央値は全条件20.17 MiB（起動時を含む）。物理SSDの書込量は未測定。検索用は別途構築し全値・葉範囲を検査。境界内の2条件はともに境界またぎゼロ。494節と同じWSL ext4、CPU 2–3、主ファイル常駐ゼロ、各16回、準備＋1,024件の中央値と検索のみの合算速度。ホストキャッシュは制御外。

再現は494節の --placement を --packing に変え、計測CSVと末尾 .build のファイルをそれぞれ register495.csv、register495-build.csv として measurements に配置し plot_placement.py 495 を実行。Lean の packingReadEquivalence は非空チャンクの二分と同じ入力に対する成功した予測分割で、順序通り平坦化した行列に任意の読み取り関数を適用した結果が等しいと示す。実ファイルのデコードはこの定理の対象外。既存Aeneasカーネル再抽出一致。
Rust の fmt、Clippy、ライブラリ・関連統合・対象ドキュメントテストと Lean ビルドが通過。

## 496. 予測分割・境界内配置を5エンジンの起動直後の点検索で再比較

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/571a6b5) · [128試行](measurements/register496.csv)

| 方式 | 準備＋1件 ms | 32件 ms | 1,024件 ms（四分位範囲） | 検索件/s | 単件p99 µs | 入力 MiB | ファイル MiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| PC 従来 | 1.33 | 14.81 | 355.68（343–365） | 2,734 | 838 | 65.11 | 258.88 |
| PC 予測・位置指定 | 1.24 | 12.31 | 190.97（177–226） | 4,873 | 544 | 5.13 | 342.49 |
| PC 予測・mmap | 1.46 | 13.26 | 204.39（178–232） | 4,928 | 617 | 5.13 | 342.49 |
| SQLite WITHOUT ROWID | 4.67 | 80.07 | 1,475.60（1,422–1,636） | 650 | 6,074 | 62.65 | 1,170.29 |
| LMDB 通常 | 15.81 | 110.76 | 209.78（205–219） | 4,781 | 4,710 | 342.87 | 342.88 |
| LMDB 先読み抑制 | 1.56 | 10.74 | 201.90（181–264） | 4,698 | 509 | 5.48 | 342.88 |
| redb | 4.20 | 15.71 | 249.06（237–315） | 3,536 | 661 | 7.13 | 539.44 |
| RocksDB | 32.14 | 38.09 | 208.07（196–236） | 5,502 | 403 | 9.21 | 261.97 |

![起動直後の点検索、列ごとに独立した目盛り](measurements/register496.svg)

PC（persist-collections）の位置指定は従来比で準備込み1,024件の中央値が46%短縮、入力は92%減、ファイル長は32%増。LMDB・RocksDBとは四分位範囲が重なる。RocksDB は準備中央値31.8 msを要したが、準備を除く処理量と単件p99で優位。SQLite のファイル長が突出しており、この表構成の結果をSQLite全般に当てはめられない。

492節と同じWSL ext4・CPU 2–3、値256 MiB、重複なしの同一キー列・全値検算。各16回、新規プロセスで順序を回転・反転。Claude の提案を受け専用ファイルを同期・DONTNEED 後に各ファイルの常駐ゼロを mincore で確認。ホストキャッシュは未制御。PC 従来は492節の位置指定、予測は495節の境界内配置・枝キャッシュ・Random・借用デコード。LMDB は同じファイルで MDB_NORDAHEAD の有無を比較。他は492節の設定を維持し、全エンジンの先読みは統一していない。

各件数列は準備＋呼出時間合計の中央値、件/s は呼出時間のみの合算、p99は各試行の1,024件中昇順1,014番目の中央値。入力はプロセス全体の ru_inblock 換算、ファイルは起動直前のディレクトリ内の論理長合計。RSSは起動時を含みキャッシュ専用量ではない。492節の手順で両計測器を再ビルドし startup_points.py に --optimized を追加、plot_startup_points.py 496 で集計。Rust例のClippy・テストビルド通過（単体テスト0件）。今回の変更は比較器のみ、495節で検証したRustライブラリ・Lean・Aeneas対象に差分なし。

## 497. SQLite の表構成とページサイズを変えて比較する

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/1350f80) · [72試行](measurements/register497.csv) · [dbstat 内訳](measurements/register497-layout.csv)

| 方式 | 準備＋1件 ms | 準備＋1,024件 ms（四分位範囲） | 検索件/s | 単件p99 µs | 入力 MiB | ファイル MiB |
|---|---:|---:|---:|---:|---:|---:|
| PC 従来 | 1.47 | 408.13（374–513） | 2,261 | 1,245 | 65.26 | 258.88 |
| PC 予測・位置指定 4 KiB | 1.21 | 263.46（237–293） | 3,858 | 1,471 | 5.13 | 342.49 |
| SQLite WITHOUT ROWID 4 KiB | 5.05 | 1,449.73（1,381–1,616） | 685 | 5,714 | 76.28 | 1,152.02 |
| SQLite WITHOUT ROWID 8 KiB | 1.89 | 448.84（400–583） | 2,127 | 1,798 | 22.24 | 292.63 |
| SQLite rowid 4 KiB | 1.77 | 291.97（248–382） | 3,067 | 1,100 | 8.59 | 346.44 |
| SQLite rowid 8 KiB | 1.65 | 230.16（210–247） | 4,018 | 648 | 12.80 | 297.20 |

![SQLiteの表構成とページサイズ別の検索時間](measurements/register497.svg)

前節の SQLite の大きな差は表構成に依存した。4 KiB の WITHOUT ROWID では全262,144行と同数のオーバーフローページがあり、その未使用部分だけで929,300,480バイトに達した。他の3構成ではゼロ。全構成で空きページ数はゼロ。最速の rowid 8 KiB は PC 予測より1,024件の中央値が約13%短く、単件p99と容量でも優位。四分位範囲は一部重なる。1件の起動込みでは PC 予測が最短だった。

Claude の提案で SQLite は同じ8バイト BLOB 主キーと1 KiB値を昇順に投入し、VACUUM と WAL チェックポイント後に全行を照合。rowid 表は別途主キーの一意索引を含む。OSページの1倍と2倍を使い実際のページサイズを確認。WAL、FULL、キャッシュ1 MiB、mmap無効を固定。SQLiteの準備にはページサイズ確認も含む。PC は496節の2構成で再測定。WSL ext4、CPU 2–3、各12回、順序を回転・反転。各試行前に専用ファイルの常駐ゼロを確認し、同じ1,024件を検算。集計・キャッシュの限界は496節と同じ。稼働中の実データには触れていない。

496節の --optimized を --sqlite に変更し、出力と末尾 .layout を measurements/register497.csv と register497-layout.csv に配置して plot_startup_points.py 497 で集計。Python の SQLite は dbstat 対応が必要。Rust例の Clippy とテストビルド通過（単体テスト0件）。計測器のみ変更、495節のライブラリ・Lean・Aeneas対象は不変。

## 498. OSページの1・2・4倍を葉の予算と配置境界に使う

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/10d60fa) · [128試行](measurements/register498.csv) · [葉の監査](measurements/register498-leaves.csv) · [SQLite配置](measurements/register498-layout.csv)

| 方式 | 準備＋1,024件 ms（四分位範囲） | 検索件/s | 単件p99 µs | 入力 MiB | ファイル MiB |
|---|---:|---:|---:|---:|---:|
| PC 従来 | 369.78（352–426） | 2,594 | 874 | 65.11 | 258.88 |
| SQLite rowid 8 KiB | 213.74（200–245） | 4,530 | 561 | 12.80 | 297.20 |
| PC 位置指定 4 KiB | 165.71（143–177） | 5,791 | 472 | 5.13 | 342.49 |
| PC 位置指定 8 KiB | 257.33（243–297） | 3,709 | 613 | 8.41 | 293.07 |
| PC 位置指定 16 KiB | 294.53（284–318） | 3,323 | 665 | 15.83 | 273.31 |
| PC mmap 4 KiB | 169.73（145–180） | 5,886 | 443 | 5.13 | 342.49 |
| PC mmap 8 KiB | 270.10（240–302） | 3,702 | 566 | 8.41 | 293.07 |
| PC mmap 16 KiB | 505.25（454–540） | 2,028 | 1,014 | 15.83 | 273.31 |

![各配置とSQLiteの検索時間](measurements/register498.svg)

今回の位置指定4 KiBはSQLiteより中央値が22%短いが、497節では順位が逆転した。WSLでの別実行を含めた一貫した優位性は未確認。8 KiBではSQLiteより小さいファイルで検索時間が20%長かった。

Claude の提案に沿って全行を再読し、長さヘッダーを含む葉範囲が指定境界をまたがないことを確認。葉数は順に87,382、37,450、17,478、先頭キー取得直後のキャッシュ内の枝は5、4、4。葉が大きいほど入力が増え、mmap の major fault 中央値も1,311、2,151、4,051回に増えた。位置指定は最初の読み込み上限が4 KiBのため、大きな葉では追加読み込みが必要。追加呼び出しの時間寄与は未分離。

WSL ext4、CPU 2–3、予測分割、枝キャッシュ1 MiB、Random、借用デコード。各16回、順序を回転・反転。専用ファイルの常駐ゼロを確認、ホストは未制御。497節の --sqlite を --units に変更。出力と末尾 .leaves、.layout を measurements/register498.csv、register498-leaves.csv、register498-layout.csv として plot_startup_points.py 498 で集計。件/s は準備を除く合算、p99 は各試行の値の中央値。Rust例のClippy・テストビルド通過（単体テスト0件）。計測器のみ変更し495節で検証したライブラリ・Lean・Aeneas対象に差分なし。

## 499. 大きな葉の追加読み込みをセッション単位の再利用バッファで削減

[実装と Lean](https://github.com/YoshiakiNishimura/persist-collections/commit/47587d3) · [128試行](measurements/register499.csv) · [別測定の呼出数](measurements/register499-calls.csv) · [葉](measurements/register499-leaves.csv) · [SQLite](measurements/register499-layout.csv)

| 位置指定方式 | 準備＋1,024件 ms（四分位範囲） | 検索件/s | 単件p99 µs | 入力 MiB | pread64 回 |
|---|---:|---:|---:|---:|---:|
| 4 KiB 標準 | 167.72（152–189） | 6,089 | 479 | 5.13 | — |
| 8 KiB 標準 | 267.00（249–295） | 3,715 | 609 | 8.41 | 3,098 |
| 8 KiB 再利用 | 166.02（144–177） | 6,085 | 423 | 8.41 | 2,074 |
| 16 KiB 標準 | 282.57（266–302） | 3,569 | 577 | 15.83 | 2,843 |
| 16 KiB 再利用 | 168.00（165–183） | 5,853 | 424 | 15.83 | 1,819 |
| SQLite rowid 8 KiB | 201.79（189–217） | 4,838 | 550 | 12.80 | — |

![同じファイルでの読み込み戦略比較](measurements/register499.svg)

位置指定の時間は8 KiBで38%、16 KiBで41%短縮。入力中央値は各対で同じ。Claude の提案に従い計時と独立に予熱後の同じキー列（seed 492）を strace で1回ずつ集計すると、プロセス全体の pread64 が両方で1,024回減った。割り当ても変わるため時間差の全てを呼び出し回数には帰せない。8 KiB のファイル長293.07 MiB、16 KiB は273.31 MiB。後者は読取量が多く、温まった環境や連続アクセスは別途評価する。

Unix の ReadSession::configure_aligned_reads(unit, budget) に配置単位と許容バイト数を指定。境界指定付きの探索で単位に整列したキャッシュミスだけ初回の読み込みを広げる。枝も対象。従来経路が既定で mmap はバイパスする。バッファはキャッシュとは別にセッションごとに確保し、不適な単位・予算超過・予約失敗時は無効化。短い読み込みでは不足分を補い、破損や未完了はエラーを返す。先読みした隣のレコードはデコードしない。

498節と同じWSL ext4、CPU 2–3、各16回、全キー列・値と常駐ゼロを確認。ホストキャッシュ未制御。--units を --scratch に変え、PATH に strace を用意。出力末尾 .pos_2 等から pread64 回数を抽出、図は plot_startup_points.py 499。検索件/sは準備を除く合算。

Lean の bufferedPayloadExact と alignedDecodeExact は検証済み長さと不変の同一バイト列から不足分を読める条件で、初回取得量によらず同じペイロードを復元することを示す。OS・Rust実装全体の証明は対象外。既存 Aeneas カーネル再抽出一致。Rustでは予算・過大値・切替・切り詰め・残留バイトを検査。追加テストの再ビルドと重なった初回は子プロセスを使う10件がファイル未検出で失敗。単独再実行は325件成功・5件無効。関連統合・対象ドキュメントテスト、fmt、Clippy 通過。

## 500. 予熱後の点検索はアクセス順でどう変わるか

[実装](https://github.com/YoshiakiNishimura/persist-collections/commit/dc75e9e) · [200試行](measurements/register500.csv)

処理量は毎秒百万件、各条件10回の中央値。右端は全シャッフル時の単件p99の中央値。

| 方式 | 昇順 | 50%入替 | 90%入替 | 全シャッフル（四分位範囲） | p99 µs |
|---|---:|---:|---:|---:|---:|
| PC 従来 | 3.109 | 0.480 | 0.288 | 0.259（0.249–0.283） | 10.66 |
| PC 位置指定 | 1.166 | 0.809 | 0.657 | 0.646（0.571–0.661） | 3.31 |
| PC 位置指定＋再利用 | 1.781 | 1.109 | 0.838 | 0.827（0.746–0.861） | 2.27 |
| PC mmap | 3.038 | 1.735 | 1.396 | 1.410（1.355–1.447） | 1.61 |
| SQLite rowid | 1.436 | 0.630 | 0.447 | 0.434（0.391–0.459） | 4.42 |

![32MiBの同一キー集合で比較](measurements/register500.svg)

499節の再利用バッファは同じ位置指定に対し昇順で53%、全シャッフルで28%処理量が増えた。予熱後の全シャッフルでは mmap が再利用の約1.7倍。昇順では全ページをキャッシュする従来方式と mmap の四分位範囲が重なる。499節とは作業集合と検索件数も異なるため、自動切替の閾値は未決定。

Claude の提案を受け、各試行で256 MiBの値から連続32,768件（32 MiB）を選び、指定比率の位置だけをシャッフル。同じキー集合と各条件内の同一順序を照合。全て単件取得で、範囲APIや更新は含まない。各プロセスで同じ列を1回予熱し、2周目の呼び出し時間のみを合算。両周の全値を検算。計測中の read_bytes 増分と major fault は全試行ゼロ。CPU時間列は起動・予熱・出力込み。

WSL ext4、CPU 2–3、release、方式順を回転・反転。従来は既定の葉と全ページキャッシュ。他のPCは同一の8 KiB予測・境界内配置、枝キャッシュと借用デコード、Random。SQLite は497節の rowid 8 KiB。キャッシュ指定1 MiB、再利用は別枠8 KiB。OSキャッシュは制限していない。mmap は専用の不変ファイル上で使用。

499節と同じRust例を再ビルドし taskset -c 2-3 python3 -B warm_points.py Rust実行ファイル measurements/register500.csv、python3 plot_warm_points.py で再現。例のClippyとテストビルド通過（単体テスト0件）。計測器のみ変更。499節のライブラリ・Lean・Aeneas対象に差分なし。

## 501. 同じ固定版で位置指定と mmap のバッチを切り替える

[実装と Lean](https://github.com/YoshiakiNishimura/persist-collections/commit/c95117b) · [36プロセス・108区間](measurements/register501.csv)

| 方式 | 初回 ms | 2周目 ms | 3周目 ms | 3周目 件/s | mmap 選択バッチ数（各周128中） |
|---|---:|---:|---:|---:|---:|
| 位置指定＋再利用 | 700.63（668–784） | 53.82（52–57） | 52.49（51–54） | 618,158 | 0 / 0 / 0 |
| mmap 固定 | 1,098.65（1,017–1,149） | 21.64（21–23） | 22.54（21–23） | 1,462,305 | 128 / 128 / 128 |
| 適応型 | 709.57（688–739） | 36.23（35–38） | 28.15（27–29） | 1,163,976 | 0 / 88 / 112 |

![同じキー列の反復、周ごとに別尺度](measurements/register501.svg)

初回の適応型は固定 mmap より35%短く、3周目は固定位置指定より46%短い。3周目でも固定 mmap より25%長く、比較用の試行にはコストがある。初回の mmap 固定は major fault 中央値9,382回。各方式の初回入力中央値は38,428,672バイト、2・3周目はゼロ。

Claude の提案に沿い Linux の adaptive_binary_batch は既存の固定マッピングだけを使用。最初の map_committed の安全条件は位置指定に切り替えた区間も継続する。非空の低温バッチやマッピングなしでは位置指定に戻し履歴をリセット。予熱後は共通 Controller を使う PairedLatency が隣接する実要求の時間を比較する。旧 AdaptivePrefetch 名は維持。今回は呼び出し側が初回を低温、以後を予熱済みと指定した。常駐の自動検出は未実装。

WSL ext4、CPU 2–3、各12回、順序を回転・反転。8 KiB予測・境界内配置、枝キャッシュ1 MiB、位置指定には8 KiB再利用バッファ。各開始時に主ファイルの常駐ゼロを確認。ホストは未制御。32,768件を同じ順にシャッフルして3周、256件単位で全値照合。8バッチ周期、切替費用設定0。バッチ呼出時間合計の中央値（四分位範囲）、件/sは合算。オープン・照合は除外。500節と同じビルドで taskset -c 2-3 python3 -B paired_reads.py Rust実行ファイル measurements/register501.csv、python3 plot_paired_reads.py。

Lean の pairedReadsExact は検証済みの同一バイト列に対し予熱・マッピング有無・選択が任意に変化しても復号列が一致することを示す。OSの障害や選択コストの最適性は対象外。Rustは重複・不在・切替・解除を検査。fmt、Clippy、ライブラリ・関連統合・対象ドキュメントテスト、Leanビルド通過。既存 Aeneas カーネル再抽出一致。新しいAPI自体は未抽出。

## 502. スレッドのI/O観測で予熱を推定し、未訪問のキー範囲に移る

[実装とLean](https://github.com/YoshiakiNishimura/persist-collections/commit/e898104) · [32プロセス・160区間](measurements/register502.csv)

| 方式 | A初回 ms | A再読 ms | A再々読 ms | B初回 ms（四分位範囲） | B再読 ms | B再読 件/s |
|---|---:|---:|---:|---:|---:|---:|
| 位置指定＋再利用 | 778.16 | 52.25 | 54.29 | 753.78（716–771） | 56.02 | 590,544 |
| mmap 固定 | 1,107.80 | 22.15 | 23.12 | 1,138.59（1,104–1,182） | 23.38 | 1,381,406 |
| 呼び出し側が予熱を指定 | 737.81 | 36.51 | 29.66 | 760.23（728–835） | 35.68 | 925,239 |
| 観測で自動判定 | 660.41 | 29.87 | 30.69 | 731.20（706–752） | 30.87 | 1,044,752 |

![未訪問範囲への移行前後の時間](measurements/register502.svg)

自動判定には範囲の変更を通知していない。B初回の時間は固定 mmap より36%短く、位置指定との四分位範囲は重なる。B再読では位置指定より45%短い一方、固定 mmap より32%長い。B初回の major fault 中央値は自動521回、固定 mmap 9,382回、位置指定0回。最初のバッチで変化を事前に察知できるわけではない。

Linux の observed_binary_batch と ReadHeat を追加。Claude の助言を受け、他スレッドの影響を避けるため /proc/thread-self/io の read_bytes と /proc/thread-self/stat の majflt をバッチ前後で取得。今回は両方不変のバッチが2回続くと比較を許可。カウンター変化、取得失敗、検索エラー、マッピングなしで履歴を破棄する。既存の固定マッピングだけを使い、安全条件は501節と同じ。スレッドへのI/O帰属や先読みに依存する推定であり、常駐保証はない。既知の変更時は reset が使える。

A・Bは131,072キー離れた各32,768件。同じシャッフル順で全値を照合。各初回の入力中央値は38,428,672バイト、再読はゼロ。B初回でも後半はキャッシュに載り得るため、各周の区分をバッチごとの正解ラベルには使っていない。501節と同じWSL ext4、CPU 2–3、各8回、順序を回転・反転。時間は観測を含むバッチ呼出合計の中央値、件/sは合算。paired_reads.py に --shift を追加し plot_observed_reads.py で集計。

Rustでは連続観測、欠測、カウンター減少、明示リセット、マッピング解除を検査。fmt、Clippy、ライブラリ・関連統合・対象ドキュメントテスト、Leanビルド通過。heatReadsExact は任意の観測列でも同一固定版の検証済みバイト列から得る復号結果が等しいことを示す。観測の精度やOSは証明対象外。既存Aeneasカーネル再抽出一致。新APIは未抽出。

## 503. 位置指定の範囲取得にもバッファを再利用し、5エンジンで比較

[実装とLean](https://github.com/YoshiakiNishimura/persist-collections/commit/3c3f314) · [98試行の幅別集計](measurements/register503.csv)

時間は各試行の平均を14回で中央値にした値（µs）。右端は32行範囲の合算処理量。

| 方式 | 点取得 | 8行 | 32行（四分位範囲） | 128行 | 32回の点取得 | 32行範囲/秒 |
|---|---:|---:|---:|---:|---:|---:|
| PC 位置指定・従来の範囲取得 | 1.02 | 2.95 | 7.40（7.02–7.57） | 31.42 | 18.49 | 135,550 |
| PC 位置指定・再利用 | 0.93 | 1.96 | 5.17（5.14–5.68） | 22.70 | 18.14 | 187,633 |
| PC mmap | 0.42 | 1.26 | 3.04（2.90–3.53） | 13.95 | 8.17 | 310,301 |
| SQLite rowid | 1.69 | 3.64 | 9.35（9.04–10.25） | 38.29 | 21.25 | 102,720 |
| redb | 1.33 | 3.44 | 10.47（9.76–10.85） | 46.90 | 16.63 | 95,152 |
| RocksDB | 2.11 | 6.48 | 18.87（17.98–19.50） | 81.91 | 37.80 | 52,237 |
| LMDB | 0.47 | 1.02 | 3.15（2.91–3.45） | 13.75 | 7.40 | 310,528 |

![予熱した混合検索で各幅を比較](measurements/register503.svg)

従来の range_binary は先頭512バイトを読み、大きい葉では追加読み込みが生じる。Unix の range_binary_with_boundary は499節の configure_aligned_reads で設定したバッファを整列したページで使える。32行の時間は30%短縮し、試行ごとのp99中央値は17.51から11.30 µsに改善。点取得の経路は両者で同じ。mmap と LMDB の32行処理量はほぼ同じで、8行ではLMDBが速い。

Claude の提案で幅と取得方法を変更。各試行で同一の512開始キーを使い、点・8行・32行・128行・連続32点を開始キーごとに順序を回転して実行。32点は個別呼出と結果の連結を含む。全て所有値で全キー・内容・順序を検算。各プロセスで同じ列を1周予熱し2周目を測定。幅間でキャッシュを共有する混合負荷であり、独立した初回性能は未測定。方式順は回転・反転。CSVのcode 0は連続32点。

WSL ext4、CPU 2–3、単一読者、256 MiB値、キャッシュ指定1 MiB（LMDBはOS管理）。PCは8 KiB予測・境界内配置、枝キャッシュ、Random、借用デコード。SQLiteは497節の8 KiB rowid、他は496節の通常設定。RustとC++の割当・API差を含む。496節と同様に両実行ファイルを再ビルドし taskset -c 2-3 python3 -B range_sweep.py Rust実行ファイル C++実行ファイル measurements/register503.csv、python3 plot_range_sweep.py で再現。

Lean の alignedRangeExact は同一の順序付き葉列と検証済み長さを前提に、初回取得量を葉ごとに変えても復号後の条件抽出で順序と重複度が保たれることを示す。Rust の木の経路自体を再抽出した証明ではない。既存 Aeneas カーネル再抽出一致。fmt、Clippy、ライブラリ・関連統合・対象ドキュメントテスト、Lean ビルド通過。

## 504. 初回の32行範囲検索で連続読み込みが効かない条件

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/40f0fdd) · [162試行](measurements/register504.csv) · [独立した呼出計測](measurements/register504-calls.csv)

| 方式 | 32行 µs（四分位範囲） | 範囲/秒 | p99 µs | 入力 MiB | pread64 回 |
|---|---:|---:|---:|---:|---:|
| PC 8 KiB再利用 | 814（754–940） | 1,178 | 1,479 | 5.80 | 984 |
| PC mmap | 1,459（1,251–1,604） | 671 | 3,019 | 5.80 | 8 |
| PC 連続32 KiB | 1,255（1,116–1,309） | 792 | 2,238 | 5.80 | 1,672 |
| PC 連続128 KiB | 1,265（1,155–1,531） | 748 | 2,189 | 5.80 | 1,672 |
| PC 連続512 KiB | 1,267（1,079–1,597） | 771 | 2,105 | 5.80 | 1,672 |
| SQLite rowid | 709（685–753） | 1,298 | 1,289 | 44.45 | 937 |
| redb | 764（684–825） | 1,264 | 1,486 | 36.81 | 1,737 |
| RocksDB | 1,286（1,046–1,398） | 770 | 2,261 | 6.54 | 1,161 |
| LMDB | 1,175（1,126–1,249） | 829 | 4,983 | 310.85 | 4 |

![初回の範囲検索と入力](measurements/register504.svg)

PCの最短は位置指定の再利用で、SQLiteより約15%長い。既存の try_visit_range_cached は葉の終端と次のリンク先の一致で連続性を判定する。8 KiB境界まで余白を置いた配置では一致しにくく、幅を16倍にしても呼出回数が同じだった。デコード経路も異なるため速度差の全てを余白に帰せない。次は実際のリンクを保ったまま、余白を含む隣接判定を比較する。

Claude の提案で32件単位の重複しない129区間を同じ順で読み、全キー・値を照合。新規プロセスごとに専用ファイルを同期、DONTNEED 後に全ファイルの常駐ゼロを確認。最初の1回は別記録し、残り128回の平均を18試行で中央値にした。p99は各試行の分位点の中央値、範囲/秒は合算。区間は別でも枝や先読みの効果は残る。ホストキャッシュは未制御。入力はプロセス全体の ru_inblock 換算、呼出はseed 504の別試行で起動込み。mmap のページフォールトは pread64 に含まれない。

503節と同じWSL ext4、CPU 2–3、256 MiB、単一読者、方式順を回転・反転。PCはRandom、他は503節の設定。連続読み込みは固定窓、二次窓なし。503節の両実行ファイルを再ビルドし strace をPATHに置き range_sweep.py に --cold を追加。末尾が方式名の各出力から pread64 回数を集計し plot_cold_ranges.py で作図。Rust例のClippy・テストビルド通過（単体テスト0件）。計測器のみ変更し503節のライブラリ・Lean・Aeneas対象は不変。

## 505. 境界の余白を考慮して連続読み込みを再開する

[実装とLean](https://github.com/YoshiakiNishimura/persist-collections/commit/7903926) · [128試行](measurements/register505.csv) · [独立した呼出計測](measurements/register505-calls.csv)

| 方式 | 32行 µs（四分位範囲） | 範囲/秒 | p99 µs | 入力 MiB | pread64 回 |
|---|---:|---:|---:|---:|---:|
| PC 8 KiB再利用 | 816（742–880） | 1,206 | 1,482 | 5.79 | 984 |
| SQLite rowid 8 KiB | 691（668–729） | 1,414 | 1,208 | 44.47 | 937 |
| 32 KiB 従来 | 1,111（1,040–1,348） | 811 | 2,004 | 5.80 | 1,672 |
| 32 KiB 境界指定 | 571（482–656） | 1,713 | 1,086 | 7.00 | 715 |
| 128 KiB 従来 | 1,260（1,156–1,365） | 787 | 2,416 | 5.80 | 1,672 |
| 128 KiB 境界指定 | 607（585–632） | 1,639 | 1,059 | 17.21 | 661 |
| 512 KiB 従来 | 1,254（1,126–1,371） | 797 | 2,069 | 5.80 | 1,672 |
| 512 KiB 境界指定 | 834（794–855） | 1,174 | 1,435 | 60.04 | 661 |

![余白を考慮した場合の時間と入力](measurements/register505.svg)

32 KiB窓では時間が49%短縮し、別測定の呼出数が57%減った。入力は約21%増加。512 KiBまで広げても128 KiBと呼出数が同じで入力が増える。今回の32行では32 KiBが最短だった。既定値は維持した。

Claude と検討し ScanBuffers::with_leaf_boundary に実際の配置単位を任意指定できるようにした。前の葉の終端と実リンクが一致する場合に加え、終端を境界に切り上げた結果が実リンクと一致するときも窓を補充する。オーバーフローなら追加判定は不成立。丸めた値を探索先に使わない。窓は余白も読み得るが、復号対象は木のリンクが指すレコードだけ。

504節と同じWSL ext4、CPU 2–3、8 KiB予測・境界内配置、Random、枝キャッシュ1 MiB。8条件を回転・反転し各16回。各開始前に専用ファイルの常駐ゼロを確認。ホストは制御外。重複しない129区間を全件検算し、最初を除く128区間の平均時間の中央値、合算速度、試行p99の中央値を記載。入力・呼出はプロセス全体。504節の --cold を --padding に変え plot_cold_ranges.py 505 で集計。

Rustで指定なし、不一致、非2冪、境界一致、オーバーフロー、再利用と過大な行を確認。Lean の paddedLinkBound は許容する隙間の上限、paddedScanExact は同じ検証済み葉列で補充判断が任意でも結果が一致することを示す。Rustのアドレス計算全体の抽出は対象外。既存Aeneasカーネル再抽出一致。fmt、Clippy、ライブラリ・関連統合・対象ドキュメントテスト、Leanビルド通過。

## 506. 探索中の最初の境界一致から範囲読み込みを始める

[実装とLean](https://github.com/YoshiakiNishimura/persist-collections/commit/0880030) · [128試行](measurements/register506.csv) · [独立した呼出計測](measurements/register506-calls.csv)

| 方式 | 32行 µs（四分位範囲） | 範囲/秒 | p99 µs | 入力 MiB | pread64 回 |
|---|---:|---:|---:|---:|---:|
| PC 8 KiB再利用 | 860（730–930） | 1,161 | 1,460 | 5.79 | 984 |
| SQLite rowid 8 KiB | 803（721–862） | 1,258 | 1,437 | 44.47 | 937 |
| 32 KiB 505節 | 628（582–708） | 1,495 | 1,124 | 7.00 | 715 |
| 32 KiB 早期開始 | 480（440–561） | 1,977 | 794 | 8.39 | 532 |
| 48 KiB 505節 | 555（528–600） | 1,681 | 888 | 7.39 | 661 |
| 48 KiB 早期開始 | 301（271–328） | 3,329 | 529 | 6.39 | 403 |
| 64 KiB 505節 | 529（485–601） | 1,796 | 953 | 9.38 | 661 |
| 64 KiB 早期開始 | 316（285–361） | 3,053 | 606 | 8.39 | 403 |

![読み始める位置による時間と入力の変化](measurements/register506.svg)

48 KiB窓のまま読み始めを変えると時間は46%短縮、入力は14%減った。今回の値は通常1葉に7行入る。開始位置によって32行は5〜6葉にまたがり、48 KiBなら8 KiBの配置単位を6つ読める。64 KiBではさらに入力が増えた。異なる長さや更新後の配置で同じ幅が最適とは限らない。

Claude と検討し、枝キャッシュを使う try_visit_range_cached に ScanBuffers の with_leaf_boundary と with_aligned_descent(true) を組み合わせられるようにした。従来は最初の葉を小さな読み込みで取得してから後続をまとめていた。新方式では境界に一致する未キャッシュのリンク先から初期窓を埋める。枝で余計に読む可能性があり既定は無効。公開済みの終端までに制限し、有効な接頭部だけを使う。不足時は通常読み込み、復号エラーは伝播する。

505節と同一条件。WSL ext4、CPU 2–3、各16回、順序を回転・反転。専用ファイルの常駐ゼロを確認し、ホスト側は未制御。重複しない129区間を検算し、最初を除く128区間の平均時間の中央値、合算速度、試行p99の中央値。入力と別試行の呼出数は起動込み。505節の --padding を --early に変え plot_cold_ranges.py 506 で集計。

Rustで小さい初期窓、過大な行、誤った境界、反復と空範囲を比較。Lean の initialWindowExact は実リンクと検証済み長さを前提に、窓からの抽出と不足時の通常読み込みが同じ内容を返すことを示す。OSやRust全体の抽出は対象外。既存Aeneasカーネル再抽出一致。fmt、Clippy、ライブラリ・関連統合・対象ドキュメントテスト、Leanビルド通過。

## 507. 取得件数と葉密度から読み込み幅を選ぶ

[実装とLean](https://github.com/YoshiakiNishimura/persist-collections/commit/76ec3ae) · [128試行](measurements/register507.csv) · [独立した呼出計測](measurements/register507-calls.csv)

| 方式 | 1範囲 µs（四分位範囲） | 範囲/秒 | p99 µs | 入力 MiB | pread64 回 |
|---|---:|---:|---:|---:|---:|
| PC 8 KiB再利用 | 1,140（970–1,533） | 813 | 3,139 | 9.29 | 1,464 |
| SQLite rowid 8 KiB | 737（676–892） | 1,277 | 1,484 | 44.21 | 1,401 |
| 固定32 KiB | 603（543–637） | 1,639 | 1,415 | 11.11 | 655 |
| 固定48 KiB | 533（507–553） | 1,868 | 1,305 | 12.38 | 569 |
| 固定160 KiB | 420（404–462） | 2,106 | 792 | 20.59 | 440 |
| 自動・7行/葉 | 345（322–373） | 2,781 | 656 | 9.75 | 440 |
| 自動・3行/葉 | 341（305–415） | 2,691 | 661 | 12.46 | 440 |
| 自動・14行/葉 | 420（387–514） | 2,227 | 955 | 11.06 | 526 |

![混合範囲検索の時間と入力](measurements/register507.svg)

7行/葉の自動選択は固定160 KiBと同じ呼出回数で入力が53%減り、時間は18%短縮した。3行想定とは四分位範囲が重なる。14行想定では窓が小さくなり、追加読み込みが増えた。全方式で値と順序は一致。

Claude と検討し、ScanBuffers::plan_range は予想件数 n、推定行数 r、物理配置単位 L を受け取る。最初の葉に1件しか残らない場合も考え、正の n では 1 + ceil((n−1)/r) 単位を要求し、確保済みの主窓予算内の整数単位に制限。再確保は不要。ゼロ件予想や1単位未満の予算では先読みを抑えて通常の探索を続ける。見積もりは走査の停止条件に使わない。

今回は連続整数キーで件数が正確に分かり、498節の配置から通常7行/葉を指定した。自動なのは読み込み幅で、密度と件数は呼び出し側の入力。8、32、128行に対して16、48、160 KiBを選択。密度が不均一な場合や更新後の性能は未確認。

506節と同条件で重複しない130区間を読み、最初を除いた各幅43回の混合平均を16試行で集計。専用ファイルの常駐ゼロを確認し、ホストキャッシュは未制御。入力と別試行の呼出数は起動込み。--early を --variable に変え plot_cold_ranges.py 507 で集計。

Rustでは密度1〜32と件数0〜128の全開始位置、整数上限、再計画と誤推定を検証。Lean の plannedWindowBound と plannedWindowExact は予算上限と同じ葉列から得る結果の一致を示す。コストの最適性や新APIのRust抽出は対象外。既存Aeneasカーネル再抽出一致。fmt、Clippy、ライブラリ・関連統合・対象ドキュメントテスト、Leanビルド通過。

## 508. 実際に走査した葉から次の読み込み幅を推定する

[実装とLean](https://github.com/YoshiakiNishimura/persist-collections/commit/edd9747) · [128試行](measurements/register508.csv) · [独立した呼出計測](measurements/register508-calls.csv)

| 方式 | 1範囲 µs（四分位範囲） | 範囲/秒 | p99 µs | 入力 MiB | pread64 回 |
|---|---:|---:|---:|---:|---:|
| PC 8 KiB再利用 | 1,178（947–1,315） | 851 | 4,203 | 8.82 | 1,358 |
| SQLite rowid 8 KiB | 793（688–859） | 1,265 | 1,935 | 71.06 | 1,317 |
| 固定48 KiB | 538（508–585） | 1,859 | 1,545 | 12.51 | 541 |
| 固定160 KiB | 473（466–520） | 2,008 | 1,085 | 23.51 | 432 |
| 密度固定7行/葉 | 449（428–484） | 2,142 | 1,079 | 14.20 | 466 |
| 密度固定3行/葉 | 425（377–460） | 2,330 | 1,051 | 15.62 | 432 |
| 全域で学習 | 391（353–412） | 2,552 | 1,083 | 12.06 | 455 |
| 2領域で個別学習 | 370（324–407） | 2,731 | 1,005 | 11.64 | 433 |

![値の大きさが異なる領域を含む範囲検索](measurements/register508.svg)

2領域での学習は同じ初期値の7行固定に比べて時間を18%、入力を18%削減した。全域学習との四分位範囲は重なる。今回はキーの前半が512バイト、後半が1,536バイトの値を持つ。領域の境界はベンチ側で指定し、範囲件数も既知。値の偏りを自動検出する機能は含まない。

Claude と検討し、try_visit_range_planned は走査中に復号済みの葉の行数を数える。両端の葉を除外するため、次の葉が現れてから直前の分を加算する。追加の読み込みは不要。LeafDensity には直近の成功した走査の内部葉あたりの平均行数（切り捨て）を保持。内部葉がないときは同じ世代の推定を維持し、世代が違えば初期値を使う。走査失敗時は学習しない。世代番号は木ごとに独立なので推定器を別の木と共用しない。

507節と同じWSL ext4、CPU 2–3、各16回。読み込み上限160 KiB、8・32・128件を各43回。専用ファイルの常駐ゼロを確認、ホストは未制御。全値・順序を照合。時間は試行平均の中央値、入力・別試行の呼出数は起動込み。507節の --variable を --learn に変え plot_cold_ranges.py 508 で集計。

Rustで世代変更、短い範囲、誤推定、途中エラーを検査。Lean の interiorRowsExact と learnedWindowBound は両端を除く集計と予算上限を示す。出力一致は507節の任意の密度に対する定理を利用する。予測の精度やRust全体の抽出は対象外。既存Aeneasカーネル再抽出一致。fmt、Clippy、ライブラリ・関連統合・対象ドキュメントテスト、Leanビルド通過。

## 509. 値サイズが異なる範囲の読み取りを5製品で比較

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/b29bb66) · [200試行](measurements/register509.csv) · [独立した呼出計測](measurements/register509-calls.csv)

![値サイズが異なる5エンジンの範囲検索](measurements/register509.svg)

WSL ext4、i7-1355U の CPU 2–3、単一クライアント、release。8バイトの昇順キー262,144件、前半512 B・後半1,536 Bの値で計256 MiB。各試行は別プロセスで開始し、データファイルを同期・DONTNEED 後に mincore で常駐ゼロを確認。ホストやSSDのキャッシュは対象外。先頭の8件検索を除き、重ならない8・32・128件の範囲を各43回、計7,224件取得。毎回の検索前にはキャッシュを消さない。10条件の順番を回転・反転して各20試行。キー順と値の全バイトを照合した。

|方式|平均時間の第1四分位 / 中央値 / 第3四分位 (µs/範囲)|範囲/秒|p50 (µs)|p95 (µs)|p99 (µs)|入力 MiB|pread64 回|
|---|---:|---:|---:|---:|---:|---:|---:|
|PC 葉ごと|1003 / 1077 / 1304|868|823|3165|3849|8.80|1358|
|PC 全域で学習|342 / 385 / 459|2416|310|813|1024|12.07|455|
|PC 領域別に学習|335 / 379 / 408|2599|284|844|1030|11.63|433|
|PC 領域別・件数を半分に推定|396 / 431 / 470|2232|424|751|940|9.91|505|
|PC 領域別・件数を倍に推定|340 / 360 / 407|2531|306|761|931|14.38|432|
|SQLite|708 / 760 / 896|1233|741|1379|1879|71.06|1317|
|redb|697 / 772 / 904|1226|630|1588|2074|48.33|2691|
|LMDB|1012 / 1040 / 1072|960|18|3974|4497|284.64|4|
|LMDB 先読み無効|1906 / 2093 / 2502|451|1421|6746|8286|10.21|4|
|RocksDB|1299 / 1449 / 1653|637|907|4632|5666|9.64|1849|

範囲/秒は合算値、p列は各試行の分位点の中央値。入力はプロセス全体の ru_inblock 換算の中央値。呼出回数は別試行で起動時から strace で計測し、mmap のページフォルトは含まない。

PC は8 KiB整列、分岐キャッシュ1 MiB、Random。§508の先読み上限160 KiB、初期7件/葉。密なキーの範囲幅を件数として与え、領域別では値サイズの境界も既知。他製品にはこのヒントを渡していない。SQLite は rowid 表に BLOB 主キー、8 KiB、WAL FULL、mmap 無効、投入後 VACUUM。redb は標準設定を基本とし、RocksDB は無圧縮で Flush。LMDB は OS キャッシュ、他はキャッシュ目標1 MiB。実効メモリ量やページサイズは揃わない。

領域別の平均時間の中央値は葉ごとより65%、SQLiteより50%短い。葉ごとに比べて入力は32%増えたが、呼び出しは約68%減った。倍の件数を見込むと中央値はさらに短いものの、20試行の第6〜15順序統計量は340〜401 µsで領域別の337〜407 µsと重なり、入力も増える。LMDB の p50 は18 µsと最短。単件検索、登録、アプリ全体への一般化はできない。

再現は tools/bench で mixed_reads の Rust release 例と C++17 版（-O3、LMDB・RocksDB・pthread をリンク）をビルドし、taskset -c 2-3 python3 range_sweep.py Rust実行ファイル C++実行ファイル 出力CSV --five を実行。図は python3 plot_cold_ranges.py 509 で再生成できる。計測器の Clippy とテスト用ビルドを確認（例の単体テスト0件）。ライブラリは§508と同一で証明・抽出の変更なし。

## 510. 5製品の同期登録と強制終了後の全件照合

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/bf2db8d) · [150試行の確定時刻](measurements/register510.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_fifo.py)

![同期確定あたり1・4・8登録の処理件数](measurements/register510.svg)

WSL ext4、CPU 2–3、release。§473 の合成登録1件は一意性確認2回、本体1 KiBと索引7件の書き込み。キーは全て異なる。5製品で同じ入力を使い、読み返しを挟まず単一ライターで同期確定。PC は RedoTree、SQLite は WAL FULL、redb は Immediate、RocksDB は sync 有効、LMDB は標準同期。新規DBに544件投入し先頭32件を除外。製品順を回転・反転し、確定幅を昇順・降順交互に各10回。最終応答後に SIGKILL し別プロセスで全4,352キーの値を照合。150試行すべて一致。電源断や確定途中の障害は対象外。

|製品|単件 登録/秒|4件一括 登録/秒|8件一括 登録/秒|単件 p50 / p99 µs|8件一括 p50 / p99 µs|
|---|---:|---:|---:|---:|---:|
|persist-collections|845 (689–970)|3,276 (2,784–3,966)|6,319 (5,079–7,351)|1,095 / 1,992|1,182 / 1,771|
|SQLite|1,177 (944–1,290)|3,177 (2,576–3,796)|5,669 (4,974–6,029)|618 / 2,326|1,411 / 5,591|
|LMDB|836 (672–883)|2,596 (2,266–2,977)|4,715 (4,083–5,301)|1,017 / 2,392|1,652 / 2,480|
|redb|934 (749–1,019)|2,455 (1,967–2,695)|4,346 (3,979–5,352)|845 / 2,465|1,740 / 3,613|
|RocksDB|918 (605–1,012)|3,158 (2,453–3,536)|5,901 (3,665–7,417)|1,024 / 1,808|1,312 / 1,992|

実測は各試行の登録/秒の中央値（最小–最大）と、確定間隔の分位点の中央値。8件一括は試行あたり64回なので p99 は最大値。PC は単件で SQLite より28%低く、8件一括で約7.5倍に伸びた。8件時の製品間の範囲は重なる。同期回数をまとめる効果は大きいが、単件の差の原因はこの比較だけでは特定できない。

**待ち時間の推定**　常に8件が未応答で、応答直後に同じ枠に次の要求が入る FIFO を仮定。確定幅 b、確定時刻 T として T[g] − T[g−8/b] を使うと、PC の p99 は単件22.0 ms、4件3.54 ms、8件1.77 ms。実スレッドの競合、要求が揃うまでの時間や通信は含まない。

再現は tools/bench で register_five の release 例と register_native.cc（C++17、-O3、LMDB・RocksDB・pthread）をビルドし、WSLのネイティブ領域を TMPDIR に指定して taskset -c 2-3 python3 register_fifo.py Rust実行ファイル C++実行ファイル measurements/register510.csv、続いて python3 plot_fifo.py。Rust例の書式、Clippy、テスト用ビルドを確認（単体テスト0件）。計測器のみの変更で Lean・Aeneas の再実行なし。

## 511. 単件同期登録でログの事前書き込みを比較

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/2c300ac) · [50試行](measurements/register511.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_layout.py)

![単件同期登録の中央値と最小・最大](measurements/register511.svg)

§510の単件と同じ合成入力、WSL ext4、CPU 2–3、release。PC は PipelinedRedo に統一し、1セグメント内で登録。各試行544件、先頭32件を除いた512件を計測し、最終応答後の強制終了から全4,352キーを照合。5条件の順番を回転・反転して各10試行、全件一致。SQLite は WAL FULL。値は試行中央値。

|方式|登録/秒 (最小–最大)|p50 µs|p99 µs|初期化 ms|初期化込み544件の登録/秒|
|---|---:|---:|---:|---:|---:|
|追記 + fdatasync|630 (161–924)|1,361|4,499|1.6|639|
|固定長・疎ファイル + fdatasync|974 (205–1,190)|998|3,167|1.9|972|
|固定長・事前書き込み + fdatasync|1,801 (379–2,260)|479|1,540|4.7|1,760|
|固定長・事前書き込み + O_SYNC|1,549 (164–1,904)|509|1,958|49.3|1,350|
|SQLite|887 (169–1,334)|874|4,741|未計測|未計測|

ホスト負荷等を分離できず、試行間の振れが大きい。同一入力の各試行で比を取ると、事前書き込み + fdatasync は疎ファイル比1.78倍、追記比2.43倍、SQLite比1.98倍（各10回中10回上回った）。同じ固定長符号化で事前書き込みだけを変えても差が出た。領域割り当てを同期経路から外す効果と整合するが、カーネル内部の要因は未分離。

既存の実験的な Fixed は論理1バイトを物理2バイトに符号化し、今回は登録あたり論理2 KiBを見込んだ。復旧時には予約範囲の走査が必要。確定済み領域の保全と先頭からの書き込みを仮定する。電源断・長期運用・セグメント切替を含まず、既定方式は変更していない。

§510の再現手順で FIFO_LAYOUT=1 を設定し register511.csv に出力、python3 plot_layout.py で集計。SQLite の open_ns の0は欠測。計測例の Clippy とテスト用ビルドを確認（単体テスト0件）。既存APIの比較のみでライブラリ・証明に変更なし。Lean・Aeneasは再実行していない。

## 512. 実クライアントスレッドからの同期登録

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/3081d88) · [90試行](measurements/register512.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_clients.py)

![登録性能](measurements/register512.svg)

WSL ext4、CPU 2–3、release。§511の合成登録を32件ウォームアップし、512件をクライアントに等配分。各スレッドは応答直後に次を送る。共通の単一ライターが受信順に入力を割り当て、同期成功後に応答。一括時は追加待機せずキューにある分だけまとめる。方式順を回転・反転し各6試行。毎回最終応答後に強制終了して4,352キーを全照合し、全試行一致。

|クライアント|確定上限|PC 追記 件/秒|PC 固定長・事前書込 件/秒 (最小–最大)|SQLite WAL FULL 件/秒|PC 事前書込 p99 ms|SQLite p99 ms|
|---:|---:|---:|---:|---:|---:|---:|
|1|1|802|1,696 (1,457–2,039)|949|1.29|3.68|
|4|1|845|1,860 (1,525–2,119)|1,109|4.77|7.87|
|4|4|1,566|3,889 (2,792–5,059)|1,905|1.90|6.17|
|8|1|831|1,839 (1,684–2,060)|1,028|8.38|24.91|
|8|8|3,219|7,667 (5,923–9,783)|3,674|2.00|7.03|

各試行の総件数/最初の送信開始から最終応答受信までの秒数、および送信から応答までの p99 の中央値。8クライアント一括時の平均確定幅の中央値はPC事前書込4.53、SQLite 5.07。事前書込は初期化時間を除き、§511の容量・復旧コストを伴う。別接続間のロック競合や同一キーの更新、HTTP、長期運用は未測定。

§511と同じRust例をビルドし、ネイティブ領域に TMPDIR を設定して taskset -c 2-3 python3 register_clients.py Rust実行ファイル measurements/register512.csv、python3 plot_clients.py。Clippy・テスト用ビルド確認（例の単体テスト0件）。計測器のみの変更で Lean・Aeneas 再実行なし。

## 513. 同じRustの受付キューで5製品の同期登録を比較

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/c9b3c8e) · [250試行](measurements/register513.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_clients.py)

![5製品の同期登録とクライアント数](measurements/register513.svg)

§512の実スレッド計測を5製品に拡張。WSL ext4、CPU 2–3、release。別キーへの合成登録を32件準備後、512件計測。受付順に入力を割り当て、単一ライターが同期後に応答する。LMDBとRocksDBも同じRustキューから所有スレッド上でC++の書き込み処理を呼ぶ。PC は事前書き込み済み Fixed、SQLite は WAL FULL、LMDB は標準同期、redb は Immediate、RocksDB は sync 有効。製品順を回転・反転して各10回。各試行の最終応答後に強制終了し、再起動後の全4,352キーが250試行すべてで一致。

|スレッド数|確定上限|方式|登録/秒 中央値 (最小–最大)|p50 ms|p99 ms|平均確定幅|
|---:|---:|---|---:|---:|---:|---:|
|1|1|PC 固定長|1,037 (347–1,969)|1.27|4.81|1.00|
|1|1|SQLite|590 (176–1,251)|2.67|8.39|1.00|
|1|1|LMDB|294 (150–806)|3.50|11.30|1.00|
|1|1|redb|499 (217–906)|2.21|7.57|1.00|
|1|1|RocksDB|473 (183–897)|2.92|7.97|1.00|
|4|1|PC 固定長|1,156 (370–2,105)|5.38|13.25|1.00|
|4|1|SQLite|526 (183–1,175)|11.48|29.57|1.00|
|4|1|LMDB|457 (160–778)|14.12|30.79|1.00|
|4|1|redb|534 (216–1,045)|10.12|25.74|1.00|
|4|1|RocksDB|407 (168–905)|12.43|40.65|1.00|
|4|4|PC 固定長|2,422 (728–4,750)|2.42|8.38|2.14|
|4|4|SQLite|784 (369–2,640)|5.60|17.32|2.31|
|4|4|LMDB|725 (267–1,641)|6.81|20.26|2.16|
|4|4|redb|781 (415–1,919)|5.01|16.02|2.28|
|4|4|RocksDB|819 (397–1,917)|5.41|19.11|2.40|
|8|1|PC 固定長|410 (360–2,133)|18.96|38.60|1.00|
|8|1|SQLite|191 (168–1,124)|41.44|69.29|1.00|
|8|1|LMDB|166 (154–821)|47.81|73.30|1.00|
|8|1|redb|243 (232–937)|32.68|53.59|1.00|
|8|1|RocksDB|400 (172–925)|25.74|56.46|1.00|
|8|8|PC 固定長|1,910 (1,555–9,863)|3.24|10.31|4.70|
|8|8|SQLite|836 (591–3,759)|7.75|27.23|4.92|
|8|8|LMDB|661 (576–3,324)|10.58|25.65|4.49|
|8|8|redb|854 (726–3,618)|8.26|19.66|4.79|
|8|8|RocksDB|956 (922–4,238)|6.92|20.09|5.04|

応答時間の分位点と平均確定幅は試行ごとの値の中央値。8スレッド・上限8件では同一入力の試行ごとにPCの登録速度を他製品で割った比の中央値がSQLite比2.10倍、LMDB比2.60倍、redb比2.13倍、RocksDB比2.00倍。各10回ともPCが上回った。一方でPC自体が1,555〜9,863件/秒と大きく変動した。§512と絶対値を比較して性能の経時変化は判定できない。初期化・復旧時間、長期運用、独立ライターの競合は対象外。Fixedの容量と復旧上の制約は§511参照。

再現は§512に加え tools/bench で rustc --edition 2024 --crate-type staticlib -O queue_native.rs -o /tmp/libqueue513.a を実行。register_native.cc を -DREGISTER_THREADS -std=c++17 -O3 でコンパイルし、その静的ライブラリと LMDB、RocksDB、pthread、dl をリンク。register_clients.py の第2引数を measurements/register513.csv とし、第3引数にC++実行ファイルを追加。python3 plot_clients.py 513 で描画。Rust例のClippyとテスト用ビルドを確認（例の単体テスト0件）。計測器のみの変更でLean・Aeneasの再実行なし。

## 514. 4ライターの同一キー競合と独立キー更新

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/a6df791) · [98試行](measurements/register514.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_contention_pairs.py)

![4ライターのカウンタ更新速度](measurements/register514.svg)

§513の登録とは異なる負荷。WSL ext4、CPU 2–3、release。4スレッドが各64回、読み取った値に1を加えて同期確定する。split は各自のキー、hot は全員が同じキー。新規DBで両条件を連続実行し、先行条件を交互に変え、方式順を回転して各7回。全試行で最終値を照合した。強制終了試験は含まない。

|方式|キー|更新/秒 中央値 (最小–最大)|再試行/256件|p50 ms|p99 ms|
|---|---|---:|---:|---:|---:|
|PC KeyRange|split|578 (130–654)|37|5.13|22.60|
|PC KeyRange|hot|571 (129–610)|207|3.58|38.25|
|PC History|split|253 (55–261)|18|14.53|60.04|
|PC History|hot|246 (53–269)|219|9.17|82.32|
|PC History + gate|split|250 (54–262)|14|14.90|58.48|
|PC History + gate|hot|238 (54–248)|0|16.09|31.12|
|SQLite WAL|split|608 (163–628)|0|1.20|105.96|
|SQLite WAL|hot|607 (166–633)|0|1.25|81.51|
|LMDB|split|987 (202–1173)|0|0.93|71.82|
|LMDB|hot|1078 (195–1134)|0|0.89|80.50|
|RocksDB|split|1852 (426–2481)|0|1.98|3.84|
|RocksDB|hot|868 (189–943)|132|1.09|102.88|
|redb|split|1491 (388–1962)|0|0.59|40.02|
|redb|hot|1646 (362–1985)|0|0.54|42.55|

再試行と遅延は試行中央値。失敗時の待機を含み、DB内部のロック待機は再試行数に含まない。SQLite WAL FULL、LMDB 標準、RocksDB 楽観的トランザクション・同期あり、redb Immediate。PC は COW の AnchorSync::Data、履歴は既定配置。gate は更新前に同じキーへの要求を順番に通す。

PC History の hot は gate により再試行中央値が219回から0回、p99 が82.32 msから31.12 msに低下したが、更新速度は改善しなかった。別キーでも History は KeyRange の半分以下。競合以外の履歴保存コストを切り分ける必要がある。試行前後に別ファイルへ4 KiBずつ追記・fdatasync した16回の中央値は0.83〜6.60 ms。変動の大きい試行も除外していない。同じ回の hot/split 比の中央値は KeyRange 0.97、History 0.96、RocksDB 0.40。絶対値の差にはストレージの変動も含む。

再現は tools/bench の contend 例を release でビルドし、contend.cc を C++20 -O3、LMDB、RocksDB、pthread でリンク。WSLネイティブ領域を TMPDIR に設定し taskset -c 2-3 python3 paired_contention.py Rust実行ファイル C++実行ファイル measurements/register514.csv、python3 plot_contention_pairs.py。Rust例のClippyとテスト用ビルド確認（単体テスト0件）。計測スクリプトのみ変更、Lean・Aeneasの再実行なし。

## 515. MVCC の履歴配置とグループ確定を分けて測る

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/c6e8e2e) · [64試行](measurements/register515.csv) · [同期呼び出し別計測](measurements/register515-calls.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_contention_pairs.py)

![4ライターで履歴配置とグループ確定を比較](measurements/register515.svg)

§514のWSL ext4、CPU 2–3、release、4ライター各64回。VersionHistory と同一キーの受付制御を全条件に適用。External は履歴を別ファイルに保存、Inline はOSページサイズを上限に履歴を埋め込む。group は追加待ち時間ゼロで確定要求をまとめる。順番を回転し、同一キー（hot）と別キー（split）の実行順を交互に変えて各8回。再オープン後の全カウンタを確認した。強制終了は含まない。

|方式|キー|更新/秒 中央値 (最小–最大)|再試行/256件|p50 ms|p99 ms|
|---|---|---:|---:|---:|---:|
|External|split|267 (239–284)|11.0|14.33|49.33|
|External|hot|248 (187–270)|0.0|15.41|29.24|
|Inline|split|599 (538–636)|19.5|5.94|21.97|
|Inline|hot|570 (514–659)|0.0|6.69|10.92|
|External + group|split|476 (338–627)|8.0|7.56|25.22|
|External + group|hot|254 (235–261)|0.0|15.39|27.66|
|Inline + group|split|981 (826–1191)|13.0|3.38|12.64|
|Inline + group|hot|580 (557–642)|0.0|6.63|9.92|

同じ回の External に対する速度比の中央値は Inline 単独で別キー2.32倍、同一キー2.31倍。Inline と group の併用は別キー3.77倍、同一キー2.36倍だった。試行前後の4 KiB追記・同期の中央値は0.90〜1.34 ms。

独立した strace 計測（各1回）では、別キーの External は256世代で fsync 1,024回と fdatasync 256回、Inline は256世代で各256回、Inline + group は128世代で各128回。後者の同期呼び出しの合計は External の5分の1になった。同一キーでは受付制御により全条件256世代となり、グループ化の効果は小さい。呼び出し回数と物理デバイスへの書き込み回数は区別する。大きな履歴、長期運用、複数キーを跨ぐトランザクションは未評価。

§514のRust実行ファイルを使い、taskset -c 2-3 python3 paired_history.py Rust実行ファイル measurements/register515.csv を実行。別計測は HISTORY_AUDIT=1 を付けて出力を register515-calls.csv に変更。python3 plot_contention_pairs.py 515 で再集計。計測スクリプトのみ変更し、§514と同じRust実行ファイルを使用。Lean・Aeneasの再実行なし。

## 516. 同一キーの加算を更新関数として渡す効果

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/efb2889) · [64試行](measurements/register516.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_transform.py)

![旧版の読み手がいる場合のカウンタ更新](measurements/register516.svg)

WSL ext4、CPU 2–3、release。旧版を保持したまま計256回加算する。MVCC は §515の受付制御・履歴埋め込み・待ち時間ゼロのグループ確定を併用。Transform は単一所有者に加算関数を渡し、同じキーの途中結果も返してまとめて公開する。こちらも履歴埋め込み、追加待ち時間ゼロ、AnchorSync::Data。方式順を交互に入れ替え各8回。hot は全員同じキー、split は各自のキー。

|ライター|キー|方式|更新/秒 中央値 (最小–最大)|再試行/256件|p50 ms|p99 ms|更新/世代|
|---:|---|---|---:|---:|---:|---:|---:|
|4|hot|MVCC|552 (460–625)|0|6.91|12.30|1.00|
|4|hot|Transform|2,131 (1,612–2,560)|0|1.64|3.87|3.66|
|4|split|MVCC|939 (764–1,000)|14|3.37|13.25|1.60|
|4|split|Transform|1,973 (1,782–2,503)|0|1.61|4.24|3.58|
|8|hot|MVCC|549 (506–590)|0|14.27|27.34|1.00|
|8|hot|Transform|3,593 (3,144–4,494)|0|1.74|4.30|6.17|
|8|split|MVCC|1,921 (1,548–2,290)|9|3.27|12.57|3.33|
|8|split|Transform|3,899 (2,246–4,620)|0|1.60|4.09|6.40|

8ライターの同一キーでは、試行ごとの速度比の中央値が6.70倍、別キーでは2.03倍。同一キーでも1世代平均6.17件の加算をまとめられた。返値記録のロックを含む。全試行で世代順にキー別の返値が1から最終値まで重複・欠落なく並ぶこと（同世代内は値で整列）と再オープン後の最終値を確認した。同世代内の応答到着順は検査対象外。加算のように所有者側で完結する操作に限定される。外部の読み取りに基づく一般トランザクションへの置換や強制終了時の検証は含まない。

§514と同じ環境で contend 例を再ビルドし、taskset -c 2-3 python3 paired_transform.py Rust実行ファイル measurements/register516.csv、python3 plot_transform.py。Clippyとテスト用ビルド確認（例の単体テスト0件）。変更は計測器のみ。

## 517. 同一キーへの加算を任意の確定単位に分けた場合の返値

[Lean 4 の定理とRust境界テスト](https://github.com/YoshiakiNishimura/persist-collections/commit/fe5f9bc)

§516の同一キーの加算について、既存の publicationSerial を使い、incrementReplies で任意のグループ分割に対して最終値が初期値 b に件数 n を加えた値、所有者の処理順での返値列が b+1 から b+n の連続列になることを示した。加算関数が上限未満で正しい後続値を保存して返すこと、全要求が同じキーの単位加算で b+n が上限以下であることを仮定する。通信での応答到着順や障害後の再送は対象外。

Rust は u64::MAX − 7 から7回加算し、確定上限1・3・7で各応答の世代と値、読み手が保持する旧版、競合検出、再オープン後の最大値を確認。Leanビルドと公理検査、書式・Clippy、ライブラリ329件、関連統合174件、選択した文書例3件が成功。既存のAeneas検証カーネルを再抽出し Types と Funs の一致を確認。今回のキュー実装全体を抽出したものではない。性能変更はない。

## 518. 更新を集めるタイミングとCPU配置

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/2e8b346) · [160試行](measurements/register518.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_gather.py)

![ステージング前と処理中の受付比較](measurements/register518.svg)

§516の旧版を保持する単一所有者の加算。During は更新を処理しながら次の要求を受け取る既定方式。Before は開始前に到着済みの要求を集める。上限16件、追加待ち時間ゼロ、履歴埋め込み。WSL ext4、release。ゲストの core_id が同じ CPU 2,3 と異なる CPU 2,4 にそれぞれプロセス全体を制限した。個別スレッドやホスト物理コアの固定はしていない。

|CPU|ライター|キー|受付|更新/秒 中央値 (最小–最大)|p50 ms|p99 ms|更新/世代|コンテキスト切替|
|---|---:|---|---|---:|---:|---:|---:|---:|
|2,3|4|hot|During|2,154 (1,648–2,665)|1.61|3.60|3.74|638|
|2,3|4|hot|Before|1,352 (1,190–1,531)|2.78|5.39|2.19|789.5|
|2,3|4|split|During|2,184 (1,605–2,544)|1.59|4.19|3.66|647.5|
|2,3|4|split|Before|1,350 (930–1,646)|3.04|5.98|2.34|767.5|
|2,3|8|hot|During|3,689 (2,718–4,872)|1.73|4.16|6.32|518|
|2,3|8|hot|Before|3,343 (2,037–4,236)|1.79|4.11|5.39|568|
|2,3|8|split|During|4,154 (2,992–4,897)|1.55|3.96|6.65|502|
|2,3|8|split|Before|3,366 (2,621–3,663)|1.76|4.64|5.57|571|
|2,4|4|hot|During|2,076 (1,320–2,555)|1.61|4.18|3.66|643|
|2,4|4|hot|Before|1,429 (912–1,541)|2.73|4.60|2.25|788|
|2,4|4|split|During|2,202 (1,647–2,576)|1.55|4.10|3.61|642|
|2,4|4|split|Before|1,410 (963–1,614)|2.68|7.66|2.38|770|
|2,4|8|hot|During|3,771 (3,216–4,911)|1.64|4.16|6.40|513|
|2,4|8|hot|Before|3,054 (2,719–4,241)|1.88|5.17|5.69|572|
|2,4|8|split|During|3,714 (2,715–4,629)|1.64|4.62|6.24|519|
|2,4|8|split|Before|3,551 (2,558–4,282)|1.67|3.78|5.69|564|

各条件の初回を除外後、方式の順番を交互に変えて10回ずつ実行。各256件の返値、旧版と再オープン後の値を照合した。コンテキスト切替は子プロセスの起動と検証を含む自発・非自発の合計。各列は試行中央値。4ライターでは同一回の Before / During の速度比中央値が0.615〜0.666で、全40組でDuringが速かった。開始時に締め切ると同じ世代に入る件数が減った。8ライター・CPU 2,4・別キーでは比が1.00、各方式が5回ずつ速かった。CPU配置だけで一律に方式を決める根拠は得られず、既定方式を維持した。

§516と同様に contend を再ビルドし、python3 paired_gather.py Rust実行ファイル measurements/register518.csv 2,3 2,4 と python3 plot_gather.py で再現。CPU組は実機のトポロジに合わせて指定する。計測例のClippyとテスト用ビルド確認（単体テスト0件）。既存の選択肢の比較でライブラリ・証明は変更せず、LeanとAeneasの再実行なし。

## 519. 旧版の読み手が入れ替わるときの履歴回収

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/20f2abe) · [18,432更新](measurements/register519.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_staggered_gc.py)

![最終回収込みの更新速度・回収待ちファイル・終了時の回収時間](measurements/register519.svg)

WSL ext4、CPU 2–3、release。1ライターで同じキーを1,024回同期更新し、16更新ごとに新しい読み手を追加、最大4版を保持。履歴を別ファイルに保存。各回収の上限は8ファイル。paced は毎回対象の4分の1を切り上げて回収、wake は旧版解放の通知と最長16回の見送りを使い、対象が十分あれば上限まで回収。defer は最後まで回収を保留。全方式で最後に同じ paced 処理で残りを回収する。全6順列で実施し、旧版の読み取り、競合の検出、全ファイルの回収、再オープン後の値を確認した。

|方式|最終回収込み更新/秒 (最小–最大)|更新 p50 ms|p99 ms|p99.9 ms|更新中の回収回数|最大回収待ち件数|最終回収 ms|
|---|---:|---:|---:|---:|---:|---:|---:|
|paced|101.6 (36–177)|15.89|34.96|40.07|1,024|12|48.67|
|wake|125.0 (44–222)|12.90|31.16|40.35|184|8|48.62|
|defer|128.9 (43–223)|12.64|32.32|41.26|0|960|476.02|

各列は試行中央値。更新時間は書き込みと直後の回収判定・実行を含み、読み手の入替と最終回収を除く。回収待ちは各更新の回収判定後、まだ保持が必要な履歴を除外して数えた。前半3巡は各試行約5〜6秒、後半3巡は約23〜28秒で、絶対値は大きく変動した。同じ巡の wake / paced の速度比中央値は1.23倍。wake は終了時に後回しにする処理を抑えたが、p99.9 の改善は確認できない。回収量と実行タイミングの両方が異なるため通知単独の効果は未分離。長時間の連続稼働や別スレッドでの回収も未評価。

Rust の history_latency を全機能 release でビルドし、WSL ネイティブの TMPDIR で GC_EPOCHS=64 taskset -c 2-3 python3 staggered.py テスト実行ファイル paced wake defer の出力を register519.csv に保存。python3 plot_staggered_gc.py で再集計。書式、対象Clippy、通常テスト1件と手動ベンチ18試行が成功。変更は計測用のみでLean・Aeneasの再実行なし。

## 520. 旧版解放の通知を省くと回収待ちはどれだけ増えるか

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/4df0ec9) · [60試行](measurements/register520.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_notifications.py)

![解放間隔と通知による回収頻度・待ち件数・見送り回数](measurements/register520.svg)

§519の回収量を全方式で最大8件の同じ HistoryRamp に統一。wake は旧版解放時に通知し、miss は同じ制御器で全通知を省略。full は解放時に待機をリセットする HistoryThrottle。いずれも最大16更新まで見送れる。regular は16更新間隔、jitter は8・12・20・24更新を各4回、シードごとに並べ替えた。WSL ext4、CPU 2–3、release、別ファイル履歴。各256更新、最大4版保持、10シードごとに6条件の順番をシャッフル。保持版の読み取りと競合検出、回収完了、再オープン後の値を全試行で確認した。

|間隔|方式|最終回収込み更新/秒 (最小–最大)|p50 ms|p99 ms|更新中の回収回数|最大回収待ち件数|解放後の最大見送り更新数|次の更新で回収を実行 /120|
|---|---|---:|---:|---:|---:|---:|---:|---:|
|jitter|full|178.4 (42.1–219.5)|5.21|16.15|90.5|16|0|120|
|jitter|miss|194.0 (43.0–217.9)|4.59|11.89|35|34|15.5|12|
|jitter|wake|197.3 (43.0–218.1)|4.63|9.73|43|16|0|120|
|regular|full|182.7 (42.0–221.8)|4.85|15.79|92|8|0|120|
|regular|miss|191.6 (43.0–224.5)|4.40|15.28|38|24|16|20|
|regular|wake|197.0 (43.7–233.6)|4.63|12.63|40|8|0|120|

最右列は10試行の合計、他は試行中央値。更新直後の回収待ちは回収可能になった履歴だけを数えた。見送りは次の回収呼び出しまでの更新数で、最後まで未実行なら終了時回収で打ち切る。1試行256件のため p99.9 は最大値と同じになり掲載していない。

不規則な解放では通知により最大回収待ちが34件から16件に減った。定期解放でも24件から8件に減り、通知は待ち時間の上限を抑えるのに役立った。更新速度は試行間の振れが大きく、通知による高速化は断定できない。通知がなくても安全性の判定は毎回収時に行う。

§519の history_latency テストを再ビルドし、taskset -c 2-3 python3 release_notifications.py テスト実行ファイル measurements/register520.csv と python3 plot_notifications.py で再現。書式、対象Clippy、通常テスト1件、手動60試行が成功。計測用の変更のみでLean・Aeneasは再実行していない。

## 521. 通知を逃したときの回収待ちと不規則な解放列の上限

[Lean 4 の証明](https://github.com/YoshiakiNishimura/persist-collections/commit/c583c09)

missedReleaseDebt は回収可能な履歴が d 件あり、次の解放までに n 回の判定がある場合を扱う。通知を逃し見送り残数が r のとき、各回収が成功して最大 b 件を処理すると残りは max(0, d − max(0, n − r) × b) になる。通知ありでは既存の gateDrains により r をゼロとみなせる。

jitterReleaseBound は初期残数ゼロから任意の有限な解放列を扱う。各区間で新たに対象となる件数が、その区間の保証回収量（通知がない場合は最大見送り分を引いた回数 × b）以下なら、次の解放までに毎回空になる。さらに通知ありで新規対象が P+b 件以下、通知なしで P 件以下なら、各判定後の待ち件数は P 以下。§520 の wake では b=8、解放量は最大24件、間隔は最短8更新なので P=16 で成立する。定期解放では P=8。miss の実験では最短間隔が見送り上限より短く、この十分条件は使えない。I/O失敗や実時間の保証は含まない。

Leanビルドと公理検査、書式、Clippy、Rustライブラリ・関連統合テスト・選択した文書例に成功。既存のAeneasカーネルを再抽出し Types と Funs の一致を確認した。今回の上限はスケジューラの数学モデルに対する証明で、Rustの全ファイル操作を抽出してはいない。

## 522. 通知を逃しても次の解放までに回収できる見送り上限

[RustとLean 4](https://github.com/YoshiakiNishimura/persist-collections/commit/db3a62a) · [60試行](measurements/register522.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_notifications.py)

![通知を使わない回収間隔の設計と計測](measurements/register522.svg)

HistoryReleaseGate::for_release_interval は1回に回収できる件数 B、同時に回収可能になる最大件数 D、解放間の最小判定回数 N を正の整数で受け取り、最大見送り回数を N − ceil(D/B) に設定する。負になる場合は None。既存の new と wake も引き続き利用できる。値は呼び出し側が指定し、実行時の自動推定はしない。

§520と同じ環境・10シードで比較。interval と miss は全通知を省き、wake は全通知を受ける。miss と wake は上限16回。interval は B=8 とし、定期解放では D=16、N=16 から14回、不規則な解放では D=24、N=8 から5回に設定した。

|間隔|方式|最終回収込み更新/秒 (最小–最大)|p50 ms|p99 ms|更新中の回収回数|最大回収待ち件数|解放後の最大見送り更新数|次の更新で回収を実行 /120|
|---|---|---:|---:|---:|---:|---:|---:|---:|
|jitter|interval|202.5 (42.9–219.5)|4.58|12.78|61|24|5|22|
|jitter|miss|195.5 (43.2–215.9)|4.52|13.24|35|34|15.5|12|
|jitter|wake|188.9 (30.2–209.9)|4.68|15.77|43|16|0|120|
|regular|interval|188.9 (31.3–217.2)|4.80|15.51|40|16|14|10|
|regular|miss|193.4 (43.5–221.9)|4.73|15.47|38|24|16|20|
|regular|wake|186.0 (43.1–211.8)|4.69|16.11|40|8|0|120|

最右列以外は試行中央値。interval の全20試行で、各解放区間の末尾に回収可能な履歴が残っていないことを確認。不規則な解放では miss に比べ回収待ちの最大値の中央値が34件から24件に下がる一方、回収回数は35回から61回に増えた。信頼できる通知がある場合、wake は43回で最大16件に抑えた。速度差は試行間の振れに比べ小さい。

Lean の intervalFits、intervalOptimal、intervalSafe は丸め計算の範囲、容量条件を満たす最大の見送り回数、任意の通知列についての§521との接続を示す。初期残数ゼロ、宣言した解放量・間隔の遵守、判定の継続、毎回の回収成功と対象件数までの予算消化が前提。実時間やディスク使用量の上限を保証しない。ファイルの削除可否は引き続き既存の回収器が決定する。

§520のコマンドで出力名を register522.csv に変え末尾に --interval を追加、python3 plot_notifications.py 522 で集計。計測後にClippyの指摘に従い除算の分母を同じ正の値の NonZeroU64 として渡すよう修正した。書式、Clippy、Rustライブラリ・関連統合・選択文書例、Leanビルドと公理検査が成功。既存Aeneasカーネル再抽出の Types・Funs は一致。新しいコンストラクタは手書きの数学モデルで検証し、直接抽出はしていない。

## 523. 点検索と範囲検索の比率を変えた5製品比較

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/9d8231b) · [294試行](measurements/register523.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_mix.py)

![同じ開始キーを使った単一クライアントの検索速度](measurements/register523.svg)

§509と同じWSL ext4、CPU 2–3、release。値の合計256 MiB、前半512 B、後半1,536 B。各条件の開始前に専用ファイルを同期し、ゲストの常駐ページがゼロであることを確認。ホスト・SSDのキャッシュは制御していない。最初の点検索1回を除き、各試行は300要求。開始位置は128件刻みの重複しないスロットで、3種類の負荷でも同じ列を使う。混合は10回に1回が範囲検索。範囲幅は8・32・128件を順番に使った。7方式の順番を回転・反転し各14試行。全結果のキー順・件数・値を照合し、取得結果は所有する形で返す。

|方式|点のみ 要求/秒|点90%・範囲10% 要求/秒 (最小–最大)|範囲のみ 要求/秒|混合の点 p50 / p99 µs|混合の範囲 p50 / p99 µs|混合入力 MiB|
|---|---:|---:|---:|---:|---:|---:|
|PC 領域別先読み|5,426|4,380 (3,123–6,394)|3,047|173 / 549|262 / 925|5.2|
|PC 葉ごと|5,357|3,573 (2,521–4,556)|937|160 / 503|662 / 4,103|4.4|
|PC mmap|3,293|2,189 (1,730–2,862)|589|265 / 738|1,074 / 6,045|4.4|
|SQLite|3,347|2,914 (2,203–3,547)|1,465|285 / 850|675 / 1,593|23.9|
|redb|3,896|3,334 (1,782–4,085)|1,395|221 / 626|646 / 2,211|14.6|
|LMDB|1,648|1,654 (1,325–1,835)|1,655|7 / 5,192|18 / 4,689|319.6|
|RocksDB|6,926|3,845 (2,851–5,220)|589|127 / 302|809 / 5,244|5.3|

各列は試行中央値。要求/秒は取得処理の合計時間から換算し、オープン・照合を除く。混合の範囲は30回なので p99 は試行内最大値。入力はプロセス全体の ru_inblock 換算。PC 領域別は密なキーと値サイズ境界を既知として範囲を先読みする。点検索経路は葉ごとと同じ。mmap は先読みを併用していない。その他の設定は§509参照。

同じ試行の PC 領域別 / RocksDB の速度比中央値は、点のみ0.80倍（14回とも下回った）、混合1.31倍（10回上回った）、範囲のみ5.10倍（14回とも上回った）。混合で範囲検索が取得時間に占めた割合の中央値は PC 領域別17%、RocksDB 52%。点のみの p99 は PC 507 µs、RocksDB 286 µs。点の遅延差の原因は未特定。すべて存在するキーで、集中アクセスや更新との混在は含まない。

§509の2実行ファイルを再ビルドし、range_sweep.py の出力名を register523.csv、末尾引数を --mix に変更して実行。python3 plot_mix.py で集計。Rust例のClippyとテスト用ビルドを確認（単体テスト0件）。計測器のみ変更し、Lean・Aeneasは再実行していない。

## 524. 点検索をオープン時間と読み出し回数に分解

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/d8d1b1d) · [125試行](measurements/register524.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_point_io.py)

![301件の点検索と読み出し回数](measurements/register524.svg)

§523と同じ値256 MiB、WSL ext4、CPU 2–3、release。同じ301個の離れた開始キーで、各試行前にゲストのファイル常駐ページがゼロであることを確認。PC は予測した葉の予算と配置境界をOSページの1・2・4倍とし、4 KiB は既存の固定バッファ、それ以上は同じ予算の再利用バッファを使用。normal はアクセス助言を指定せず、他のPC条件は Random。キャッシュ予算はPC分岐とRocksDBブロックで各1 MiB。方式順を回転・反転して各20回、別途 strace 各5回。全件の値を照合した。

|方式|点検索/秒 (最小–最大)|p99 µs|開始処理 ms|開始＋301検索 ms|入力 MiB|ファイル計 MiB|検索中 pread64 回|要求 MiB|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|PC 4 KiB|5,159 (2,461–6,271)|482|0.55|59.27|1.93|330.3|836|2.14|
|PC 8 KiB|5,621 (3,705–6,695)|430|0.48|54.22|2.77|273.5|736|3.15|
|PC 16 KiB|5,158 (4,224–6,371)|499|0.55|59.40|4.99|333.1|694|5.42|
|PC 8 KiB normal|6,361 (5,391–7,957)|428|0.50|48.26|2.81|273.5|736|3.15|
|RocksDB|6,501 (3,799–8,459)|284|11.07|57.88|3.59|261.9|301|1.20|

各列は試行中央値。点検索/秒と p99 は先頭を除いた300件、開始処理はDBを開いて検索準備が整うまで（RocksDBはイテレータ作成も含む）。合計は開始処理と各検索時間の和で、プロセス起動や照合時間を除く。入力はプロセス全体の ru_inblock 換算、ファイル計は論理サイズ。別計測の呼び出し数と要求量はメインスレッドの検索区間のみ。物理デバイスの要求数とは異なる。

PC 8 KiB normal は開始込み48.26 ms、RocksDBは57.88 ms。一方、点検索自体の p99 は428 µsと284 µs。PCは約2.45回/件の読み出しを要した。16 KiB化は回数を削減したが要求量が増え、速度は上がらなかった。分岐の初回読み込みと単一ページを複数回に分けて読む影響は未分離。既定値は変更していない。

§523の2実行ファイルを再ビルドし、strace を PATH に追加し taskset -c 2-3 python3 cold_points.py Rust実行ファイル C++実行ファイル measurements/register524.csv、python3 plot_point_io.py で再現。Rust例のClippyとテスト用ビルド確認（単体テスト0件）。計測器のみ変更し、Lean・Aeneasの再実行なし。

## 525. 点検索の追加読み出しはどこで発生するか

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/44e00a5) · [125試行](measurements/register525.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_point_io.py)

![開始処理を含む時間と検索中の読み出し回数](measurements/register525.svg)

§524の環境・試行方法でPCは8 KiB配置に固定。専用の一括構築直後のファイルでは葉の後ろに分岐が並ぶ。tail は検索キーに依存せず、開始処理で分岐キャッシュ予算と同じ1 MiBを末尾から読み、バッファを破棄してOSキャッシュに任せた。通常の更新後にもその位置に全分岐があるとは限らない。Normal はアクセス助言の指定なし。

|方式|点検索/秒 (最小–最大)|p99 µs|開始処理 ms|開始＋301検索 ms|入力 MiB|ファイル計 MiB|検索中 pread64 回|要求 MiB|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|Random|5,810 (3,934–6,949)|495|0.53|52.72|2.77|273.5|736|3.15|
|Random + tail|6,604 (4,501–8,808)|272|1.98|47.92|3.36|273.5|736|3.15|
|Normal|6,358 (4,508–8,201)|459|0.48|48.23|2.81|273.5|736|3.15|
|Normal + tail|6,701 (4,862–8,548)|315|1.97|47.33|3.36|273.5|736|3.15|
|RocksDB|6,538 (3,970–8,024)|317|12.80|58.46|3.59|261.9|301|1.20|

各列は試行中央値。時間計測は各20回。別の各5回で get_binary_with_span が返す検証済み葉レコードの範囲と、検索区間の pread64 開始位置を照合。PC の5シードで葉に対する読み出しは各301回、その他は433〜449回で全て末尾1 MiBに入った。ページのミス数は713〜720回で、葉301回を引くと分岐ミスは412〜419回。1ページを読むのに複数回の呼び出しが必要な場合があり、分岐ミス数と呼び出し数は異なる。

Random の最初の1件を除く30件の平均時間の中央値は274 µsから153 µsに短縮した一方、末尾30件は131 µsから144 µsになった。先読みは開始時の遅延を減らすが、呼び出し数は同じで入力も増えた。長期利用時や少数要求での損益は未確定。OSキャッシュと一時メモリのための追加コストがある。

§524の計測器を再ビルドし cold_points.py の出力を register525.csv、末尾引数を --tail とする。python3 plot_point_io.py 525 で集計。Rust例のClippyとテスト用ビルドを確認（単体テスト0件）。計測器のみ変更し、Lean・Aeneasは再実行していない。

## 526. 確定済み領域の末尾をセッションに保持する

[実装・Lean証明・テスト](https://github.com/YoshiakiNishimura/persist-collections/commit/11dddf2) · [125試行](measurements/register526.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_point_io.py)

![末尾保持による点検索の読み出し回数](measurements/register526.svg)

Unix では ReadSession::cache_committed_tail(budget) で保持するバイト数を指定できる。既定は無効。0で解放し、設定時はその版の確定済み末尾までしか読まない。点検索でデコード済みページが見つからないときに参照する。レコードの先頭が保持範囲より前なら通常の読み取りを使う。長さとデコードに従来の検査を適用する。追加のメモリはセッションごとに必要。保持バイト数はデコード済みキャッシュ予算と別枠。

§525と同じWSL ext4、CPU 2–3、release、8 KiB配置。Normal はOS助言なし、warm は開始時に末尾1 MiBを読んで破棄、retain は同じ量を保持。入力は各プロセス全体、検索時の pread64 は別計測。時間は各20試行、呼び出しは各5試行の中央値。

|方式|点検索/秒 (最小–最大)|p99 µs|開始処理 ms|開始＋301検索 ms|入力 MiB|ファイル計 MiB|検索中 pread64 回|要求 MiB|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|Normal|5,083 (2,705–6,325)|545|0.63|60.15|2.81|273.5|736|3.15|
|Normal + warm|5,724 (2,984–8,673)|401|1.95|54.85|3.36|273.5|736|3.15|
|Normal + retain|6,154 (2,991–8,106)|376|2.09|51.58|3.36|273.5|301|2.35|
|Random + retain|5,939 (2,517–7,412)|342|2.00|52.69|3.36|273.5|301|2.35|
|RocksDB|5,479 (2,187–7,984)|382|12.85|67.61|3.59|261.9|301|1.20|

Normal + retain は全5シードで葉301回、分岐0回。Normal と比べた速度比の中央値は1.165倍（20回中16回で高速）、開始込み時間比は0.872倍。Normal + warm に対する速度比は0.995倍（10勝10敗）。OSへの先読みだけでも同程度の速度が得られた。保持の利点は読み出し呼び出しの削減であり、メモリが逼迫する場合の効果は未測定。一括構築後に更新を繰り返すと分岐が末尾に集中するとは限らない。

Lean の tailLookupExact と retainedTailBound は不変な確定バイト列を前提に、保持範囲からの相対参照と通常参照のデコード結果の一致、予算上限を示す。Rustは空の木、部分保持、無効化、更新・コンパクション後の新旧版を検査。書式、Clippy、ライブラリ330件、関連統合175件、選択文書例3件が成功。既存Aeneasカーネルの再抽出結果も一致。新しいI/O処理自体は直接抽出していない。

再現は§525の出力を register526.csv にし、--tail を --retain に変更。python3 plot_point_io.py 526 で再集計する。

## 527. 開始後にOSのキャッシュを解放して末尾保持を再比較

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/c7cba16) · [180試行](measurements/register527.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_eviction.py)

![キャッシュを維持した場合と解放した場合の点検索p99](measurements/register527.svg)

§526のPC、OS助言指定なし、WSL ext4、CPU 2–3、release。各試行前に専用ファイルを同期しゲスト常駐ゼロを確認。plain は通常、warm は末尾1 MiBを読み捨て、retain は同じ範囲を保持。開始処理後、検索前に子プロセスを一時停止。解放1では親が専用の pages.0 だけに DONTNEED を指定し、mincore で常駐ゼロを確認した。解放0は常駐数の確認のみ。ホスト全体のキャッシュ操作は行っていない。実メモリ制限や継続的なメモリ逼迫を再現したものではない。

|解放|方式|常駐ページ 前 → 後|点検索/秒 (最小–最大)|p99 µs|開始＋301検索 ms|入力 MiB|検索中 pread64 回|
|---|---|---|---:|---:|---:|---:|---:|
|0|plain|1 → 1|5,186 (2,845–7,426)|676|59.75|2.81|738.5|
|0|warm|257 → 257|6,088 (2,717–8,980)|453|51.81|3.36|738.5|
|0|retain|257 → 257|6,677 (4,295–7,968)|549|47.58|3.36|301|
|1|plain|1 → 0|5,633 (3,206–6,981)|613|55.52|2.82|738.5|
|1|warm|257 → 0|5,763 (3,813–8,490)|546|54.54|3.82|738.5|
|1|retain|257 → 0|5,894 (4,029–7,890)|572|53.70|3.36|301|

各列は試行中央値。順番を回転・反転し各24試行、呼び出しは独立に各6試行。開始と検索の合計には停止・解放・照合時間を含めない。取得値の全バイトと開始キー列を照合。解放した場合、retain は warm より入力が0.46 MiB少なく、検索中の読み出しも301回に減った。一方、同じ試行の速度比中央値は1.043倍で、24回中13回の勝ちにとどまった。解放しない場合も13勝。追加メモリに見合う速度改善が常に得られるとは言えず、既定は無効のままとする。

§526と同じ環境でRust例を再ビルドし、taskset -c 2-3 python3 tail_eviction.py Rust実行ファイル measurements/register527.csv と python3 plot_eviction.py で再現。計測例のClippyとテスト用ビルド確認（単体テスト0件）。計測器のみ変更しLean・Aeneasの再実行なし。

## 528. 64 MiB制限で集中する点検索を3周したときの差

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/7689dc0) · [49試行・147周](measurements/register528.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_repeat_pressure.py)

![メモリ上限64 MiBでの反復点検索](measurements/register528.svg)

WSL ext4、CPU 2–3、release。各試行で新しいcgroupを作り memory.max=64 MiB、memory.swap.max=0 を確認。制限は計測用のシェル・Python親プロセス、DB、課金対象のファイルキャッシュを含む。§523の値256 MiBに対し、キー順位の −0.7 乗を重みとして復元抽出した12,288要求を同順で3回実行。各列の異なるキー数は10,328〜10,445。小さいキーほど値が小さい。7シードで方式順を回転。開始前に専用DBファイルのゲスト常駐ゼロを確認し、全要求でキー列と値の全バイトを照合。OOMによる強制終了はなかった。

|方式|1周目 件/秒|2周目 件/秒|3周目 件/秒 (最小–最大)|3周目 p50 µs|p99 µs|3周合計入力 MiB|memory.events max|
|---|---:|---:|---:|---:|---:|---:|---:|
|PC plain|12,753|18,542|24,259 (14,709–25,838)|2.5|249|178.5|785|
|PC warm|15,105|18,800|22,585 (16,685–30,293)|2.5|249|172.0|764|
|PC retain|13,508|18,199|20,402 (12,867–26,964)|2.6|282|173.1|727|
|SQLite|12,537|17,886|20,966 (14,690–22,610)|4.8|256|173.5|764|
|redb|10,673|464,110|503,062 (15,573–573,442)|1.9|7|50.8|0|
|RocksDB|9,255|323,521|330,839 (312,010–365,607)|2.8|6|52.5|0|
|LMDB|502|489|492 (473–529)|11.5|8608|103066.6|632291|

各列は試行中央値。速度は検索時間合計から換算し初期化と照合を除く。入力は子プロセスの ru_inblock 換算で、ユーザーcgroupの io.stat は提供されていない。入力・メモリ統計は1試行全体の値で、CSVの各周に同じ値を記録。max は上限超過を試みたイベント数で、ページフォルト数とは異なる。

PC は8 KiBの葉と1 MiBの分岐キャッシュを使い、warm は末尾1 MiBを読み捨て、retain は保持。3周目の通常方式は24,259件/秒でSQLiteを上回った一方、RocksDBは330,839件/秒だった。RocksDBの入力は全3周で52.5 MiB、PCは178.5 MiBで、分岐の末尾保持だけでは差を解消できなかった。redb は試行間の振れが大きい。LMDBは既定の先読みを使い、ゲスト内の入力換算が約101 GiBに達した。ホストSSDの物理読み取り量とは区別する。結果は同一列を繰り返す場合に限定される。

§523のRust例とC++計測器を再ビルドし、WSLネイティブのTMPDIRとユーザーsystemdを使い python3 -B repeat_pressure.py Rust実行ファイル C++実行ファイル measurements/register528.csv、python3 plot_repeat_pressure.py で再現。Rust例のClippyとテスト用ビルド確認（単体テスト0件）。計測器のみ変更、Lean・Aeneas再実行なし。

## 529. 64 MiB制限で葉の配置と検索結果キャッシュを分離

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/fbdc5e5) · [49試行・147周](measurements/register529.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_repeat_pressure.py)

![反復検索と葉の読み出し単位、各周別の横軸](measurements/register529.svg)

§528と同じシード・キー列・上限。7条件の順番を回転し、全キーと値を照合。横軸は各周で独立。PC はOSページ1枚（4 KiB）と2枚（8 KiB）を葉の予算と配置境界に使用。4 KiB は固定バッファ、8 KiB は再利用バッファ。各配置で1 MiBの分岐キャッシュを使い、追加の FIFO は同一版の検索結果を最大12,288件、同じ cgroup 内に保持する。LMDB NR は MDB_NORDAHEAD を使用。

|方式|1周目 件/秒|2周目 件/秒|3周目 件/秒 (最小–最大)|3周目 p50 µs|p99 µs|3周合計入力 MiB|memory.events max|
|---|---:|---:|---:|---:|---:|---:|---:|
|PC 8K|12,278|15,595|16,146 (14,729–22,002)|3.0|467.59|174.9|754|
|PC 4K|12,921|698,138|750,848 (100,614–855,230)|1.2|2.98|48.6|0|
|8K FIFO|11,697|3,660,966|4,300,994 (3,187,328–5,129,031)|0.2|0.81|76.0|174|
|4K FIFO|13,159|3,344,278|4,406,323 (1,538,057–5,229,864)|0.2|0.80|48.6|23|
|SQLite|11,740|17,722|19,728 (13,474–24,463)|5.8|316.50|170.8|712|
|RocksDB|10,245|261,124|319,304 (267,320–343,152)|3.1|6.82|52.5|0|
|LMDB NR|11,100|1,433,866|1,379,687 (1,057,105–1,548,547)|0.6|1.81|32.7|0|

各列は試行中央値。PCで結果キャッシュを使わない場合、4 KiB配置の8 KiB配置に対する速度比（同一シードの比の中央値）は初周1.10倍、3周目44.89倍。入力が174.9 MiBから48.6 MiBに減り、上限への到達頻度も下がった。読み出し単位が小さいほど常に速いとは限らない。§524の単発検索では8 KiB配置が優位で、4 KiB配置はファイルも大きかった。

FIFO の容量が重複を除いたキー数を超えるため、2周目以降は全要求が結果キャッシュに当たる。所有する値の取得だけを計時しており、照合や通信は含めない。他製品にこの追加キャッシュは付けていない。LMDB は既定の先読みで大量の入力があった§528から大幅に改善した。両節の比較は別実行であり、設定の違いと環境変動は分離していない。

§528のRust例を再ビルドし、測定出力を register529.csv に変えて --layout を追加、python3 plot_repeat_pressure.py 529 で再現。Rust例のClippyとテスト用ビルド確認（単体テスト0件）。既存APIを使う計測器の変更のみでLean・Aeneasは再実行していない。

## 530. 毎周異なる点検索では結果キャッシュの優位が消えた

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/913ee85) · [49試行・147周](measurements/register530.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_repeat_pressure.py)

![同じ分布から新しく抽出したキーの検索速度](measurements/register530.svg)

§529と同じ64 MiB・スワップなしのcgroup、WSL ext4、CPU 2–3、release、値256 MiB。初周の12,288要求は同じで、その後も同じ分布から独立に抽出し、連続する36,864要求を3区間に分けた。重複は許す。各7シードで方式順を回転し、全要求でキーと値を照合した。1周ずつの横軸は独立。

|方式|1周目 件/秒|2周目 件/秒|3周目 件/秒 (最小–最大)|3周目 p50 µs|p99 µs|3周合計入力 MiB|memory.events max|
|---|---:|---:|---:|---:|---:|---:|---:|
|PC 8K|15,639|21,145|21,441 (18,285–23,919)|2.7|248.53|181.8|709|
|PC 4K|15,256|23,580|23,116 (21,857–26,535)|2.3|216.54|108.9|328|
|8K FIFO|15,120|18,885|19,296 (15,757–21,257)|4.5|255.77|193.0|873|
|4K FIFO|15,925|20,571|18,115 (15,657–22,606)|4.8|235.28|121.9|400|
|SQLite|13,889|17,404|17,715 (12,396–20,422)|6.1|272.30|187.8|785|
|RocksDB|12,021|16,503|16,599 (11,103–17,887)|7.6|262.96|121.4|391|
|LMDB NR|12,569|18,307|15,946 (14,889–17,715)|1.9|287.20|77.4|119|

各列は試行中央値。PC 4 KiB配置の3周目は23,116件/秒。FIFOを加えると18,115件/秒で、入力は108.9 MiBから121.9 MiBに増えた。データ全体に対して少ないキーを繰り返す§529の速度は、この負荷には当てはまらない。計測列のダイジェストを照合した別のFIFOシミュレーションによる推定ヒット率は順に15.5%、22.1%、21.9%。実際のヒット数やメモリ内訳は未計測。次の比較では、再利用されるまで結果を保持しない方式を検討する。

§529の両計測器を再ビルドし、出力を register530.csv、末尾引数を --independent に変えて python3 plot_repeat_pressure.py 530 で集計。Rust例のClippyとテスト用ビルド確認（単体テスト0件）。計測器のみ変更、Lean・Aeneasは再実行していない。

## 531. 再訪時だけ検索結果を保持する場合

[実装・Lean 4・テスト](https://github.com/YoshiakiNishimura/persist-collections/commit/cfe76b558202e19487c7c47536dce6bcd847ccac) · [独立抽選](measurements/register531.csv) · [同一列](measurements/register531-replay.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_result_admission.py)

§530 の PC 4 KiB 配置、値合計256 MiB、WSL のメモリ上限64 MiB、swapなし。固定版で各周12,288件、3周。独立抽選と同一列の反復を分離し、各6シードで実行順を全順列に変更。全件の値を照合。Bypass は結果保持なし、FIFO は最大12,288件、Second touch は同じ FIFO に加え、キーを12,288で割った余りごとに直近のミスキーを記録し、一致した場合のみ登録。衝突は登録機会を減らす。記録領域も制限内に含む。

![3周目の速度。左右で尺度が異なる](measurements/register531.svg)

|抽選|結果保持|1周目 件/s|2周目 件/s|3周目 件/s（最小–最大）|3周目 p99 µs|3周合計入力 MiB|
|---|---|---:|---:|---:|---:|---:|
|Independent|Bypass|16,590|22,011|22,503 (20,685–23,241)|224.39|106.4|
|Independent|FIFO|15,740|19,948|18,940 (15,623–20,765)|245.00|123.9|
|Independent|Second touch|17,226|22,256|21,460 (20,413–26,515)|237.94|107.5|
|Exact replay|Bypass|15,472|735,704|764,990 (527,211–842,366)|2.23|49.1|
|Exact replay|FIFO|15,819|3,984,353|5,062,161 (4,290,708–5,736,944)|0.77|49.2|
|Exact replay|Second touch|16,885|609,481|1,169,426 (78,865–1,336,743)|2.47|49.1|

各列は中央値。入力は子プロセスの ru_inblock 換算値で、物理SSDの転送量は未計測。独立抽選の3周目は再訪時登録で FIFO 比13.3%改善、保持なし比4.6%低下。同一列では FIFO が最速で再訪時登録のばらつきも大きい。既存APIの既定は全件登録を維持し、登録判定を呼び出し側で選べるようにした。

§530 と同じ手順で repeat_pressure.py の末尾を --second と --replay-second に変え、上記CSV名で保存して python3 plot_result_admission.py。Lean の admittedReadsExact は固定版とミス時の読み取りの一致を仮定し、登録拒否を任意に繰り返しても返答列が一致することを証明。RustのロックやI/Oエラーは対象外。既存Aeneas対象の再抽出は一致（新API自体は未抽出）。Rust はライブラリ330件、対象統合176件、選択した文書テスト3件が成功。

## 532. 値を保持する前にキーだけで再利用を予測する

[実装と証明](https://github.com/YoshiakiNishimura/persist-collections/commit/b979895628ca1a17c3296bc231d3276c0c358a64) · [独立抽選](measurements/register532.csv) · [反復](measurements/register532-replay.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_result_admission.py)

§531 の同条件、各6試行、全順列、全件照合。Claudeの提案に基づき、結果保持なしで開始し、キーが16の倍数のときだけ768件のキー専用FIFOを更新する。標本192件ごとにヒットの節約額とミスの負担を比較し、前者が大きければ結果FIFOを使い、小さければ保持をやめる。同額なら現状維持。今回は双方の単価を1とした実験設定。標本率・窓・単価は利用者が選択可能。剰余抽出はキー分布により偏る。

![3周目、パネルごとの尺度](measurements/register532.svg)

|抽選|方針|1周目 件/s|2周目 件/s|3周目 件/s（最小–最大）|3周目 p99 µs|3周合計入力 MiB|
|---|---|---:|---:|---:|---:|---:|
|Independent|Bypass|15,932|19,740|20,395 (16,568–25,443)|276.90|107.4|
|Independent|FIFO|15,463|20,142|18,712 (15,478–19,767)|247.88|126.6|
|Independent|Shadow FIFO|15,235|23,746|21,375 (15,722–22,439)|252.19|109.0|
|Exact replay|Bypass|16,286|702,889|776,909 (38,855–842,870)|3.50|49.1|
|Exact replay|FIFO|15,088|3,913,279|4,665,802 (4,436,932–5,096,190)|0.77|49.2|
|Exact replay|Shadow FIFO|16,913|342,033|1,893,896 (122,836–1,963,521)|3.40|49.7|

中央値。入力は子プロセスの ru_inblock 換算。照合済みキー列からの切替位置の推定では、独立抽選は全試行で保持なしを継続。固定の保持なしとは読み取り経路も異なり、中央値の差を高速化とは判断できない。同一列では13,505～14,594件目に初めて保持を開始し、2周目は登録負担を払い、3周目も固定FIFOの約41%にとどまった。切替位置は実行中のカウンター値ではない。

§531 の末尾引数を --shadow と --replay-shadow に変更し、python3 plot_result_admission.py 532 で再集計。Lean の adaptiveReadsExact で固定版に一致する読み出しを仮定し、状態付き方針が切り替え時にローカル保持を消去しても結果列が一致することを証明。選択の最適性やRustコード全体の同値性は対象外。既存Aeneas対象再抽出一致、新方針は未抽出。Clippy、ライブラリ330件、対象統合177件、文書3件成功。

## 533. 反復と独立抽選の順序を入れ替えたときの適応遅延

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/e7d0a20e694d43f0111ee8060b9d84ddfc4d8635) · [反復先行](measurements/register533-first.csv) · [独立先行](measurements/register533-last.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_phase533.py)

Claudeと相談し、§532と同じ固定版・容量・3方式で、シードごとに同じ二つの負荷を逆順でも実行した。first は前半3周が同一列反復、last は後半3周が同一列反復。残りは独立抽選。各試行はファイルのゲスト側常駐ゼロから開始し、途中のリセットなし。各周12,288件、合計73,728件のキーと値を照合。6試行で全順列。全体速度は各試行の検索時間の合計から求めた。各列は中央値、括弧内は最小～最大。入力はプロセス全体の ru_inblock 換算で、周別の物理I/Oは未計測。

![周別の件数毎秒。列ごとに独立した尺度](measurements/register533.svg)

|反復位置|方式|1 件/s|2|3|4|5|6|全体 件/s|4周目 p99 µs|入力 MiB|
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|first|Bypass|17,011|821,936|924,847|21,748|22,318|23,658|30,570 (27,751–33,165)|210.4|142.6|
|first|FIFO|14,917|4,218,858|5,192,746|20,687|19,360|21,596|28,912 (24,470–30,561)|227.3|152.3|
|first|Shadow|16,982|403,187|2,235,718|19,420|19,604|19,371|28,045 (23,126–29,351)|222.1|137.6|
|last|Bypass|15,728|22,354|23,026|21,788|27,962|161,818|23,912 (22,568–27,142)|241.0|181.2|
|last|FIFO|15,503|20,751|19,658|21,799|977,856|3,024,151|27,863 (21,396–31,083)|226.3|156.7|
|last|Shadow|17,103|20,965|21,448|18,859|18,410|326,133|23,725 (18,095–26,736)|298.6|167.2|

反復先行の全体中央値は保持なし、独立先行では固定FIFOが最高。Shadowはどちらでも最高値に届かず、試行範囲も重なる。照合済みの列で判定を再現すると、反復先行では独立抽選の開始から2,019～4,708件後に保持を停止。独立先行では反復開始から12,965～14,869件後に保持を開始すると推定した。観測に1周以上かかり、さらに実際の値の登録が必要になる。切替時点は推定であり、遅延の原因別寄与は未分離。

§532 の release バイナリで --repeat-first と --repeat-last を使い、上記CSV名に出力して python3 plot_phase533.py。計測用Pythonのみ変更し、Rust・Lean・Aeneasは§532の検証結果を使用。

## 534. 反復を予告できる場合と1周遅れて通知する場合

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/4d881e45c5f9eff6f8d2047636a7ffe6e50bf21d) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_phase533.py)

§533 の同一キー列、各周12,288件、64 MiB制限、同じ固定版の Reader で全方式を比較。firstは反復→独立抽選、lastは独立抽選→反復。反復中のみFIFOを使うようにアプリが指示する想定で、初期方針を設定し、4周目または5周目の最初の検索時間に切替とローカル保持の消去を含めた。計画を事前に知った場合の参考値で、自動検出の性能とは区別する。各条件6試行、全順列、全件照合。各列は中央値、括弧は最小～最大。入力は全6周合計の ru_inblock 換算。

### 境界で通知

[反復先行](measurements/register534-hint-first.csv) · [独立先行](measurements/register534-hint-last.csv)

![境界で通知。列別尺度](measurements/register534-hint.svg)

|反復位置|方式|1 件/s|2|3|4|5|6|全体 件/s|4周目 p99 µs|入力 MiB|
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|first|Bypass|13,859|662,907|727,789|18,900|18,309|20,160|25,379 (21,446–26,654)|288.5|138.4|
|first|FIFO|13,561|3,829,210|4,958,127|16,176|18,092|18,084|23,116 (20,307–27,623)|309.0|154.5|
|first|Hint|16,321|3,942,780|4,637,416|19,778|19,178|19,622|27,561 (22,685–30,317)|231.7|153.4|
|last|Bypass|17,726|22,576|23,316|24,168|29,809|107,718|27,183 (22,207–29,017)|205.3|170.6|
|last|FIFO|14,775|20,294|19,666|22,261|1,060,155|3,475,884|27,218 (24,940–30,949)|214.8|146.0|
|last|Hint|17,586|21,876|21,117|19,158|3,922,250|5,041,327|29,746 (25,291–35,704)|263.2|134.7|

### 1周遅れて通知

[反復先行](measurements/register534-late-first.csv) · [独立先行](measurements/register534-late-last.csv)

![遅延通知。列別尺度](measurements/register534-late.svg)

|反復位置|方式|1 件/s|2|3|4|5|6|全体 件/s|4周目 p99 µs|入力 MiB|
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|first|Bypass|14,584|728,277|844,802|19,525|19,677|20,606|26,925 (24,190–29,799)|259.5|137.6|
|first|FIFO|12,667|3,626,093|3,951,229|15,209|15,638|19,945|24,054 (20,619–25,577)|306.5|152.3|
|first|Late|13,947|3,484,800|4,467,146|17,327|17,276|18,137|24,040 (20,392–29,029)|295.6|154.5|
|last|Bypass|11,933|19,547|19,083|20,725|26,665|94,862|20,393 (17,832–24,335)|285.3|173.3|
|last|FIFO|14,489|18,893|16,460|14,148|722,959|2,820,153|24,011 (19,211–26,812)|362.8|155.3|
|last|Late|11,906|19,098|21,103|17,338|24,374|3,971,425|21,779 (18,825–23,728)|357.8|158.1|

境界で通知した全体中央値は同じ比較内の速い方の固定方式を反復先行で8.6%、独立先行で9.3%上回った。1周遅れると両順序で固定方式の最高値を下回った。試行範囲は重なり、別系列間で固定方式の数値も変動しているため、通知の遅れだけによる損失率は断定できない。

§533 の Rust 例を再ビルドし、末尾 --hint-first、--hint-last、--late-first、--late-last で計測。python3 plot_phase533.py に hint または late を渡して集計。§532で外れていた§531の smallsecond のPCへの振り分けも復元。Rust例のClippyとテスト用ビルド成功（単体テスト0件）。ライブラリは変更せず、任意の切替を含む§532のLean証明を適用。LeanとAeneasは再実行していない。

## 535. 反復と独立抽選を組み合わせた5製品比較

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/b17f3abf916f4fbb435f4963a47076ae18fe686a) · [反復先行](measurements/register535-first.csv) · [独立先行](measurements/register535-last.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_phase533.py)

WSL Linux ネイティブ領域、ゲストCPU 2–3、検索要求は直列。各プロセスを新規の64 MiB cgroup（swapなし、ラッパー込み）で起動し、DBファイルのゲスト内常駐ゼロを事前確認。ホストのキャッシュは制御していない。値合計256 MiB、262,144件。§533 の各周12,288件、各試行73,728件。first は同一列3周→独立抽選3周、last は逆順。6シードで方式の実行位置を巡回し、全5,308,416件のキー・値と入力列のダイジェストを検証。読み取り専用の固定版で、初期化・照合を除く所有値取得の時間。初回を含む。

PC は4 KiB葉・分岐キャッシュ1 MiB・結果保持なし。PC hint だけが反復区間を事前に知り、区間中は最大12,288件の結果を保持するので別枠。SQLite は8 KiBページ・rowid・mmap無効、redbとSQLiteのキャッシュ設定、RocksDBのブロックキャッシュ設定は各1 MiB。RocksDBは圧縮なし。LMDB NR は MDB_NORDAHEAD。各エンジンの内部メモリや補助スレッドは異なる。

![周別の速度、各列独立尺度。緑は事前情報あり](measurements/register535.svg)

|反復位置|方式|1 件/s|2|3|4|5|6|全体 件/s（最小–最大）|4周目 p99 µs|入力 MiB|最大RSS MiB|
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|first|PC|15,908|725,229|830,861|20,828|20,480|22,402|28,156 (24,041–31,715)|231.1|137.3|11.9|
|first|PC hint|16,127|4,202,692|5,279,929|20,808|20,392|21,201|28,533 (27,721–30,937)|204.3|142.6|16.9|
|first|SQLite|12,975|18,658|20,282|18,231|19,215|18,487|18,430 (15,062–19,519)|280.0|344.3|11.9|
|first|redb|13,417|455,935|495,706|19,976|20,789|18,738|24,253 (17,743–27,161)|263.3|156.7|11.9|
|first|RocksDB|10,930|280,453|303,043|13,282|11,524|13,354|18,129 (16,222–19,212)|310.4|165.0|18.1|
|first|LMDB NR|11,208|1,525,743|1,627,362|18,362|14,375|16,366|21,607 (17,511–26,502)|246.2|99.4|65.8|
|last|PC|9,758|18,892|21,778|19,842|23,219|165,043|18,946 (15,367–25,026)|260.6|162.6|11.9|
|last|PC hint|11,821|16,537|19,179|16,090|3,888,205|4,527,112|22,926 (16,629–27,717)|348.7|146.7|17.2|
|last|SQLite|11,249|15,442|17,340|18,812|15,501|13,411|13,874 (11,962–18,524)|260.0|373.8|11.9|
|last|redb|12,589|17,384|20,882|20,437|25,768|70,803|20,079 (17,916–24,143)|252.4|179.3|11.9|
|last|RocksDB|8,019|10,977|11,670|12,982|10,975|249,915|12,693 (10,494–15,052)|344.2|179.8|18.1|
|last|LMDB NR|10,139|17,340|16,668|14,634|101,567|611,159|18,870 (17,442–20,924)|335.3|102.0|65.8|

各列は試行中央値。入力は全周の ru_inblock 換算、RSS は ru_maxrss。共有マッピング等を含むRSSとcgroup課金量は異なり、LMDBのRSSは64 MiBを超えた。OOM killなし。入力はSSDの物理転送量を示さない。

事前情報なしでは反復先行の全体中央値はPCが最高、独立先行ではredbが最高でPCは約5.6%下回った。試行範囲が重なる。反復先行3周目ではLMDBがPCの約1.96倍で、両順序でLMDBの入力も少なかった。製品間の差だけでは原因を特定できないため、次にPC内で物理アクセス方式を比較する。

§534のRust release例と§530のC++計測器で repeat_pressure.py の末尾に --compare-first または --compare-last を指定し、python3 plot_phase533.py compare で集計。Claudeと比較条件を確認。Pythonのみ変更、Rust・Lean・Aeneasは再実行していない。

## 536. 同じ木で位置指定・先読み抑制・mmapを比較

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/9312c0d1313b9e63eef07b7c106d7349946a1531) · [反復先行](measurements/register536-first.csv) · [独立先行](measurements/register536-last.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_phase533.py)

§535 と同じ6シード、ゲスト側常駐ゼロから開始。WSLネイティブ、256 MiBの値、64 MiB制限、4 KiB葉、1 MiB分岐キャッシュ、結果保持なし。書き手が終了した専用ファイルで、通常の位置指定読み取り（Normal）、ランダムアクセスをOSに通知した位置指定読み取り（Random）、ランダムアクセス指定の読み取り専用mmap（Mapped）を全順列で実行。各周12,288件、全2,654,208件のキー・値を照合。firstは前半3周、lastは後半3周が同一列反復。各列は中央値。入力は全周の ru_inblock 換算で、物理SSDの転送量は未計測。

![各列独立尺度での比較](measurements/register536.svg)

|反復位置|方式|1 件/s|2|3|4|5|6|全体 件/s（最小–最大）|4周目 p99 µs|入力 MiB|最大RSS MiB|
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|first|Normal|10,014|693,484|740,227|15,063|13,981|15,178|18,998 (15,380–25,539)|362.9|134.0|11.9|
|first|Random|9,349|726,107|848,307|13,775|16,904|15,673|19,171 (14,324–22,517)|372.3|92.4|11.9|
|first|Mapped|9,392|1,199,740|1,395,258|14,219|11,876|13,446|17,882 (13,479–20,695)|427.3|99.1|60.0|
|last|Normal|14,737|18,393|18,696|19,410|26,682|111,353|21,892 (15,696–25,135)|292.6|160.5|11.9|
|last|Random|10,623|15,638|18,005|18,411|644,799|721,052|22,425 (14,921–23,512)|287.8|91.4|11.9|
|last|Mapped|11,230|15,151|15,267|16,432|107,717|579,554|20,240 (17,840–22,334)|313.0|101.8|59.9|

反復先行の3周目はMappedがNormalの1.88倍。独立先行の最終周ではRandomがMappedを上回った。RandomはNormalに比べ入力が反復先行で31%、独立先行で43%少ない。全体中央値の差はそれぞれ約1%、約2%で、試行範囲が重なる。入力削減が比例して時間短縮につながるとは言えない。常時mmapを選ぶ根拠も得られなかった。

§535と同じ実行ファイルで --access-first と --access-last を指定し、python3 plot_phase533.py access で集計。Claudeと比較条件を確認。計測用Pythonのみ変更、Rust・Lean・Aeneasは再実行していない。

## 537. 点検索中のメモリ確保要求

[計測器](https://github.com/YoshiakiNishimura/persist-collections/commit/13e9a06666c8993c4196531ad7481c3fc7dd1e80) · [生データ](measurements/register537.csv)

Claudeの提案で物理アクセスとデコードの差を切り分けるため、計時用とは別のreleaseバイナリでRustのグローバルアロケータへの確保・再確保要求を数えた。§536のNormalとMappedで、6シード、各12,288件を3周、順序を交互に変更。全442,368件を照合。時間比較には使わず、メモリ上限や常駐ゼロの指定も行わない。返却する行のコンテナや値の確保は含み、結果照合と記録は除く。

|周|Normal 回/件|Mapped 回/件|要求量から値の長さを引いた差（両方式、B/件）|
|---|---:|---:|---:|
|1|3.268|3.268|283.3|
|2|3.000|3.000|176.9|
|3|3.000|3.000|176.9|

各試行の平均値の中央値。全シードで方式間の要求回数と要求バイト合計が一致した。確保回数から§536の方式間の速度差は説明できない。確保先別の時間は未測定。次は葉のデコード用一時領域を削減できるか、破損検出を維持して調べる。

tools/bench で cargo build --release --locked --features alloc-probe --example mixed_reads の後、python3 probe537.py 実行ファイル 出力CSV。機能を外した通常ビルドで速度を測る。Clippyとテスト用ビルド成功（例の単体テスト0件）。ライブラリ変更なし、Lean・Aeneasの再実行なし。

## 538. 葉を行ベクトルに展開せず検索する

[実装・テスト・Lean](https://github.com/YoshiakiNishimura/persist-collections/commit/3484d2dabda80c7d7307c7719595c06c1c174493) · [時間](measurements/register538-time.csv) · [確保](measurements/register538-alloc.csv) · [集計](https://github.com/YoshiakiNishimura/persist-collections/blob/d0c77d9/tools/bench/plot_leaf538.py)

ReadSession と result_cache::Reader の get_binary_streaming は Postcard の通常の葉を逐次検査する。先頭キー、件数、厳密な昇順、入力の末尾を確認し終わるまで一致した値を返さない。分岐、全ページ保持、標準の葉タグ以外は従来のデコーダを使用。保存形式と既定APIは維持した。

WSL ネイティブ、CPU 2、値256 MiB、4 KiB葉、分岐1 MiB、結果保持なし。§536のメモリ制限を外し、同じ12,288件を3周。8シード、方式とデコーダの順を交替。計時と確保の計測は別ビルドで各1,179,648件照合。3周目の試行中央値、速度の括弧は最小～最大。差はシードごとの速度比の中央値と勝数。

![3周目の速度](measurements/register538.svg)

|方式|件/s|p99 µs|確保 回/件|値の長さを除く要求 B/件|同じ方式のvec比|
|---|---:|---:|---:|---:|---:|
|pread vec|946,868 (724,168–1,009,889)|1.948|3|177.0|—|
|pread scan|999,587 (866,579–1,014,039)|1.876|2|32.0|+1.1% (5/8)|
|mmap vec|1,648,978 (1,319,470–1,810,081)|1.397|3|177.0|—|
|mmap scan|1,633,249 (1,372,901–1,956,851)|1.431|2|32.0|-1.1% (3/8)|

一時領域の確保を1回削減したが、速度は両方式とも一貫した改善を確認できなかった。行数が多い葉では比較回数が増え得る。Claudeと検討し、破損した後続行も検出する差分テストを追加。件数0～17、可変長キー符号、切断、重複、降順、余剰データ、境界違反を従来処理と照合した。

Lean の StreamLeaf.checkedExact は自然数キーとデコード済み行に対し、候補を保持して末尾まで検査する処理が全体の妥当性確認後の検索と一致することを証明。フレームの完全性を入力とし、Postcard自体やRust全体の同値性は未証明。既存Aeneas対象の再抽出一致。Clippy、ライブラリ331件、対象統合177件、文書3件成功。

§537の確保計測ビルドで ALLOC_ONLY=1 python3 leaf538.py 実行ファイル 出力CSV、通常releaseで環境変数を外して同様に実行し、python3 plot_leaf538.py で集計。
