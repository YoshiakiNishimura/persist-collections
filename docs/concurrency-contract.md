# Concurrency contracts for durable point updates

[日本語](#日本語)
[Mixed read/write results · 読み書き混在時の比較](mixed-contracts.md)

Use a generic function to select the caller's synchronization contract at compile time.
The result is the generation of the committed COW root. Returning None removes the key.

```rust
use persist_collections::concurrency::ConcurrencyContract;

fn increment(c: &mut impl ConcurrencyContract<u64, u64>, key: u64)
    -> std::io::Result<u64>
{
    c.update(key, |old| Some(old.unwrap_or(0) + 1))
}
```

| Representation | Who provides exclusion or validation |
| --- | --- |
| SingleOwner(tree) | One owner borrows the handle mutably |
| ExternalExclusive::new(&mut *guard) | Caller supplies an exclusive borrow, e.g. from a mutex guard |
| InternalLock::new(tree) | Pass a mutable binding to a shared reference. The library takes one mutex across read, compute and publication |
| Mvcc(tree) | Open a separate handle per writer. Pin the latest snapshot and validate the key with KeyRange |

SingleOwner is transparent over the handle and ExternalExclusive over a mutable reference.
Neither contains an application mutex or selects a mode at runtime. The borrow checker rejects
two live exclusive borrows. Ownership of a handle does not establish exclusive access to its
directory. Keep storage locks, generation checks and durability barriers in every mode.

Use a deterministic rule on that key only. Do not re-enter the same lock or make irreversible
side effects in a rule. On a stale exclusive handle, refresh or reopen. On an MVCC conflict
(WouldBlock), rerun from a fresh snapshot with a bounded retry policy. An I/O error with an
unknown outcome requires recovery before deciding whether to retry. Use the existing transaction
API for multi-key dependencies, range reads and phantom detection.

## 日本語

単一キーの読み取り・変更・確定を共通の update で扱う。単一所有と外部排他では
アプリケーション用の内部 Mutex を生成しない。外部排他は呼び出し側が渡した可変参照の
有効期間で保証する。別ハンドルからの更新に備え、永続化層のファイルロックと世代照合は残す。
内部ロックは1つの木を共有し、MVCC は書き手ごとのハンドルから最新の版を取得して
KeyRange で検証する。どの方式もロックフリーの進行保証は提供しない。

### 計測

WSL Linux、同一の COW B+木、Postcard、64キーを0で初期化、1回につき1キーを加算して同期。
1条件128回を8試行し、方式の順番を巡回した。各試行後に開き直し、全キーと世代の増分を検査。
全クライアントの合計件数は同じ。4クライアントの単一所有では1つの所有スレッドに要求を送り、
応答を待つ。外部排他は要求ごとにアプリ側で標準 Mutex を取得。各クライアントの未完了要求は最大1件。
別キー条件ではクライアントごとに担当キーを分け、集中条件では全員がキー0を更新した。

件/秒は試行ごとの中央値。遅延は各条件1,024件をまとめた値で、キュー待ち・ロック待ち・再試行を含む。
MVCC の再試行は WouldBlock を数え、1操作あたり128回を上限とした。待ち時間の内訳は未計測。
バッチ処理、WAL、HTTP、読み取り専用クライアントは含まない。

|Clients|Keys|Contract|Ops/s (median)|p50 ms|p95 ms|p99 ms|Retries / 1,024|
|---:|---|---|---:|---:|---:|---:|---:|
|1|sequential|Owner|409|2.35|4.54|7.81|0|
|1|sequential|External|391|2.36|4.89|8.83|0|
|1|sequential|Internal|381|2.39|4.01|6.17|0|
|1|sequential|MVCC|400|2.25|3.99|5.87|0|
|4|partitioned|Owner|383|9.93|14.50|21.58|0|
|4|partitioned|External|385|2.37|13.50|157.52|0|
|4|partitioned|Internal|398|2.28|15.86|160.50|0|
|4|partitioned|MVCC|387|8.60|24.25|37.67|0|
|4|shared|Owner|380|10.04|19.75|26.87|0|
|4|shared|External|357|2.63|23.48|153.06|0|
|4|shared|Internal|314|2.74|9.44|191.66|0|
|4|shared|MVCC|335|7.45|34.69|53.73|1410|

4クライアントが同一キーに集中すると、MVCCは確定回数を超える再試行が発生した。
一方、外部排他と内部ロックは中央値が短くてもp99が長かった。別キーではMVCCの再試行は0回だった。
ストレージの同期を含む短い試験なので、小差からMutex単体のコストや一般的な優劣は決められない。

### 検証の範囲

[Lean 4](../lean/ConcurrencyContract.lean) では、世代が版を一意に指し、公開時に同一世代または
対象キーの値の一致を検証する条件で、成功した操作列が公開順の逐次実行と一致することを示した。
別キーの可換性と、対象キーの値が変わった場合の拒否も証明した。値が元に戻るとMVCCでは
受理できる。Rustの排他実装、物理I/O、複数キーの整合性、飢餓の回避はこのモデルの対象外。

```sh
cargo test --locked --all-features --test concurrency_contract
cargo test --locked --all-features --doc concurrency
cargo run --release --locked --all-features --example concurrency_contract | cargo run --release --locked --manifest-path tools/bench/Cargo.toml --bin lab -- summary contracts
(cd lean && lean ConcurrencyContract.lean)
```
