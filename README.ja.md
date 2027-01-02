# persist-collections

[English](README.md) · [性能改善の記録](tools/bench/performance.ja.md) · [値の表現戦略](docs/value-representation.md#日本語) · [並行性契約と計測](docs/concurrency-contract.md#日本語)

## 何を目指しているか

**永続性を集合から集合への写像として捉え、集合が持つ性質に応じて、使える操作を拡張する。** これが persist-collections の出発点です。

注文を保存するなら、再起動後も同じ注文を重複も含めて読み出せる必要があります。顧客別合計だけを保存するなら、同じ合計を読み出せれば目的を満たせます。そこで、どの集合のどの性質を、どの障害の後まで保つかを先に決めます。

### 1. 集合を定義すると、何ができるか

顧客 ID と金額の組を到着順に並べた注文列を考えます。取り得る注文列すべての集合を `A` とします。ある時点の注文列はその一要素 `a ∈ A` です。同じ顧客が同額の注文を二度出せば、二件として扱います。

写像の基本形は `A → A` です。自己写像を作ること自体には意味を置きません。たとえば一件の注文を末尾に追加するのは、その注文を記録し、次の集計に反映させるためです。可変長の列では追加が可能です。固定長の配列では、既存の位置の値を置き換えると長さを保てます。

### 2. 性質を使って、別の集合に何を写せるか

集合の性質が許せば `A → B` に拡張できます。`B` を、注文のある顧客から合計金額への有限写像の集合とします。顧客 ID の等しさで注文を分け、各組の金額を足すと、注文列から顧客別合計が得られます。

```rust
use persist_collections::{Auto, PushBack, apply, logical::typed::scan};

let mut orders = vec![(7_u32, 300_u32), (2, 500)];
apply(&mut orders, PushBack((7, 300)))?;

let totals = scan(&orders)
    .map(|(_, order)| *order)
    .group_by(|order| order.0)
    .fold_groups(0_u64, |sum, (_, amount)| sum + u64::from(amount));

let result = Auto.optimize(&totals).execute_ordered();
assert_eq!(result.get(&7), Some(&600));
assert_eq!(result.as_slice(), [(2, 500), (7, 600)]);
assert_eq!(result.as_slice(), totals.execute());
# Ok::<(), std::io::Error>(())
```

ここで `apply` は注文列を更新します。`map` は位置を外し、`group_by` は顧客ごとに注文をまとめ、`fold_groups` は各組の金額を合計します。数学的な分割には同値関係を使います。Rust のこの API はさらに `Ord` を要求し、顧客 ID の昇順で結果を返します。例では合計が数値型に収まるとします。

**可逆性は前提にしません。** 顧客 7 の合計 600 から、300 の注文が二件だったか、600 の注文が一件だったかは特定できません。それでも合計には用途があります。関数を合成するとき、次に使える操作を決めるのは出力側の性質です。顧客ごとに一意になった合計を金額で絞り込めます。最後に到着した注文を知るには、元の注文列が必要です。

### 3. なぜ今、DB に注力するのか

注文を登録し、条件に合う注文を選び、集計し、再起動後にも使う。この一連の要求を通じて、どの性質がどの操作を可能にし、実行方法を変えても何を保つべきかを具体的に検証できます。そこで現在は DB を中心に開発しています。

| 設計上の問い | これまでの実装と検証 |
| --- | --- |
| どんな操作を許すか | [型のメタデータ](src/shape.rs)に性質を記述し、[操作のトレイト](src/operations.rs)で条件を表します。たとえば範囲を指定する `restrict` には `OrderedAddresses` が必要です。 |
| 操作をどう合成するか | [型付き問い合わせ](src/logical/typed.rs)で選択・写像・結合・分割・集計をつなぎます。[Lean の optimized_eq](verification/lean/TypedPlan.lean) はモデル上の最適化と直接評価の一致を示します。 |
| どの実行方法を選ぶか | 同じ版に対して結果が一致することを確かめ、[統計](src/statistics.rs)と[コスト推定](src/optimizer.rs)で候補を比較し、[実測](tools/bench/performance.ja.md)で効果を調べます。 |
| 何を次回まで残すか | [耐久セッション](src/durable_bplus_tree/session.rs)の[実装試験](tests/durable_sessions.rs)と、版ごとの可視性・復旧を扱う[手書きのLeanモデル](lean/DurableSessions.lean)を区別します。別の[COW障害モデル](lean/CowRecovery.lean)も含め、RustのI/O経路全体の証明はしていません。 |

Rust の `apply` 単独はメモリ上の操作です。旧版を参照できることと、再起動後に確定版を復元できることも別々に扱います。

[集合操作](#共通の集合操作) → [合成と集計](src/logical/typed.rs) → [戦略の比較](#物理コストの比較) → [保存と再起動](tests/durable_load.rs)

### 再起動後の注文を集計する

注文IDをキー、顧客IDと金額を値とします。固定した版の両端を含む範囲を読み、正の金額だけを集計します。

```rust
# #[cfg(feature = "postcard")]
fn report(session: &persist_collections::ReadSession<u64,(u32,u32),persist_collections::Postcard>) -> std::io::Result<Option<u64>> {
    use persist_collections::logical::typed::try_scan;
    let totals = try_scan(session, 1, 100)
        .restrict(|(_, (_, amount))| *amount > 0)
        .map(|(_, order)| order)
        .group_by(|order| order.0)
        .fold_groups(0_u64, |sum, (_, amount)| sum + u64::from(amount))
        .try_execute_ordered()?;
    Ok(totals.get(&7).copied())
}
```

走査と変換は逐次処理し、グループ化で各組の注文を保持します。I/Oエラー時に途中の合計は返しません。成功時は一意な昇順キーを持つ `OrderedRows` を返し、二分探索の `get` や `totals.plan()` での再利用ができます。`restrict` はこの性質を保ち、任意の `map` では保証が外れます。現在、`Auto` の対象はメモリ上の計画です。

### 出力の性質から次の操作を選ぶ

顧客別合計と顧客名を顧客IDで結合する例です。両方の入力でキーが一意かつ昇順なので、再整列せずに結合し、結果をIDで検索できます。

```rust
use persist_collections::logical::typed::{rows, scan};
let orders = [(1usize, 300u64), (0, 500), (1, 300)];
let names = ["A", "B"];
let totals = rows(&orders)
    .group_by(|order| order.0)
    .fold_groups(0u64, |sum, order| sum + order.1);
let report = totals.merge_join(scan(&names)).execute_ordered();
assert_eq!(report.get(&1), Some(&(600, &"B")));
```

[キーの証拠](src/logical/typed/keys.rs)は組の先頭に関するものです。`scan` と `range` は対応する集合のアドレスと走査順をコンパイル時に照合します。`group_by` は `UniqueKeys` を与え、`restrict` と `fold_groups` はそれを維持します。厳密な昇順なら行全体も昇順で重複がないため、最適化器は整列と重複除去を省略できます。

`ascending_pairs` はキーの非減少性だけを検査します。同じキーの値が逆順でも `AscendingKeys` による結合が可能です。左右に同じキーが m 件と n 件あれば左側の出現順を優先して m × n 件を返します。先頭キー同士を結ぶ `left.join_keys(right)` は、メモリ上の計画を直接実行すると比較用の二重ループを使い、`Auto.optimize(&plan)` は両入力の昇順の証拠からマージ結合を選びます。`merge_join` で直接指定もできます。`join_ordered` の任意の射影は順序を反転できるため、射影後の順序検査を残しています。

`join_keys` では型が昇順を保証するため、Auto は常にマージ結合を選びます。統計や推定コストの比較は行いません。上のグループ化を含む例では、結合時に両入力を展開します。

単独の走査では訪問した行をそのまま次の処理へ渡し、結合では左右のカーソルから交互に取得します。どちらも葉内の順序を復号時に検査し、隣接する葉では前の末尾と次の先頭を比較します。[Leanの証明](lean/KeyEvidence.lean) は自然数キーのリストに対する境界の規則を扱います。ファイル読み取りと復号はRustのテストで検査します。

同じ版の複数の閉区間は `pin.try_visit_ranges(&ranges, RangeBatch::Auto, |slot, key, value| { /* 処理 */ Ok(()) })` で走査できます。
`slot` は入力順の添字です。各区間内はキー昇順で、重複区間には該当する行をそれぞれ届けます。逆順の区間は空です。
`Given` は入力順、`Ascending` は下限の昇順で個別に走査し、`Auto` は重なる区間をまとめます。
整数キーで隣接区間もまとめるには、`try_visit_ranges_by` の第3引数に `|hi: &u64, lo| hi.checked_add(1) == Some(*lo)` を渡し、第4引数に行の処理を書きます。
間隔を広く取ると読み取りが増えます。途中で失敗しても、実行済みの処理は取り消されません。
[Leanモデル](lean/DurableSessions.lean) は添字付きの要求を過不足なく分ける前提で、区間ごとの結果の一致を証明します。Rust の走査順と配信処理はテストで検査します。

`ScanBuffers` を再利用するときは `pin.try_visit_ranges_cached(&ranges, strategy, &mut buffers, emit)` を使います。
区間の間隔も指定する場合は `try_visit_ranges_cached_by` の第4引数に判定関数を渡します。
`CachePolicy::Branches` のときだけ各走査の最初の葉まで分岐ページを再利用します。ほかの設定ではバッファだけを再利用します。
既存の複数範囲走査はキャッシュを使いません。キャッシュ済みの分岐は再読込しない場合があるため、保存後の破損検査には使えません。

同じ範囲を繰り返し読むときは、呼び出し側で `ScanMemo::new(encoded_byte_limit)` を用意し、`pin.try_visit_range_memoized(&low, &high, &mut memo, emit)` に渡せます。コールバックはキーと値を借用します。毎回ページを読み、葉の位置、チェックサムを含む保存バイト列全体、先頭キーが一致する場合だけ復号結果を再利用します。変化したページは通常どおり復号します。FIFO の上限は保存バイト列の合計で、復号した値と管理用のメモリは別途必要です。復号結果が入力だけで決まり、キーと値が不変の場合に使ってください。復号規則やデータの信頼範囲が変わるときは破棄します。

`Auto.try_scan(&pin, low, high, estimate)` には、推定件数、実測で決めた先読みの損益分岐件数、バイト予算、`LeafDensity` への参照をまとめた `logical::typed::ScanEstimate` を渡します。分岐件数を下回るとページ読み取りを選び、それ以外は固定版の葉密度と配置単位から予算内で先読み幅を決めます。`Auto.scan_window(pin.generation(), estimate)` で選択結果を確認できます。推定が古くても0件でも検索範囲は変わりません。

損益分岐点を測っていない場合は `ScanEstimate::new(rows, budget, &density)` を使うと、短い範囲にも件数に応じた先読み窓を割り当てます。`Auto.try_scan` は計画時に推定値を参照します。更新も行う場合は `Auto.try_scan_learning(&pin, low, high, rows, budget, &mut density)` を使います。各入力を正常に読み切った時点で両端を除く葉から密度を求めます。木とアクセス領域ごとに推定器を分けてください。世代が変わると事前値を使います。

**ページの破損検出。** 偶発的な破損に備える場合、新規の永続 B+ 木には `checksum` と `postcard` を有効にして `DurableBPlusTree<K, V, Checked<Postcard>>` などを選ぶことを推奨します。アンカーの CRC はページ内の値を保護しません。通常の形式では壊れた値が有効な別の値として読めることがあります。`Checked` は符号化した内容ごとに復号前に CRC-32 を検査します。認証・修復・全破損の検出は保証しません。既存の木は元の形式で開き、形式を変更する場合は検証済みのデータを新しい木に移して照合後に切り替えてください。

永続 B+ 木が公開前のページをメモリ上で組み立てる場合、`Checked<F>` は完成した本体の CRC を一度に計算します。ストリーム出力では書き込みごとに更新します。どちらも保存形式と CRC の対象範囲は同じです。符号化だけを比較するには `cargo test --release --features checksum,postcard --test checked_pages -- --include-ignored --nocapture --test-threads=1` を実行してください。

Unix の `try_scan` は隣接する葉の先読みにカーソルごとに16 KiBを使います。`try_scan_with_window(&pin, low, high, 0)` でページ読み取りを選べます。最後の引数はバイト単位です。Linux のマッピング使用時はマッピングを参照し、Unix 以外ではファイル読み取りを直列化します。点検索用キャッシュは使用せず、自己結合では同じ分岐を2回読む場合があります。[走査の比較](docs/pinned-scans.md) に短い範囲の負担と全件走査での効果を掲載しています。

同一版の自己結合は `try_scan(&pin, 1, 100).merge_join(try_scan(&pin, 50, 150)).try_count()?` と書けます。別々のセッションでは版が異なる場合があります。耐久側の各カーソルは未訪問のページへの参照と葉1枚を保持します。両入力を逐次取得できる場合、結合が保持するのは右側の同一キーの行と先読み分です。一意キーなら同一キーの行は最大1件です。グループ化、カーソルのない入力、スクリプト実行では入力を展開する場合があります。`try_fold` と `try_count` は結果全件の展開を省き、両入力の末尾まで検査してから成功を返します。右側の行の再利用はLeanモデルで証明し、カーソルのI/Oと自己結合中の新版公開はRustでテストしています。

[手書きのLeanモデル](lean/KeyEvidence.lean)は自然数キーについて、選択とグループ別畳み込みによる順序の維持、結合の定義とのリスト一致、両入力が厳密な昇順なら出力も厳密な昇順となることを証明します。[Rustの対応試験](tests/key_properties.rs)は実行時の性質と最適化の判断も検査します。

## Rust で使う

バージョン0.1では、小規模な1コレクションを保存するRustライブラリとCLIを提供します。CLIは `insert`、`list`、`delete`、`backup`、`restore` に対応しています。エラーは標準エラー出力に表示し、終了コードは0以外になります。

Rustのデータ構造、保存バックエンド、ファイル形式をそれぞれ選べるライブラリです。`Stored<C, B>` は値とバックエンドを組み合わせます。`get()` と `get_mut()` で元のRust型にアクセスできます。

| 選択するもの | 組み込みの選択肢 | 拡張方法 |
| --- | --- | --- |
| データ構造 | `Vec<T>`、固定長配列 `[T; N]`、バックエンドが扱える任意の型 | 独自のRust型を `C` に指定 |
| 保存バックエンド | `Memory`、`FileSnapshot<F>`、Unixの `DaemonSnapshot<F>` | `Save<C>` を実装し、読み込みAPIを用意 |
| ファイル形式 | JSON、MessagePack、Postcard | `SnapshotFormat` を実装 |

## 在庫移動アプリ

[在庫管理の例](examples/inventory.rs)では、移動元と移動先の残数、依頼IDを同じ世代に確定します。新しいディレクトリで実行してください。同じ依頼42を再送しても、最終残数は90と10です。

```sh
cargo run --release --example inventory -- ./stock put 1 100
cargo run --release --example inventory -- ./stock move 42 1 2 10
cargo run --release --example inventory -- ./stock move 42 1 2 10
cargo run --release --example inventory -- ./stock list
```

`move` の引数は依頼ID、移動元、移動先、数量の順です。別の移動には新しいIDを使い、結果が不明なときは同じIDと内容で再送します。履歴は無期限に保持します。世代競合時は最大64回まで試行し、その他のエラーは呼び出し元に返します。複数ストアをまたぐトランザクションは扱いません。

空の永続B+木には `DurableBPlusTree::load_sorted(generation, entries)` でキー昇順のデータを一括登録できます。書き込みロックを保持して順序を確認しながらページを構築するため、イテレータから同じストアを呼び出さないでください。キーが重複・逆転すると旧世代のままです。`load_sorted` と `publish` は空入力でも共有ロック中に期待世代を照合します。不一致なら `WouldBlock` を返し、一致すれば世代を進めずに成功します。通常の更新は引き続き `publish` を使えます。[計測結果と障害試験](tools/bench/README.md)も参照してください。

### 単一の木に対するセッション（0.1）

`read_session(policy)` はMVCCで読み取り開始時の版を固定します。点検索と両端を含む範囲検索が同じ版を読み、別の書き手は新版を公開できます。`locked_session(policy)` を選ぶと、破棄するまで公開を待たせます。通常の `get`・`range` とページから読み出す `root` は呼び出し中だけ共有ロックを保持します。圧縮後にファイルと終端位置が再利用されても、世代が古ければ `WouldBlock` を返します。`refresh()` 後に再試行してください。長い範囲走査中は公開が待たされるため、繰り返しの検索や書き手と並行する読み取りには `read_session` が適しています。ロック中に呼ばれるデコーダーや制約検査から同じストアへの書き込みを開始しないでください。

`session.range_limit(&low, &high, n)?` は固定した版からキー順に最大 n 件を取得します。同じセッションで件数を増やして再検索しても、途中で別の書き手が新版を公開しても、取得済みの先頭部分は変わりません。
`session.range_rev_limit(&low, &high, n)?` は同じ両端を含む範囲を降順にたどります。上限に達すると停止し、未訪問ページの検査は行いません。全件の件数や整合性の検査には全範囲を走査してください。

`build_covering_index` で検索に必要な項目を持つ索引を作れます。地域と主キーなどを複合キーにすると、同じ地域の行を区別できます。元の行、索引、件数を一緒に公開してください。B+木の版を固定したセッションで `try_fold_covered_range` を使うと、両端を含む範囲を索引だけで集計し、キー順と件数を確認できます。件数が一致しても古い値は検出できないため、移行時には元の行との照合か再構築が必要です。

`ReadSession::get_indexed` は同じ版で二次索引から本文を参照します。参照先を復号する関数と、索引キー全体を本文と照合する関数を渡します。索引項目がなければ `None`、参照の形式が不正、参照先がない、または照合が失敗した場合は `InvalidData` を返します。索引の網羅性は別途検査してください。

索引の途中に繰り返し挿入する場合は `batch.commit_with_split(BatchSplit::Balanced)` を選べます。葉や分岐があふれたとき、末尾の2ページに件数を均等に割り振ります。葉のバイト上限は引き続き適用されます。通常のコミットは左から詰めるため、昇順の追記に向きます。どちらも未変更の兄弟ページとの間で再配分はしません。

`begin_snapshot_write(policy)` は固定した版に自分の `put`・`remove` を重ねて読みます。`begin_write()` は未変更の値を読むたびに世代を検査します。どちらも `commit()` でまとめて公開し、破棄やロールバックで未確定の変更を捨てます。確定処理は排他制御され、別キーでも世代が変われば競合します。競合時は `refresh()` 後に読み取りと判断からやり直します。I/Oエラーで結果不明なら再オープンし、処理済み記録を確認してください。[在庫移動の例](examples/inventory.rs)と[APIテスト](tests/durable_sessions.rs)を参照してください。

Linux の単一所有者向け `RedoTree` は事前の読み取りに依存しない put を同期確定できます。専用ディレクトリを用意し、`open_bounded` で保留キー数とログのバイト数に上限を設けます。更新前に `let mut view = db.read_session(CachePolicy::Disabled)?;` を取得すれば、put やチェックポイントの後も `view.get(&key)?` と `view.range(&low, &high)?` は取得時の版を参照します。各ビューが基底ページを固定し、保留キーと値を複製するため、同時に保持する数も別途管理してください。更新と並行しない点検索なら `lookup` で保留分を借用できます。

Linuxの両redo方式で `db.put_atomic(vec![(1, 10), (2, 20)])?` を使うと、読み取りに依存しない複数の更新をCRC付きのPCR2フレーム1個にまとめて確定できます。同じキーは最後の値が残ります。全件が1セグメントに収まり、件数・行長を含むペイロードが16 MiB以下であることが必要です。確定済みバイトが保たれ、追記が途中で途切れる障害では、全件または0件が復元されます。`put_group` は独立した更新の同期を共有し、先頭の一部だけが復元される場合があります。どちらも事前の読み取り検証は行いません。結果不明なら再試行前に開き直して確認してください。新版はPCR1とPCR2の両方を読めます。旧版は未反映のPCR2を拒否するため、戻す前に更新を止め、新版でチェックポイントを成功させて閉じてください。確定済みデータの任意破損は保証外です。例えばFixedログの末尾1桁がゼロに変わると、書きかけと区別できない場合があります。

Linux の実験的な `PipelinedRedo::read_session` では、バックグラウンドのチェックポイント中にも同じ形式のビューを取得できます。基底版を固定し、最大2区間の保留データを複製します。同じキーでは書き込み中の区間が封印済みの区間に優先します。公開の完了を待ち、ワーカーのエラーを確認するには `checkpoint()` を呼びます。

大きな値を複数のビューで参照する場合は `let mut cache = persist_collections::RedoLayerCache::default();` を作り、取得ごとに `db.shared_read_session(policy, &mut cache)?` を呼べます。封印済み区間は最初の取得時に複製し、以降は共有します。書き込み中の区間は毎回複製します。キャッシュが保持するのは最大1区間ですが、旧版を参照するビューの分は残ります。キャッシュを破棄するとその参照を解放できます。独立した複製には従来の `read_session` を使います。

読み取り範囲が重なる更新では、同一プロセスの書き手で `Arc<admission::Admission<K>>` を共有できます。**新しいトランザクションを開始する前に** `let permit = gate.enter(low, high, write_key)?;` で両端を含む読み取り区間と更新キーを申告し、先行する要求と競合する場合だけ待ちます。確定またはロールバックまで保持し、再試行前に解放してください。区間が逆順なら `InvalidInput`、同じスレッドからの再取得なら `WouldBlock` を返します。複数キューの入れ子や保持中の非同期中断は避けてください。

グループ確定では `CowTransactionInbox::serve_with_admission` の最後の引数に `|| gate.blocked()` を渡すと、開始時に待たされた要求の累計が変化した回に後続の収集待ちを省きます。対象はキューを共有するスレッドだけです。確定時の検証、プロセス間の排他、結果不明時の処理は引き続き必要です。

点検索用のFIFOキャッシュはセッションごとに `CachePolicy::Disabled`・`Branches`・`All` から選びます。上限はページ数と長さ欄を含む符号化後のバイト数です。デコード後のメモリ使用量はこれを超え得ます。検証時に開いたファイルを再利用し、条件を満たすルートページは開始時からキャッシュに入れます。ヒットとミスは検索時だけ数えます。`stats()` で使用量やヒット数を確認できます。

同じ固定版を繰り返し範囲検索する場合は、[復号済みの葉を借用する走査](docs/pinned-scans.md#repeated-leaf-scans-under-a-decoded-budget)を選べます。初回のコストと予算別の実測値も掲載しています。

検索範囲が変化する場合は、[AdaptiveRanges](docs/pinned-scans.md#adaptive-range-selection) が直近の範囲の重なりと再検索頻度、指定した復号コストとメモリ予算から、通常走査・分岐キャッシュ・葉の再利用を自動選択します。
[自己校正](docs/pinned-scans.md#self-calibration)を有効にすると、復号時間、ヒット率、保持中のページのメモリ使用量から次の検索の予測を更新します。
[分岐キャッシュの容量に基づく初期予測](docs/pinned-scans.md#branch-capacity-prior)を指定すると、履歴がない段階から再利用の見込みを評価できます。

復号後のページにも予算を設けるには、キャッシュ無効で読み取りセッションを開き、`cache_capacity` の型を使って `configure_cache(plan, MemoryBudget(bytes), sizing)` を呼びます。固定版を保ったままキャッシュを空にします。`cache_usage()` は符号化サイズと、ページ本体・ベクタの確保容量・`Sizing` で申告した追加領域の合計を分けて返します。追加領域は String なら `Some(s.capacity())`、u64 なら `Some(0)` です。保持中に変わらない値を指定し、共有領域は参照ごとに計上します。不明な場合や計算があふれた場合は保持を見送ります。管理表、アロケータの管理領域、作業領域、OS キャッシュは対象外で、プロセス全体のメモリ上限は保証しません。

[`adapt_cache`](src/durable_bplus_tree/session/capacity.rs) は呼び出し側のコスト予測を制約付きの共通制御器に渡します。予測が古くてもページを保持するたびに予算を検査します。[`DurableSessions.lean`](lean/DurableSessions.lean) の手書きモデル `Capacity.query_exact` は、任意の保持方針で固定版のページ取得結果がキャッシュなしと一致することを証明します。Rust の確保量、I/O、コスト予測の正確さは証明の対象外です。

共有・排他ロックが効くローカル環境で、全プロセスが同じ規約を使い、readers.*.lock は残してください。コンパクションは参照中の旧領域を残します。その再利用や参照中の領域の余分な末尾の切り詰めが `WouldBlock` になった場合は、読み手を解放して再試行します。過去の世代指定、複数の木をまたぐ確定、旧実装との混在書き込みは対象外です。

#### 並行性制御の選択

`begin_transaction(strategy, policy)` は版を固定し、キャッシュとは独立に競合判定を選択します。`ConcurrencyControl::Generation` は木全体の世代を検査します。`ConcurrencyControl::KeyRange` なら、同じ版から始めた複数の書き手が互いに独立した変更をそれぞれ確定できます。従来のバッチAPIは世代検査を維持します。

KeyRange は点検索（該当なしを含む）、両端を含む範囲検索（空の区間を含む）、書き込み先（読まずに更新したキーを含む）を検査します。自分の変更を重ねる前の旧版と最新版を比較し、一致すれば最新版に自分の変更を反映します。範囲外の他者の変更も残ります。競合時は `WouldBlock` を返すため、`refresh()` 後に読み取りからやり直してください。

判断に使う値は必ずトランザクション経由で取得してください。キーは順序上等しいものを同一視し、値の等価判定には観測対象の全項目を含めます。値が途中で変化して元に戻った場合も確定できます。途中の公開自体を検出したい場合は Generation を使います。読み取りと変更の準備は並行に進み、検査・ページ書き込み・ルート公開は排他制御します。世代が変わるとロック中に新旧両方の範囲を再取得するため、広い範囲や重複する範囲の検索は他の確定処理を待たせます。

```rust
# #[cfg(feature = "postcard")]
# fn transfer(db: &mut persist_collections::DurableBPlusTree<u64,u64,persist_collections::Postcard>) -> std::io::Result<()> {
use persist_collections::{CachePolicy, ConcurrencyControl};
let mut tx = db.begin_transaction(ConcurrencyControl::KeyRange, CachePolicy::Disabled)?;
if tx.range(&10, &19)?.is_empty() {
    tx.put(10, 1);
}
tx.commit()?;
# Ok(())
# }
```

#### 変更履歴による検査

`ConcurrencyControl::VersionHistory` は KeyRange と同じ値の比較を、データの再検索なしで行います。利用中の変更はキー順に最大32キーずつまとめます。`history/g.delta` は世代 g **から**の変更です。ファイルとディレクトリを同期してから、索引の検査値を含むリンクをマニフェスト直前に書き、ルートを公開します。検査では開始版以降の各索引を読み、点または両端を含む範囲に重なるブロックだけを取得します。キーごとに最初の変更前と最後の変更後を比較するので A→B→A を許可します。リンク・索引・選択ブロックの破損を検出すると中止します。対象外のブロックは検査しません。

実行中のトランザクションを終了し、全プロセスを同時に更新してください。`history.lock` とライブラリ専用の `history/` は手動で変更しないでください。コンパクションは変更なしの世代としてつなぎ、旧形式の埋め込み履歴は領域回収時に解放します。書き込み時の同期とバッチ用メモリが増え、長期トランザクションでは多数の世代の索引をたどります。

#### 変更履歴のガベージコレクション

保守時などに `db.collect_history(policy)?` を明示的に呼びます。戻り値は、利用中の最古の世代 `oldest_active`、削除ファイル数 `files_removed`、削除した論理バイト数 `bytes_reclaimed` です。回収と利用登録・ルート公開を同じロックで調停し、世代ごとの共有ファイルロックで別プロセスの利用も検出します。プロセス終了時にはロックが解放されます。既定方式では最古の開始世代が b なら b.delta 自体を含めて以降を保護します。利用者がいなければ公開済みの全履歴が回収候補です。

`collect_history_with(strategy, policy)` で保護対象の判定方式と削除ポリシーを独立に指定します。従来の `collect_history(policy)` は Watermark を使います。9通りのどの組み合わせでも、実行中の VersionHistory トランザクションに必要な公開済みの履歴を保護します。ポリシーはさらに履歴を残せます。

| HistoryGcStrategy | 保護対象の決め方 |
| --- | --- |
| `Watermark` | 最古の利用世代以降を保護。履歴が一本道なら通常はこれで十分です。 |
| `ReferenceCounting` | 未整列の参照一覧から参照数が正になる最初の世代を再計算し、走査時の最小値と照合します。保護範囲は世代境界方式と同じです。同じ世代の最後の読み手が離れると参照が外れます。 |
| `MarkAndSweep` | 現在のマニフェストから最古の利用世代まで検査値付きのリンクをたどります。追加の読み取りが必要ですが、コンパクションで飛ばした世代の未参照ファイルも回収できます。リンク破損や必要なファイルの欠落を検出した場合、変更ファイルの削除前に中止します。 |

競合判定が一致しても、残る未参照ファイルは方式ごとに異なる場合があります。

```rust
# #[cfg(feature = "postcard")]
# fn sweep(db: &persist_collections::DurableBPlusTree<u64,u64,persist_collections::Postcard>) -> std::io::Result<()> {
use persist_collections::{HistoryGcPolicy, HistoryGcStrategy};
let stats = db.collect_history_with(
    HistoryGcStrategy::MarkAndSweep,
    HistoryGcPolicy::Incremental { max_files: 16 },
)?;
# let _ = stats;
# Ok(())
# }
```

| HistoryGcPolicy | 1回の回収内容 |
| --- | --- |
| `Eager` | 回収可能なものをすべて削除 |
| `KeepRecent(n)` | 直近 n 世代を起点とする履歴も残す |
| `Incremental { max_files }` | 古い回収候補から最大 max_files 件を削除 |

`collect_history_paced(strategy, keep_recent, max_files)` は直近世代を残し、回収可能数の4分の1（切り上げ）と上限の小さい方を削除予算にします。同期回数が増え、総時間と遅い回の待ち時間が悪化したため、削除数の制御が目的の場合に限って選んでください。

削除数の上限には変更ファイルと放棄された一時ファイルを含みます。ディレクトリ走査・失効した登録の掃除・ロック時間には上限がありません。途中で停止しても再実行できます。保持期間を設けても過去版の直接参照はできません。自動実行スレッドは起動しません。

#### 適応型の履歴GC

ストアごとに `Auto.adaptive_history_gc()` で制御器を作ります。`tick(&db)` は1回の観測と判断を実行します。専用スレッドで `run` を呼ぶと、挿入処理から独立して次回の実行時刻も自動で決めます。既存の最適化器の Controller が3方式を予測所要時間で比較します。方式変更のコストを加味し、現在の方式が使える間は同じ候補が2回続いた時点で切り替えます。初期コストは仮の値で、実行後にファイル当たり所要時間の移動平均で更新します。通常の回収候補がなく保護区間に欠番があれば、MarkAndSweep で未参照ファイルを調べます。

[Lean証明](verification/lean/HistoryGc.lean)でRustの順位付け・回収予算・待ち時間の判定を検証しています。切り替え時には予測時間に20マイクロ秒を加算します。推奨候補は今回の予測値を u64 の上限で打ち切ったスコアを最小にします。現在の方式が有効なら候補が再確認されるまで切り替えを保留できます。実測時間が最短になる保証はありません。

[予測更新の証明](verification/lean/HistoryForecast.lean)は経過ナノ秒を入力とします。マイクロ秒に変換し、ファイル数を最低1として1件当たりの時間を切り上げます。更新対象は実行した方式だけです。初回は実測値を使い、2回目からは旧予測と実測値を3対1で合成し、整数上限を適用してから4で割って切り捨てます。増加量の基準は前回のファイル数から実際の削除数を引いた値で、減少分は0とします。

[共通Controller](verification/lean/ControllerStep.lean) は切り替え保留中も現行方式で処理し、成功した場合に候補を記録します。移行失敗時は現行方式・保留候補・切り替え回数をそのまま保存するので、確認済みの候補を再試行できます。外部への書き込みなどの復旧は移行処理側の責任です。[GCとの統合証明](verification/lean/HistoryController.lean)も参照してください。

ファイル数、論理バイト数、利用世代数、世代の欠番、回収候補数、ファイルの増加量、処理時間を観測します。少量なら一括回収、急増時には直近2世代の保持、件数が予算を超えるか履歴が64 MiB以上なら増分回収を選びます。削除予算は初期16件で1〜256件に調整します。10 msは目標です。ディレクトリ走査、マーク処理、1件の削除、同期などで超過し得ます。ロック競合時は見送り、次の観測までの待ち時間は250 ms〜30秒です。保護対象は毎回ロック内で確認します。`last()` で観測値・選択内容・結果・次回までの待ち時間、`switches()` で方式の切り替え回数を確認できます。

`tick()` が I/O エラーを返すと、保留中の戦略やコスト推定値を含む制御器の状態は維持されます。削除済みのファイルは元に戻らない場合があります。再試行時は改めて `tick()` を呼びます。ロック競合時は `busy` が真の観測結果を返します。待ち時間が2秒未満なら2秒を上限に倍増させ、2秒以上なら維持します。保留中の戦略、コスト推定値、削除予算は変わりません。

以下は起動と停止の例です。運用中は送信側を保持してください。送信側を破棄するか `()` を送ると、進行中の回収が終わり次第停止します。スレッドの終了結果からI/Oエラーを確認できます。

```no_run
# #[cfg(feature = "postcard")]
# fn example() -> std::io::Result<()> {
use persist_collections::{Auto, DurableBPlusTree, Postcard};
let db = DurableBPlusTree::<u64, u64, Postcard>::open("stock", 1)?;
let (stop, receiver) = std::sync::mpsc::channel();
let worker = std::thread::spawn(move || {
    Auto.adaptive_history_gc().run(&db, receiver)
});
// Serve requests through another handle to the same tree.
drop(stop);
worker.join().expect("GC thread panicked")?;
# Ok(())
# }
```

#### 並行実行の依存関係と異常

以下は単一の木で、判断に使う値をすべて同一トランザクションから読む場合です。RAW・WAR・WAW はアクセス順を示し、それだけで異常とは限りません。表の検査は KeyRange と VersionHistory に共通です。

| 名称 | 典型例と扱い |
| --- | --- |
| Read After Write（RAW、真の依存） | 書いた後に読む。自分の変更は見え、他者の変更は開始版まで見える。 |
| Write After Read（WAR、反依存） | Aが読んだ後にBが書く。Bが先に確定して値が変わればAの確定を拒否。Aが先に確定する順序は許容。 |
| Write After Write（WAW、出力依存） | 同じキーへの更新。先行確定で開始時の値が変われば後続を拒否。読まずに書いたキーも対象。 |
| Dirty Read / Dirty Write | 他者の未確定値を読む、または上書きする。変更は確定まで個別に保持。 |
| Lost Update（更新の消失） | 同じ残高から別々に加算。先に変わった残高への後続更新を拒否。 |
| Non-repeatable Read（反復不能読み取り） | 同じキーを再読すると他者の更新で値が変わる。固定した版を読むため起きない。 |
| Phantom Read（ファントムリード） | 再検索で行が増減する。固定版を読み、確定時は空の区間や両端を含めて挿入・削除を検査。 |
| Read Skew（読み取りの偏り） | 振替前と振替後の残高を混ぜて読む。単一の固定版で防ぐ。 |
| Write Skew（書き込みの偏り） | 互いの当番状態を読み、自分だけを非番にする。相手の変更を読み取り依存から検出。 |
| ABA | 途中で変化して元の値に戻る。値の一致を優先するため許可。途中の公開も検出するなら Generation を選択。 |
| Starvation（飢餓） | 競合が続くと再試行が終わらない。再試行回数に上限を設ける。公平性は保証しない。 |

## はじめ方

Rust 1.91以降とCargoを使ってください。使用例はRust 1.93.1で検証しました。CLIを試すには、リポジトリを取得して実行します。

```sh
git clone https://github.com/YoshiakiNishimura/persist-collections.git
cd persist-collections
cargo run -- --help
```

以下の例は実行したディレクトリにファイルを作ります。チェックアウトの外に保存するには、作業用ディレクトリで `cargo run --manifest-path /path/to/persist-collections/Cargo.toml --` に続けてCLIの引数を指定してください。

Rustのプロジェクトから利用するには、`Cargo.toml` に追加します。

```toml
[dependencies]
persist-collections = { git = "https://github.com/YoshiakiNishimura/persist-collections.git" }
```

再現可能な構成にする場合は、検証済みのコミットを `rev` に指定してください。

## ID付きレコードの共通API

[戦略選択のLean証明](verification/lean/Planner.lean)では、コストなどの入力が対応するとき、Rustから抽出した判定と統合モデルの選択が一致することを示しています。[コスト計算の証明](verification/lean/CostProof.lean)では、件数・区間の両端・統計・索引の該当件数からこの入力を導出します。同点の場合は全件走査、順序付き範囲検索、ハッシュ検索の順に優先します。

`RecordStore<F>` は既定の機能構成で利用できます。最小構成では `json` と `checksum` に加え、使用する形式の機能を有効にしてください。CLIとファイル形式・ロック先を共有します。使用中は別のオープンが `WouldBlock` になるので、再起動前にセッションを閉じます。保存方式の指定変更はファイルの変換を行いません。

| 永続化方式 | パス | Saved | Rebuild | WalDelta |
| --- | --- | --- | --- | --- |
| `Snapshot` | ファイル | 可 | 可 | 不可 |
| `Wal` | 既存ディレクトリ | 可 | 可 | 可 |
| `CowBTree` | 既存ディレクトリ | 可 | 可 | 不可 |

`StoreOptions::new(kind)` の既定は Auto、Exact、Immediate、Rebuild です。`validate()` は非対応の復旧方式をファイル操作前に拒否します。次の例では未反映の索引に対してハッシュ検索を指定します。

```rust
# #[cfg(all(feature="json",feature="checksum"))]
# fn example() -> std::io::Result<()> {
use persist_collections::{
    AccessPath, IndexRecovery, Json, Maintenance, Persistence, RecordPredicate,
    RecordStore, SearchMode, StatisticsMode, StoreOptions,
};

let dir = tempfile::tempdir()?;
let options = StoreOptions {
    persistence: Persistence::CowBTree,
    search: SearchMode::HashLookup,
    statistics: StatisticsMode::Exact,
    maintenance: Maintenance::Deferred,
    recovery: IndexRecovery::Rebuild,
};
let mut db = RecordStore::<Json>::open(dir.path(), options)?;
let id = db.insert("note".into())?;
let p = RecordPredicate::TextEq("note");
assert_eq!(db.explain(&p)?.path, AccessPath::FullScan);
db.flush_index()?;
assert_eq!(db.explain(&p)?.path, AccessPath::HashLookup);
db.set_search(SearchMode::Auto);
assert_eq!(db.restrict(p.clone())?[0].id(), id);
drop(db);

let db = RecordStore::<Json>::open(dir.path(), options)?;
assert_eq!(db.restrict(p)?[0].text(), "note");
# Ok(())
# }
# fn main() -> std::io::Result<()> {
# #[cfg(all(feature="json",feature="checksum"))]
# example()?;
# Ok(())
# }
```

- **検索** — `set_search` で FullScan、OrderedRange、HashLookup、Auto を選択します。`explain` の `path` と `hash_unavailable` で実行経路とハッシュ検索が使えない理由を確認できます。未反映の索引や本文一致条件のない検索では、明示指定のハッシュ検索は全件走査に切り替わります。Auto は実行可能な経路のコストを比較します。逐次処理には `visit`、結果をまとめて取得するには `restrict` を使います。
- **統計** — `set_statistics` で None、Histogram、Exact を選択します。ヒストグラムは `refresh_statistics()` で更新し、推定値で検索範囲を狭めることはありません。索引の未反映分があるときは正確な分布統計を使いません。
- **維持管理** — `set_maintenance` で Immediate、Deferred、Rebuild を選択します。方式を変更すると保留分を反映します。`flush_index()` はメモリ内だけを更新します。
- **復旧** — Saved は本体の更新ごとに保留分を反映し、検査用情報を含む索引を保存します。スナップショットでは末尾に `.secondary.saved` を付けた隣接ファイル、ディレクトリ方式では内部の `secondary.saved` を予約します。Rebuild は保存索引を使いません。WalDelta はWALのチェックポイント以後の差分を再生します。`checkpoint()` はWALの基点を公開するか、Saved の索引を再保存します。`loaded_index()` と `index_save_error()` で索引の読込結果と保存エラーを確認できます。本体の書き込みに失敗した場合は再オープンしてください。

COWの全件・範囲検索ではページを直接走査し、ハッシュ検索では候補IDごとに木を検索します。維持管理と保存索引の検証のため、起動時に全レコードをメモリにも読み込みます。必要なメモリはデータ量に比例します。[互換性テスト](tests/record_store.rs) で許可された252通りを検証しています。[Leanの証明範囲](verification/README.md#cross-backend-recovery)も参照してください。

## コレクションの性質とバージョン

`CollectionShape::SHAPE` で、値を作らずに型の契約を参照できます。

| 型 | 契約 | 要素の指定 | 長さ | 列挙順 | 値の重複 |
| --- | --- | --- | --- | --- | --- |
| `Vec<T>` | `vec@1` | 位置 | 可変 | 位置順 | 許す |
| `[T; N]` | `array@1` | 位置 | `N` に固定 | 位置順 | 許す |
| `IdRecords` | `id_records@1` | 安定した一意のID | 可変 | IDの昇順 | 許す |

```rust
use persist_collections::{CollectionShape, IdRecords, Length};

fn main() -> std::io::Result<()> {
    assert_eq!(<[u32; 8]>::SHAPE.length, Length::Fixed(8));
    assert_eq!(IdRecords::SHAPE.family, "id_records");
    assert_eq!(IdRecords::SHAPE.version, 1);

    let mut records = IdRecords::empty();
    let change = records.prepare_insert("メモ".into())?;
    records.apply(change)?;
    assert_eq!(records.restrict(1..=1)[0].text(), "メモ");
    Ok(())
}
```

`restrict` は構造が定めた定義域の一部を選び、`apply` はその構造が許す変更を適用します。`IdRecords` の定義域は存在するIDの集合で、次の採番IDも状態に含みます。削除しても他のIDと次の採番IDは保たれます。一度公開した契約名とバージョンの組み合わせは意味を固定します。配列の長さ `N` は `array@1` の型パラメータです。

上表は代表例です。スライスや順序付きマップにもメタデータがあります。契約バージョンは集合の性質を表し、JSON・Postcardなどの保存形式バージョンとは独立しています。メタデータはRustの型から参照できます。

## 共通の集合操作

`restrict(&collection, selector)` は元の位置やIDと、値への参照を順に返します。`All` は全件、`One(key)` は指定位置・IDの0件または1件、`Matching(predicate)` は条件に合った要素です。条件は列挙しながら評価されます。条件に合う最初の1件だけなら、結果に `.next()` を呼びます。

```rust
use persist_collections::{All, Matching, One, RemoveAt, ReplaceAt, apply, restrict};

fn main() -> std::io::Result<()> {
    let mut values = vec![10, 20, 30];
    assert_eq!(restrict(&values, All).count(), 3);
    assert_eq!(restrict(&values, One(1)).next(), Some((1, &20)));
    let selected = restrict(&values, Matching(|_, value: &i32| *value > 10));
    assert_eq!(selected.map(|(position, _)| position).collect::<Vec<_>>(), [1, 2]);

    apply(&mut values, ReplaceAt { at: 1, value: 99 })?;
    let mut slots = [10, 20, 30];
    apply(&mut slots, ReplaceAt { at: 1, value: 99 })?;
    apply(&mut values, RemoveAt { at: 1 })?;
    Ok(())
}
```

`apply` に渡せる規則は、コレクションが備える性質で決まります。`ReplaceAt` は `ReplacePosition` を要求し、既存の位置にある値だけを置換して定義域を保ちます。`RemoveAt` は `RemovePosition` を要求し、指定位置を除き、後続の位置を一つ詰めます。`Vec` は両方、固定長配列は置換に対応します。適用できる規則はコンパイル時に決まり、型のメタデータには構造の契約が表れます。既存の `VecChange`、`ArrayChange`、`IdChange` も使えます。

`IdRecords` の `One` は安定したIDを指定し、二分探索で対象を探します。`apply` はメモリ上の変更を適用し、保存は選んだバックエンドで別途行えます。

| 規則 | 必要な性質 | 対応する構造 |
| --- | --- | --- |
| `Between(bounds)` | アドレスが昇順で、範囲を直接走査できる | `Vec`、配列、ID付きレコード、永続順序写像 |
| `ReplaceAt` | 位置を指定して置換し、定義域を保てる | `Vec`、配列 |
| `PushBack` | 既存の位置を保ったまま末尾に追加できる | `Vec` |
| `InsertAt` / `RemoveAt` | 指定位置で追加・削除し、後続の位置を振り直せる | `Vec` |
| `InsertAllocated` | 採番済みキーを追加し、採番状態を進められる | ID付きレコード |
| `Associate` | キーと値を対応付け、既存の対応があれば置換できる | 永続順序写像 |
| `RemoveByKey` | 一意なキーを削除し、残りのキーを保てる | ID付きレコード、永続順序写像 |

`Between(2..=4)` は、範囲にある既存の要素を元のアドレス付きで返します。`prepare_insert` がIDを決め、通常の追加とWAL再生は同じ `InsertAllocated` に確定したIDを渡します。既存の変更型はこれらの規則を呼び出し、従来のログ形式と互換です。

## 永続B+木

`PersistentBPlusTree<K, V>` は、全順序キー集合 `K` から任意の値集合
`V` への有限部分関数を表します。ここでいう永続はデータ構造の性質で、
更新前の版を残したまま新しい版を返すという意味です。ディスクへ保存済み
という意味ではありません。

```rust
use persist_collections::{Associate, One, PersistentBPlusTree, apply, restrict};

let empty = PersistentBPlusTree::new();
let mut first = empty.clone();
apply(&mut first, Associate { key: "a", value: 1 })?;
let mut second = first.clone();
apply(&mut second, Associate { key: "b", value: 2 })?;

assert_eq!(restrict(&first, One("a")).next(), Some(("a", &1)));
assert!(restrict(&first, One("b")).next().is_none());
assert_eq!(restrict(&second, One("b")).next(), Some(("b", &2)));
# Ok::<(), std::io::Error>(())
```

更新時は、変更した葉からrootまでの経路だけを新しく作ります。そのほかの
ページは `Arc` で版の間に共有するため、版の複製は定数時間で、値に
`Clone` は必要ありません。古い版を破棄すると、どの版からも参照されない
ページが解放されます。

`restrict` と `All` は一つの版をキーの昇順で列挙し、`Between` は指定範囲より前を
走査せずに範囲をたどります。削除後に疎なページが残った場合、`compacted`
は値を共有したまま密に詰めた版を作ります。`stats` で要素数、ページ数、
高さを確認し、詰め直す時期を呼び出し側が決められます。

この木は論理的なメモリ上のデータ構造です。スナップショット形式、WAL、
ファイルのコピーオンライト、ロック、rootの永続的な公開は独立した保存上の
関心事です。

## 物理コストの比較

論理的な`restrict`と制約付き`apply`は物理保存方式を決めません。`cost`モジュールは、
その自由を比較可能にします。`StrategyCostModel`は同じ`WorkloadScale`に対して、
読取量、書込量、抽象的な仕事量、最大メモリ、同期回数、確保量を整数式で定義します。
式の計算は飽和演算を使い、未定義の除算や対数をエラーにするため、オーバーフローで
方式が見かけ上安くなることはありません。

`CostVector::pareto_compare`は勝手な重みを付けず、全資源をそのまま比較します。
`CostSample`は実測時間と正確な書込み増幅率を保持します。全体直列化と経路複製B+木の
モデルは比較例であり、利用側は論理Databaseを変えずに別の式を追加できます。

データ量を`N`、論理変更量を`d`、ページ量を`P`、分岐数を`F`、Collection数を`C`と
すると、全体直列化の書込量は`N`です。経路複製の例は
`d + P(ceil(log_F(ceil(N/P))) + ceil(log_F(max(C, 1))) + 2)`です。同じ入力点で両者を
評価するため、方式の選択はCollectionの論理から分離されたままです。

## 制約付きapply

Databaseの原始操作は、前述した表現層の汎用`apply`ではありません。検査済み状態の
集合上に定義した、閉じた部分演算です。内部の制約付き演算が状態集合、許可する変更の
全体、状態遷移を一組として定義します。検査済み状態の内部値は非公開で、外部から
読み込んだ値を検査なしに受け入れません。遷移が返した候補も再検査し、同じ有効状態
集合に属すると確認できた場合だけ次の状態として返します。失敗時は元の状態を変更しません。

`ConstrainedDatabaseSystem<T, D>`はこの境界をDatabaseに限定した型です。受け付ける
変更は`DatabaseOperation::{Begin, Change, Rollback, Commit}`だけです。`Change`が
保持できる変更も`D::Change`に限るため、新しく作った任意の規則が暗黙に許可される
ことはありません。生の状態を境界へ入れるときと各操作の後に、ROOTが存在すること、
ROOTより新しい世代を名乗る候補がないことを検査します。この型には可変参照や生の
Database状態を取り出す公開経路がありません。

キー型・値型が異なるCollectionを同じDatabaseに入れる場合は
`HeterogeneousDatabaseSystem<T, N, C, P>`を使います。`C`は各Collection型を
variantとして持つ利用側定義の直和型で、`C::Change`も各型に許された変更の直和です。
`CollectionFamily`は各variantに安定した`CollectionSchema { identity, version }`、
閉じた変更、個別制約を定義します。保存中のschemaと変更先schemaが一致しない変更を
適用前に拒否し、適用後もschema不変性と個別制約を再検査します。
各要素は`CollectionInstance<C>`としてschemaの証拠を値と一緒に保存します。読込時に
証拠と復号後のvariantが一致しなければ受け入れません。

`DatabaseConstraint<N, C>`はDatabase全体の制約を別に表します。名前とschemaの対応、
Collection間参照、主Collectionと索引の一致などはこちらに置きます。一括変更では各変更後に
個別制約を検査し、最終候補に対して全体制約を検査します。このため主データと索引を一括で
更新する途中順序は自由ですが、全体制約を破る状態をROOTには公開できません。
`CompleteIncrementalConstraint<R>`では、Database制約を独立した有限個の規則として
定義します。各規則は観測するCollection名、または`All`を宣言し、宣言した範囲の射影だけを
受け取ります。閉じた一括変更が名前集合`Δ`を変更したときは、依存集合が`Δ`と交差する規則だけを
検査します。交差しない規則の観測は有効な変更前Databaseと同一なので、差分検査は全規則検査に
対してsoundかつcompleteです。永続層も影響規則の依存Collectionだけを復元します。通常の
`DatabaseConstraint`と`All`依存規則は、従来の全体復元・全体検査へ戻ります。
数学的には異種Databaseは有限部分関数`N -> Σ(s ∈ S). C_s`です。Rustのenumがschemaの
証拠`s`と、そのschemaが定める集合`C_s`の値をタグ付きで保持します。型名推測、JSONへの
退避、未検査のdowncastは使いません。

schema移行もCollection familyの閉じた操作です。`MigrateCollection`は移行元と移行先の
`CollectionSchema`を宣言し、論理identityを維持したままversionを前進させます。旧variantを
消費して新variantを作るため、キー型・値型の変更も表現できます。移行後Collectionの個別制約と
最終Databaseの全体制約を確定前に検査し、旧schemaと新schemaが混在した状態をROOTへ公開しません。

数学的には`apply_D : D x Delta -> D`という部分関数です。Rustでは`D`を検査境界から
だけ構築可能にし、`Delta`を閉じた変更列挙として表します。候補の再検査により、成功
結果が必ず同じ状態集合へ戻る閉包性を保証します。高水準のDatabase関数を追加するときも
`DatabaseOperation`を合成することになり、直接新しい有効状態を公開することはできません。

## 一つの集合としてのDatabase

`Database<N, C>` はCollection名 `N` からCollection `C` への有限部分関数です。
`ConstrainedDatabaseSystem<T, D>` はDatabaseの各版を要素として持つ一つの永続集合を
内部に保持します。非公開のROOT要素が採用中のDatabaseで、候補も同じ集合の要素です。
独立した公開`State`や、生の集合への可変アクセスはありません。

Databaseの集合を `D`、`restrict` のグラフを `R`、`apply` のグラフを `A`、
採用中の要素を `r` とすると、全体は集合で符号化した組 `DB = <D, R, A, r>` です。
Rustでは生の集合とROOTアドレスを`ConstrainedDatabaseSystem`の背後に隠し、`root`で
観測し、制約付き`apply`でだけ遷移します。ライフサイクル操作は閉じた
`DatabaseOperation`の列挙です。

- `Begin` はROOTを候補へ複製する。
- `Change` はDatabase Collectionが宣言した`D::Change`だけを受け付ける。
- `Rollback` は候補を除く。
- `Commit` は論理集合内でROOTの置換と候補の除去を一体で行う。

候補は開始時のROOT世代を保持するため、別の候補が先に確定した後で古い候補が
ROOTを上書きすることはありません。物理的な二面Root Anchorは、結果となる
制約付き状態を公開するだけで、別の論理操作ではありません。

### Rust実装とLean証明の直接接続

ROOT世代の検査、差分・全体制約の判定、コスト式の切り上げ除算は、小さなRust crate
`persist-collections-proof-kernel`に置き、本体もその関数を直接呼びます。Aeneasは
そのRustからLean定義を生成し、証明は手書きの写しではなく生成された定義をimportします。
CIは最初に再生成との差分を検査するため、Rustだけ変えてLean証明が古い状態を拒否します。
固定した道具、実行方法、現在の証明範囲は
[Rust実装の証明接続](verification/README.md)に記載しています。
[証明の対応表](docs/proof-map.md)は、カーネル関数とソースファイルごとに、
Rustから抽出した定義の証明、手書きモデル、テストのみのどれが裏付けかを示します。

### 永続的な公開

`DurableBPlusTree<K, V, F>` はこのモデルを交互に使う二つの追記式ページ領域へ
接続します。
固定長128バイトのAnchorは、個別に検査値を持つ64バイトの面を二つ備えます。
各面には、利用側が決めるスキーマ識別子、物理世代、使用中のページ領域、
確定済みページ終端、
ROOT記録位置を保存します。確定処理は次の順序です。

1. ストアをロックし、期待する物理世代と現在世代を比較する。
2. 中断した書き手が残した未公開の末尾を切り落とす。
3. コピーオンライトB+木のページとROOT記録を追記する。
4. ページファイルを同期する。
5. Anchorを公開する。

初期化と初回の公開では、同じディレクトリに128バイトの一時ファイルを
作成して同期します。初回は空のAnchorをファイルごと原子的に置き換え、
以後は非アクティブ側だけを書き換えて同期します。再開時には有効な面のスキーマが異なればエラーとし、検査値が
一致する最新のAnchorを選びます。部分書き込みで検査に失敗した面は
除外します。選択後にマニフェストやルートページを読み込めない場合は、
古い世代を基に確定済みのデータを切り詰める危険があるため、
そのエラーを返します。復旧には原子的な置換、ディレクトリ項目の
永続性、部分書き込みの検出が必要です。ディレクトリの同期はUnixで
実装しています。両面とも無効でゼロ以外のデータが残る場合は
`InvalidData` エラーで開く処理を中止します。

`WholeValueDurableDatabaseSystem` は、更新・圧縮・再読み込みが失敗した場合、
手元のデータと物理世代をともに維持します。`WouldBlock` の後は
`refresh()` で再読み込みし、操作を再検討してください。I/Oエラーで
公開結果が不明な場合は、再試行前に保存先の状態を確認してください。

`DurableDatabaseSystem<T, D, F>` はROOTと候補Databaseを同じ集合の
要素として保存します。作成、再開、再読込のすべてでメモリ版と同じ制約付き状態を
構築し、各ライフサイクル関数は対応する`DatabaseOperation`を投入します。`change`が
受け付けるのは`D::Change`だけです。論理的なcommitは、ROOTの置換と候補の除去を
一回の物理確定で行います。
スキーマ識別子は保存形式の一部なので、キーや値の符号化契約を変えるときは
更新します。

`DurableHeterogeneousDatabaseSystem<T, N, C, P, F>`は、この部分書き込み構造を
`CollectionFamily`へ拡張します。Databaseページには各Collectionの
`CollectionSchema`、符号化した型付きROOT、要素数を保存します。
`DurableCollectionFamily`が閉じたCollection/変更enumを対応する型付きページ操作へ
振り分け、復号前にschema一致を検査します。変更時に書くのは対象の型付き木経路と、
それを含むDatabase/System経路だけで、変更していない型付きROOTは共有します。

永続schema移行では、対象Collectionだけを新しい不変の型付きB+木として再構築します。
移行が候補である間は採用済みDatabaseから旧型付きROOTを読み続けられ、commitでDatabaseの
ROOTを新schemaへ一度に進めます。到達不能になった旧ページは後のcompactで回収します。
同じschema内の通常変更は、従来どおり変更経路だけを部分書き込みします。

公開前に変更後Collectionの個別制約を検査し、通常の論理`apply_change`と物理部分更新が
同じ観測結果になることも検査します。最後に候補Database全体を復元して
`DatabaseConstraint`を検査します。個別制約、演算同値、全体制約のどれかが失敗した場合は
Anchorを公開しません。open、refresh、commit、compactも同じ制約を通ります。

`compact(expected_generation)` は現在のROOTから到達可能なページだけをたどり、
未使用側の領域へ葉と枝を密に一括構築して同期します。その後、二つのAnchorを
順番に圧縮済みROOTへ進め、どちらの面からも新しい領域を復元できるようになって
から旧領域を削除します。返される `CompactionStats` で要素数、物理世代、圧縮前後
のバイト数、回収量を確認できます。`DurableDatabaseSystem::compact` はROOTと保持中
の全候補Databaseを同じ手順で圧縮します。

## 順序写像の実装候補

各構造の不変条件、現在の実装範囲、論文との差、一次文献は
[順序写像のデータ構造](docs/ordered-map-structures.ja.md) にまとめています。
[英語版](docs/ordered-map-structures.md) も同時に管理します。

全表現の公開コレクション契約は `restrict` と `apply` に統一します。
`restrict` は有限部分関数を観測し、`apply` は選択した版を変更します。
永続写像は `apply` の前に複製すれば旧版を保持でき、変更していない構造は共有されます。
`FiniteOrderedMap` は共通負荷で表現を比較するための補助であり、別の論理操作体系ではありません。

| 型 | 表現 | 比較する目的 |
| --- | --- | --- |
| `PersistentRedBlackTree` | 左傾赤黒木 | 決定的な1要素1ノード方式の基準 |
| `PersistentPaCTree` | 葉をブロック化した重み平衡二分木 | 経路複製を保ちながら割り当てを減らす |
| `PersistentZipZipTree` | キーから順位を決めるZip-zip木 | 小さな平衡情報と挿入順に依存しない形 |
| `PersistentBPlusTree` | 多分木の内部節と整列した葉ページ | 範囲走査とページ保存 |
| `PersistentBufferedTree` | B+木の前に置く順序付き更新バッファ | 完全なBε木へ進む前に一括反映の効果を測る |
| `PersistentPackedMemoryMap` | 局所再配置する隙間付き整列配列 | 走査の局所性とPMAを不変化する費用を測る |

Packed Memory Arrayは `AssociateBatch` と `RemoveBatch` も `apply` で受け取り、
一括処理の最後に一度だけ再配置します。これにより、隙間付き配列が本来対象とする
一括処理も比較できます。

PaC-tree型はブロック化した葉という中核を実装しており、圧縮符号化と並列実行器は
まだ含みません。バッファ付き木は2層の比較実装で、完全なBε木の多段構造と
I/O計算量を名乗りません。Packed Memory Arrayも永続版の比較対象であり、論文の
並列CPMAそのものではありません。この境界を明記し、実測値を論文の完成形の性能と
取り違えないようにしています。

全実装へ同じ決定的な処理を行うには次を実行します。

```sh
cargo run --release --example compare_ordered_maps
```

これは手元で傾向を見るための比較です。既定実装を決める前には、実際のキー・値の
大きさと処理比率を使った専用ベンチマークが必要です。

## CLIで追加・表示・削除する

新しいファイルで、次のコマンドを順に実行します。

```sh
cargo run -- records.json insert "最初のメモ"
cargo run -- records.json insert "2件目のメモ"
cargo run -- records.json list
cargo run -- records.json delete 1
cargo run -- records.json list
```

`insert` は採番したIDを出力します。`list` はID順のJSON配列を出力し、ファイルがまだなければ `[]` を返します。`delete` は対象があれば出力なしで成功し、指定IDが存在しなければエラーになります。レコードと次のIDは一緒に保存され、同じ履歴の中では全件削除後もIDの採番が続きます。

`delete` は `insert` と同じ方式別の確定関数を使います。対象IDが存在しなければ確定関数を呼びません。終了コードは **0** が削除成功、**2** が対象なし、**3** が結果不明、**1** がその他のエラーです。結果不明の場合は削除済みの可能性があるので、再試行前に `list` で対象IDを確認してください。

最後の `list` の出力は次のとおりです。

```json
[{"id":2,"text":"2件目のメモ"}]
```

データには専用のパスを使ってください。CLIは同じパスに対する操作を `records.json.lock` のようなファイル上の協調ロックで調整します。別のツールやライブラリを直接使うコードには、独自の排他制御が必要です。ロックファイルは残しておき、ファイルロックをサポートするローカルのファイルシステムを使ってください。WSLで複数のコマンドを並行実行する場合は、データを `/mnt/c` の外にあるLinux側のファイルシステムに置いてください。

### 関数のレイヤー

矢印は呼び出し先を示します。論理層の基本演算は `restrict` と `apply` です。`prepare_insert` は採番して追加の変更を作る準備処理です。通常の更新は `apply_once` が論理操作と確定処理をつなぎ、WAL再生は記録済みの変更を `apply` に直接渡します。

```mermaid
flowchart TD
    subgraph CLI["CLIの操作"]
        Insert["insert"]
        Delete["delete"]
        List["list"]
    end

    subgraph Upper["上位の操作"]
        InsertOnce["insert_once"]
        DeleteOnce["delete_once"]
        ApplyOnce["apply_once"]
    end

    subgraph Preparation["変更の準備"]
        Prepare["prepare_insert"]
    end

    subgraph Logical["論理層 · 集合への基本演算"]
        Apply["apply"]
        Restrict["restrict"]
    end

    subgraph Storage["保存・復旧の戦略"]
        Commit["選択した確定関数"]
        Save["save() · スナップショットまたは常駐RAM"]
        Append["WALへ追記・同期"]
        Replay["WAL再生"]
    end

    Insert --> InsertOnce
    Delete --> DeleteOnce
    List -->|"全IDを選ぶ"| Restrict
    InsertOnce --> Prepare
    InsertOnce --> ApplyOnce
    DeleteOnce --> ApplyOnce
    ApplyOnce -->|"状態に適用"| Apply
    ApplyOnce -->|"適用成功後に確定"| Commit
    Commit --> Save
    Commit --> Append
    Replay -->|"記録済みの変更を適用"| Apply
```

### insert の確定フロー

論理層ではコレクションを「IDからレコードへの有限な部分関数」として扱い、次の採番IDも状態に持ちます。`restrict` は指定したID範囲に制限する操作で、`list` は全範囲を指定します。`apply` は変更を状態へ適用する操作で、通常の追加・削除とWAL再生が同じ関数を使います。採番は追加の準備で行い、適用時は指定されたIDを使います。

CLIはコレクションを開いて検証します。`insert_once` は採番済みの追加を準備し、`delete_once` は削除するIDを指定します。どちらも `apply_once` で作業用の状態に変更を適用し、選んだ確定関数につなぎます。適用に失敗した場合は確定関数を呼びません。追加時は、CLIが確定に成功してからIDを出力します。

```mermaid
flowchart TD
    Open["コレクションを開いて検証"] --> Insert["採番済みの追加、またはID指定の削除を用意"]
    Insert --> Prepare["apply_once で作業用の状態に変更を適用"]
    Prepare --> Prepared{"変更の適用に成功？"}
    Prepared -->|成功| Commit["and_then で適用した変更と作業用の状態を確定関数に渡す"]
    Prepared -->|失敗| Failure["エラーを返す"]
    Commit --> Strategy{"選択した方式"}
    Strategy -->|スナップショット・常駐メモリ| Save["バックエンドの save() を呼ぶ"]
    Strategy -->|WAL| Log["変更ログを追記して同期"]
    Save --> Saved{"確定に成功？"}
    Log --> Saved
    Saved -->|成功| Success["成功を返す。追加なら採番IDを出力"]
    Saved -->|失敗| Failure
```

準備した状態は今回の呼び出しが所有します。`save()` がエラーを返した場合でも、保存先ではすでに反映されていることがあります。結果が不明な場合は、再試行する前に開き直して確認してください。

## ファイルの更新・復旧方式を選ぶ

既定の `--strategy snapshot` はファイル全体を置き換えます。`--strategy wal` はローカルのファイルシステム上に作った専用ディレクトリを使います。CLIは方式に対応する読み込みと確定処理をセットで選びます。符号化形式は `--format` で指定し、同じストアでは初回と同じ形式を使ってください。

```sh
mkdir records-wal
cargo run -- --strategy wal --format postcard records-wal insert "最初のメモ"
cargo run -- --strategy wal --format postcard records-wal list
cargo run -- --strategy wal --format postcard records-wal checkpoint
cargo run -- --strategy wal --format postcard records-wal insert "2件目のメモ"
```

追加・削除のたびに、連番とチェックサム付きの変更を1件追記し、ログを同期してから成功を返します。開き直すと、最後のチェックポイントを読み、その後の変更を再生します。書きかけの末尾レコードは読み飛ばし、次の追記前に取り除きます。完全なレコードのチェックサム不一致や連番の欠落はエラーになります。形式情報、チェックポイント、ログ、ロックファイルは同じディレクトリに置いたまま使ってください。

`checkpoint` は現在の全データと最後の連番を保存します。Unixではチェックポイントと親ディレクトリの同期後にログを回収します。Windowsでは親ディレクトリの同期を行えないためログを残します。チェックポイントは手動で、ログ量に応じて再生時間が長くなります。WALストアの `backup` は論理フルを取得し、`restore` は新しいスナップショットファイルを作ります。途中まで書いたログや、古いログが残ったチェックポイントの復旧をテストしています。実機の電源断は未検証です。

## コピーオンライトB+木

`--strategy cow-btree` は、新しい専用ディレクトリにID順のレコードを保存します。内部ページでIDの範囲を振り分け、葉ページに実データを保持します。`get <id>` は該当する経路を読み、JSONの1件または `null` を返します。`range <最初のID> <最後のID>` は両端を含む範囲に関係するページを読み、ID順のJSON配列を出力します。これらのコマンドはスナップショット・WALでも使えます。

```sh
mkdir tree-store
cargo run -- --strategy cow-btree --format postcard tree-store insert "最初のメモ"
cargo run -- --strategy cow-btree --format postcard tree-store get 1
cargo run -- --strategy cow-btree --format postcard tree-store range 1 10
```

B+木本体は検索・範囲走査と、ページの分割・枝の削除を決めます。新規ページや変更ページの書き込みは保存側に渡します。コピーオンライト戦略は変更ページを別の位置へ書き込み・同期してから、新しいルートと次のIDを一緒に確定します。読み取りは確定済みルートから始まります。

Unixでは通常の読み書きと同じストアロックの下で、次の操作を実行できます。

```sh
cargo run -- --strategy cow-btree --format postcard tree-store reclaim
cargo run -- --strategy cow-btree --format postcard tree-store compact
```

- `reclaim` は公開ルートから木をたどり、空き領域を最大4,096区間登録して合計バイト数を表示します。以後の挿入・削除は、子ページが親より前にある条件を満たす空き領域を自動で再利用します。新たに不要になった領域は次の回収で登録します。
- `compact` は有効なページを別ファイルへコピーし、ファイルとディレクトリを同期してからルートを切り替え、旧ファイルを削除します。使用中のファイルが縮んだバイト数を表示します。一時的に新旧両方の容量が必要です。削除が中断された場合は次回の圧縮で残ったファイルを処理します。

**互換性**　初期化済みストアでどちらかを開始すると、途中で失敗してもルート形式がv2に上がる場合があります。旧バイナリではv2を開けません。`root`、`pages`、`pages.alternate` を含め、専用ディレクトリを一緒に管理してください。旧ルートだけを保存しても参照先は保護されません。この方式ではCLIのバックアップ・復元は未対応です。

再利用・削除前にディレクトリを同期し、結果不明のルート切り替えを確定します。復旧はルートの原子的な置換、ファイルとディレクトリの同期、書き込み範囲外を壊さないストレージが前提です。プロセスの強制終了、部分書き込み、新旧ルートの復旧をテストしています。実機の電源断は未検証です。

[Rustから抽出した外側ループの証明](verification/lean/OuterLoop.lean)では、正常な木の走査が必ず成功して終了することを示します。[スタックとマップの証明](verification/lean/Collections.lean)では、ページ読み取りの契約と標準型の操作モデルから、ループが必要とする条件を導きます。[ページ読み取りの証明](verification/lean/PageRead.lean)では、保存されたページのバイト列とコーデックのモデルから読み取り契約を導きます。[ページ書き込みの証明](verification/lean/PageWrite.lean)では、Rustから抽出したエンコードと書き込みの処理をこの読み取り契約につなぎます。コーデックとバイト入出力の契約のもとで、保存に成功した木を開き直すと、公開範囲の後ろに未公開のバイト列が残っていても、キー・値・枝の構造が元と一致します。[ページ割り当ての証明](verification/lean/Allocator.lean)では、回収・割り当て・書き込みをつなぎました。確定版と全復旧候補を網羅した整列済みの走査結果を前提に、再利用と末尾追記のどちらでも保護対象を上書きせず、書き込みがどのバイトで途切れても確定版以降の完全な一版を復旧できることを示します。[繰り返し割り当ての帰納証明](verification/lean/Repeated.lean)では、同一更新中に何度予約しても、新規ページ同士は重ならず、残った空き領域にも予約済みのバイトが含まれないことを示します。

[更新をまたぐ帰納証明](verification/lean/Updates.lean)では、公開後の空き領域を次の更新へ引き継ぎ、確定版と復旧候補を保護します。新しいルートからたどる各フレームが既存の保護対象か今回の予約領域であること、再回収時に全候補を網羅して走査することが前提です。

[更新ページの由来の証明](verification/lean/Origins.lean)では、挿入・削除・分割・ルート縮退をモデル化し、各ページの書き込み記録と更新後の走査から、この由来の条件を導きます。分割位置と子の昇格判定はRust本体から抽出しています。

[再帰処理の証明](verification/lean/Recursive.lean)では、insertとdeleteが共用するRust関数を抽出しました。子のアドレスが親より小さく、各ページの処理が戻るという条件で終了を証明し、ページ単位の契約から木全体の更新手順を導きます。削除対象がなければ親ページを書き直しません。

[子ページ選択の証明](verification/lean/Routing.lean)では、1件検索・範囲走査の開始位置・挿入・削除が共用する二分探索を検証しています。検索キー以下の境界キーのうち最大のものを選び、該当する境界がなければ先頭の子を選びます。正常な木で対象の行が存在する場合、その行を含む子へ再帰することも証明しました。

[葉ページ内の二分探索の証明](verification/lean/LeafSearch.lean)では、検索・挿入・削除で共用するRustの探索処理を検証しています。キーが厳密な昇順なら、一致する行の位置か、順序を保って挿入できる位置を返します。その位置で挿入・削除した結果が論理モデルと一致することも示しました。

[getの探索ループの証明](verification/lean/PointGet.lean)では、子ページの選択と葉の二分探索をつなぎました。正常に読み取れる同一の版について、指定したキーと値の組が論理的な行集合に存在するときに限り、その値を返します。キーが存在しなければ `Ok(None)`、探索中の読み取りに失敗すれば元のエラーを返します。

[範囲走査の証明](verification/lean/RangeVisit.lean)では、同じ版のルートから走査し、両端を含む範囲内の行だけをID昇順で一度ずつ渡すことを示しています。正常に完了したときの出力は、論理的な行集合を `restrict` で絞った結果と順序まで一致します。ID範囲で先に絞ってから元の条件を適用しても結果は変わりません。

標準型とJSON・MessagePack・Postcardの実装はRustテストでも確認しています。[Leanの走査証明](verification/lean/Walk.lean)は、走査成功時に記録したアドレスとルートからたどれるアドレスが一致することを示し、[回収・再利用の証明](verification/lean/Maintenance.lean)につなぎます。復旧候補が複数あれば各走査結果の和集合を保護します。CLIではディレクトリ同期に成功して候補が一つに確定してから走査します。[証明の前提と範囲](verification/README.md#reachable-frames)も参照してください。

## 条件を合成して選ぶ

条件を `.and(...)` で合成し、`restrict` に渡せます。二つの条件の積集合を取ることと、二つの制限を順に適用することは、選ばれる要素について同じ結果になります。

```rust
use persist_collections::{IdRecords, RecordPredicate, restrict};

fn main() -> std::io::Result<()> {
    let mut records = IdRecords::empty();
    records.apply(records.prepare_insert("メモ".into())?)?;
    let condition = RecordPredicate::IdBetween(1..=10).and(RecordPredicate::TextEq("メモ"));
    assert_eq!(restrict(&records, condition).map(|(id, _)| id).collect::<Vec<_>>(), [1]);
    Ok(())
}
```

CLIの `query <本文> [<最初のID> <最後のID>]` は本文の完全一致を調べます。ID範囲を指定すると、両端を含む条件を本文条件と合成します。B+木では先にID範囲まで移動し、そこにある候補だけ本文を照合します。本文条件だけの場合は全体を走査します。

条件の合成とIDによる範囲絞り込みで結果が一致することを、[Lean 4モデル](lean/README.md)で証明しています。

### 検索戦略を選ぶ

```rust
use persist_collections::{AssociateKey, FullScan, OrderedRange, PersistentBPlusTree,
                          RecordPredicate, restrict};

let mut tree = PersistentBPlusTree::new();
tree.associate_key(2, "note")?;
tree.associate_key(5, "other")?;
tree.associate_key(9, "note")?;
let p = RecordPredicate::IdBetween(1..=6).and(RecordPredicate::TextEq("note"));
let scan = restrict(&tree, p.clone().using(FullScan));
let indexed = restrict(&tree, p.using(OrderedRange));
assert!(scan.eq(indexed));
# Ok::<(), std::io::Error>(())
```

両方ともキー2だけを返します。`FullScan` は全件を順に調べます。`OrderedRange` はコレクションの範囲走査を使います。`PersistentBPlusTree` では下限まで移動し、範囲内の候補への参照を一時的にまとめてから条件を判定します。本文だけの条件ではキー0を含む全域が候補です。`IdRecords` も両方に対応し、既定は従来どおり範囲走査です。

新しい候補列挙方式は `SearchStrategy` を実装して追加できます。たとえばハッシュ索引では同じ版のIDを昇順に保持し、対応できない条件では全件走査に戻します。すべての一致行を元の順序で一度ずつ候補に含めれば、共通の判定処理が元の条件を適用します。[Leanの同値性証明](verification/lean/SearchStrategy.lean)も参照してください。

### 検索戦略の自動選択

```rust
use persist_collections::{AccessPath, AssociateKey, Auto, PersistentBPlusTree,
                          RecordPredicate, restrict};

let mut tree = PersistentBPlusTree::new();
for id in 0..64 {
    tree.associate_key(id, "note")?;
}
let p = RecordPredicate::IdBetween(7..=7).and(RecordPredicate::TextEq("note"));
let plan = Auto.explain(&tree, &p);
assert_eq!(plan.path, AccessPath::OrderedRange);
assert_eq!(restrict(&tree, p.using(Auto)).count(), 1);
assert_eq!(Auto.explain(&tree, &RecordPredicate::TextEq("note")).path,
           AccessPath::FullScan);
# Ok::<(), std::io::Error>(())
```

`using(Auto)` を指定すると、アドレスの一意性と昇順の保証を確認し、その版の件数 n を走査せずに取得します。候補の上限 k は、両端を含むID範囲の幅と n の小さい方です。欠番が多いと過大評価することがあります。本文条件だけなら k = n です。

[Leanで検証した計算処理](verification/lean/CostProof.lean)で探索の仕事量 h = ceil(log₂ n) を計算します。n ≤ 1 では h = 0 です。全件走査の n に対し、`PersistentBPlusTree<u64, _>` は探索・候補の一時保存・判定で h + 2k、`IdRecords` は両端の探索と判定で 2h + k と見積もります。上の例では全件走査が64、B+木の範囲走査が8です。同点や見積もり不能の場合は全件走査を選びます。COWのストリーミング走査は h + k です。仕事量は u64 の最大値で飽和します。全結果を読む場合の目安で、実測時間は保証しません。[Leanで任意の見積もりに対する結果の同値性を証明しています](verification/lean/Optimizer.lean)。

### 分布統計を使う

```rust
use persist_collections::{AccessPath, AssociateKey, Auto, Histogram,
                          PersistentBPlusTree, RecordPredicate, restrict};

let mut tree = PersistentBPlusTree::new();
for i in 0..128 {
    tree.associate_key(i * 1000, if i % 2 == 0 { "a" } else { "b" })?;
}
let stats = Histogram::analyze(&tree);
let p = RecordPredicate::IdBetween(0..=3000).and(RecordPredicate::TextEq("a"));
let plan = Auto.with_statistics(&stats).explain(&tree, &p);
assert_eq!(Auto.explain(&tree, &p).path, AccessPath::FullScan);
assert_eq!(plan.path, AccessPath::OrderedRange);
assert_eq!(plan.estimated_candidates, 4);
assert_eq!(plan.estimated_matches, Some(2));

tree.associate_key(7, "a")?;
assert_eq!(restrict(&tree, p.using(Auto.with_statistics(&stats))).count(), 3);
# Ok::<(), std::io::Error>(())
```

[Leanの統合証明](verification/lean/Histogram.lean)では、Rustから抽出したループがID順の集合を分割し、候補件数を推定して検索経路を選ぶところまで検証しています。統計の作成後に集合が更新されても成立します。本文の頻度は一致件数の推定に使います。経路選択には範囲の候補件数と現在の索引の該当件数を使います。

統計を作成・更新するには、明示的に `Histogram::analyze` を呼びます。1回の順序走査で件数がほぼ等しい最大64区間に分け、各区間の両端のキーと上位16種類までの本文と頻度を保持します。集計中は1区間の各本文への参照を一時的に保持して整列します。区間の内部は均一分布を仮定し、未登録の本文には残りの値の平均頻度を使います。全種類を登録済みなら未登録の頻度は0です。件数は現在の総数に合わせて補正します。

現在の件数は `QueryStats` が提供します。別の推定方法は `Statistics<T>` で追加できます。ID索引は本文の照合前に範囲内の候補をすべて読むため、戦略の比較には現在の上限で抑えた候補件数を使います。統計が空、または推定不能なら従来の `Auto` に戻ります。[古い統計](verification/lean/Statistics.lean)で処理量や一時メモリが増える場合があります。推定0件でも検索範囲、条件、参照する版を変えません。

### 安定ソート

`sort` は有限の入力を昇順に並べます。`sort_by` には一貫した全前順序を定める比較関数を渡します。どちらも入力を消費して Vec を返し、重複を残したまま同順位の要素の入力順を保ちます。

```rust
use persist_collections::{sort, sort_by};

assert_eq!(sort([3, 1, 3, 2]), [1, 2, 3, 3]);
let rows = [("b", 2), ("a", 2), ("c", 3)];
let ranked = sort_by(rows, |a, b| b.1.cmp(&a.1));
assert_eq!(ranked, [("c", 3), ("b", 2), ("a", 2)]);
```

[Leanの証明](verification/lean/Sorting.lean)では、このマージソートを頻度集計とTop-Kに接続しています。比較回数は O(n log n)、追加領域は O(n) です。要素を複製せずに移動し、分割と併合の際にバッファを確保します。

### 同値類への分割

`group_by(values, key)` はキーが等しい要素を同じグループにまとめます。分類には一貫したキー関数を指定し、キーには `Ord` を実装した型を使います。各要素のキーは1回だけ計算します。グループはキー昇順で、各グループ内では重複と入力順を保ちます。

```rust
use persist_collections::{frequencies, group_by};

let words = ["tea", "go", "cat", "go"];
let classes = group_by(words, |s| s.len());
assert_eq!(classes.counts(), frequencies(words.map(str::len)));
let mut groups = classes.iter();
assert_eq!(groups.next(), Some((&2, &["go", "go"][..])));
assert_eq!(groups.next(), Some((&3, &["tea", "cat"][..])));
```

`iter()` は1本の配列から各グループのスライスを返します。`into_values()` はグループ順に並んだ全要素を取り出します。`frequencies` は要素自身をキーにし、サイズ0の値を使う特殊形です。[Leanで分割と重複度の保存を証明しています](verification/lean/Grouping.lean)。

### 型付き関係代数

```rust
use persist_collections::{Auto, logical::typed::{rows, scan}};

let sales = vec![(2_u32, 3_u16), (1, 4), (2, 5), (1, 0)];
let products = [(1_u32, "tea"), (2, "milk")];

let query = scan(&sales)
    .map(|(_, sale)| sale)
    .restrict(|sale| sale.1 > 0)
    .join(rows(&products), |sale| sale.0, |product| product.0)
    .map(|(sale, product)| (product.1, u64::from(sale.1)))
    .group_by(|row| row.0)
    .fold_groups(0_u64, |total, (_, amount)| total + amount);

let (result, report) = Auto.optimize(&query).execute_with_trace();
assert_eq!(result, [("milk", 8), ("tea", 4)]);
assert_eq!(result, query.execute());
assert_eq!(report.joins.len(), 1);
```

各式の出力型が次の操作の入力型になります。`rows` は任意のRustの値のスライスを借用し、`scan` は集合のアドレスも保持します。整数行への変換は不要です。下記の列番号を使うAPIと同じ `Auto.optimize` で最適化できます。

| 操作 | 必要な性質 |
| --- | --- |
| scan / range | Collection / OrderedAddresses |
| restrict / map | 行の参照に対する述語 / 別の型への関数 |
| join_eq | 左右で同じ Eq キー。二重ループを使用 |
| join_ordered | Ord キー。左右のキーが整列済みなら Merge も選択可 |
| join | Ord + Hash キー。Hash も選択可 |
| group_by | Ord キー。キー昇順で各グループ内の元の順序を保持 |
| fold / fold_groups | 複製できる初期値と左から適用する関数。グループ別集計の入力はキーと要素の Vec の組 |

呼び出し側が結合メソッドを指定し、コンパイラが型の条件を検査します。Auto は適用可能な実行方式から選びます。1行が複数の組に含まれるため、結合する要素には Clone が必要です。構造体自体が Clone を持たなくても参照のまま結合できます。

副作用がなく、同じ入力で常に同じ値を返す関数と、比較・ハッシュが整合するキーを使ってください。最適化時は restrict・map・左畳み込みを連続処理するため、関数の呼び出し順が変わり得ます。結合とグループ化では中間結果を保持します。型付きAPIは指定した結合木を保ち、任意のクロージャを解析する条件移動や結合木の組み替えは行いません。[型付きのLean証明](verification/lean/TypedPlan.lean)は順序を保つ処理の合成とコストに基づく二項結合を扱います。

#### 関数の性質と集合の性質

```rust
use persist_collections::{Auto, logical::typed::laws::{Checked, Rewrite, domain}};

type Threshold = Checked<u8, bool, false, true, true>;
let threshold = Threshold::verify(|x| x >= 128).unwrap();
let q = domain::<u8>().map_with(threshold).sort().distinct();
let (values, trace) = Auto.optimize(&q).execute_with_trace();
assert_eq!(values, [false, true]);
assert_eq!(values, q.execute());
assert_eq!(trace.rewrites, [Rewrite::SkipSort]);
let coverage = q.covers_domain();
assert_eq!(Auto.optimize(&coverage).execute(), [true]);
```

性質が分かる写像には `map_with` を使います。`Checked<A, B, I, S, M>` の末尾3つは順に単射・全射・単調非減少の検査を要求します。false は未確認を意味します。入出力が bool または u8 の場合、`verify` は各入力の出力を一度だけ取得し、要求した性質を満たさなければエラーを返します。両実行方式とも固定した対応表を使います。例のしきい値関数は単調で全射です。整列は省けますが、重複する真偽値を取り除く処理は必要です。

| 根拠 | 最適化 |
| --- | --- |
| 入力が一意で写像が単射 | 初出順の重複除去を省略 |
| 入力が昇順で写像が単調非減少 | 安定整列を省略 |
| 入力が定義域全体を含み写像が全射 | covers_domain の走査を省略 |
| 結合則と両側単位元 | 連続する2区間を元の順に集約（Concat） |
| さらに交換則 | 偶数・奇数位置を別々に集約（u64 の WrappingSum） |

`addresses` は OrderedAddresses のアドレスを、`ordered_set` は BTreeSet のスナップショットを、`domain` は有限型の全値を使います。`Then(f, g)` は両方が保証する性質を引き継ぎます。Identity は3性質をすべて保ち、Widen は u32 を u64 に変換します。restrict 後は全域を含む保証を外し、通常の map 後は3つとも未確認に戻します。法則を備えた演算には `reduce_with` を使います。通常の fold は左から順に実行します。処理の分割による高速化は入力に依存します。

#### 準同型による map と fold の順序選択

```rust
use persist_collections::{Auto, logical::typed::{rows, laws::{
    Concat, MapFoldOrder, Scale, Utf8Bytes, WrappingSum,
}}};

let q = rows(&[2_u64, 3, 4]).map(|&x| x)
    .map_with(Scale(5)).reduce_with(WrappingSum);
let (result, trace) = Auto.optimize(&q).execute_with_trace();
assert_eq!(result, [45]);
assert_eq!(trace.map_folds[0].chosen, MapFoldOrder::FoldThenMap);
assert_eq!(q.execute(), result);

let text = rows(&["茶", "tea"]).map(|s| s.to_string())
    .reduce_with(Concat).map_with(Utf8Bytes);
let (length, trace) = Auto.optimize(&text).execute_with_trace();
assert_eq!(length, [6]);
assert_eq!(trace.map_folds[0].chosen, MapFoldOrder::MapThenFold);
```

モノイド準同型は演算と単位元の両方を保ちます。隣り合う `map_with` と `reduce_with` で、準同型が保証する演算の組が一致すると、Auto は両順序の推定作業量を比較します。最初の例では合計後に1回だけ定数倍し、次の例では文字列を連結せずにUTF-8のバイト数を合計します。

`Scale(k)` は 2⁶⁴ を法とする定数倍で WrappingSum を保ちます。WrappingProduct にはこの保証がありません。`Utf8Bytes` は Concat から WrappingSum への準同型です。`Then(Utf8Bytes, Scale(3))` のように中間の演算が一致する場合は性質を合成できます。通常のクロージャや任意の初期値を取る `fold` は指定した順序を保ちます。

入力をメモリに保持して実件数 n を取得します。写像の作業量を m、入力側の演算を s、出力側を t として、n×(m+t) と n×s+m を比較します。基本の写像と数値演算は各1、文字列連結は4、合成写像は各写像の合計です。推定値は u64 の上限で飽和し、同点なら指定した順序を保ちます。両方の推定値は実行履歴で確認できます。メモリ確保や文字列長を含まないため実時間の最短は保証しません。[Leanでの証明](verification/lean/Homomorphism.lean)も参照してください。

#### 準同型による増分集計

```rust
use persist_collections::{Incremental, IdRecords, logical::typed::laws::Utf8Bytes};

let mut bytes = Incremental::new(IdRecords::empty(), Utf8Bytes)?;
let first = bytes.insert("茶".into())?;
let change = bytes.source().prepare_insert("tea".into())?;
bytes.apply(change)?;
assert_eq!(bytes.total(), 6);
bytes.delete(first)?;
assert_eq!(bytes.total(), 3);
# Ok::<(), std::io::Error>(())
```

コレクションを `Incremental::new` に渡すと初回に全件を読み、メモリ上に合計を保持します。u64 の合計には `Scale(1)`、定数倍には `Scale(k)`、UTF-8 のバイト数には `Utf8Bytes` を使います。`Then(Utf8Bytes, Scale(2))` のような合成も可能です。集計先が WrappingSum と保証された準同型を受け付けます。集計先に加法逆元があるので、入力側で演算を元に戻せない場合も削除できます。

保持しているコレクションから古い値を読み、合計 − 旧値の寄与 ＋ 新値の寄与を 2⁶⁴ を法として計算します。値がなければ寄与は0です。更新に成功したときだけ合計を差し替えます。`total()` は定数時間、集計の更新で調べる値は最大2件です。位置検索・要素の移動・バッチ用の複製には元の操作のコストがかかります。集計は値だけに依存するため、後続要素の位置が変わっても再集計は不要です。

| 対象 | 更新の意味 |
| --- | --- |
| IdRecords | 自動採番の挿入・ID削除・IdChange。存在しないIDの削除はエラー |
| PersistentBPlusTree | 挿入は既存キーなら置換。存在しないキーの削除は変更なし |
| Vec | 末尾追加・位置指定の挿入、削除、置換 |
| 固定長配列 | 置換のみ |

既存の `apply` 関数やコレクションの読み取り操作にも対応します。`source()` は参照を返し、`into_inner()` は所有権を戻します。保存済みのコレクションを再度開いたら初回だけ再集計してください。集計値自体の永続化やクラッシュ復旧は含みません。[任意の更新列に対するLean証明](verification/lean/Incremental.lean)も参照してください。

#### 逆元のない演算のための集計木

```rust
use persist_collections::{AggregationTree, Minimum, VecChange, logical::typed::laws::Concat};

let mut low = AggregationTree::new([7, 2, 5], Minimum);
low.delete(1)?;
assert_eq!(low.total(), Some(5));
low.apply(VecChange::Replace { at: 0, value: 3 })?;
assert_eq!(low.total(), Some(3));

let mut text = AggregationTree::new(["a", "c"].map(String::from), Concat);
let old = text.total();
text.insert(1, "茶".to_owned())?;
assert_eq!(old.to_string(), "ac");
assert_eq!(text.total().to_string(), "a茶c");
assert_eq!(text.total().len(), 5);
# Ok::<(), std::io::Error>(())
```

AggregationTree は位置が0から始まるメモリ上の列です。葉に各要素を保持し、各分岐に左右の順で結合した部分集計を保持します。insert・delete・replace・apply(VecChange) で列と集計を一緒に更新します。既存の apply、restrict、型付きの走査にも対応します。位置が範囲外ならエラーを返し、元の木を保ちます。

Minimum と Maximum は空入力では None、同値なら最初の要素を返します。Concat が返す Rope は断片を共有し、バイト数は定数時間で取得できます。文字列全体の取り出しでは断片をたどってバイト列をコピーします。ViaMonoid(WrappingProduct) なら0を含む積も扱えます。独自の Aggregation には副作用のない結合的な演算と両側単位元が必要です。

初期構築のノード数は O(n) です。AVL木の更新時には O(log n) 個のノードを作り直し、変更のない部分木を旧版と共有します。実際の処理時間は集計値の複製や結合のコストに依存します。total() は集計値を1つ複製します。旧版の保持はメモリ上に限ります。[Leanの証明](verification/lean/AggregationTree.lean)では任意の更新列で順序を含む結果を検証しています。

#### 集計方式の自動選択

`Auto.aggregate` は Vec または固定長配列をメモリ上で所有します。同じ期間の読み取り回数、
更新回数、そのうち要素移動を伴う更新回数を指定します。配列は置換だけが可能です。
`Auto.explain_aggregate` で構築前に推定コストを比較できます。同点なら読み取り時の全件再計算、
差分更新、順序を保つ集計木の順に優先します。差分更新はラップ加算への準同型が確認できる写像と
`ViaMonoid(WrappingSum)` に対応します。最小値・最大値・文字列連結は全件再計算か集計木を使います。
`Auto.aggregate_with` は非対応の方式を拒否します。現在の件数で再評価するには明示的に
`replan` を呼びます。方式が変わると現在の全要素から再構築します。

```rust
use persist_collections::{Auto, AggregateStrategy, AggregateWorkload, MappedSum,
    logical::typed::laws::Scale};

let mut v = Auto.aggregate(vec![1_u64; 128], MappedSum(Scale(2)),
    AggregateWorkload { reads: 500, updates: 10, shifts: 0 });
assert_eq!(v.plan().strategy, AggregateStrategy::Delta);
v.replace(0, 4)?;
assert_eq!(v.total(), 262);
v.replan(AggregateWorkload { reads: 10, updates: 200, shifts: 200 });
assert_eq!(v.plan().strategy, AggregateStrategy::Tree);
assert_eq!(v.total(), 262);
# Ok::<(), std::io::Error>(())
```

#### 実行時統計による自動切り替え

全件再計算から始め、集計値の読み取りと成功した更新を合わせて N 回ごとに評価します。
末尾以外の挿入・削除を要素移動として数え、直近の実績から次の期間を予測します。
現方式の構築費用は除き、移行先には全要素のコピーと再構築の費用を加えます。
同じ候補が2期間連続で現方式より低コストなら、その場で移行します。
読み取りでも移行が起きるので `total()` は可変参照を取ります。
`observed()` は集計中の実績、`pending()` は次の候補、`plan()` は前回の推定値と稼働中の方式を返します。
期間が短すぎると長期的には有利な移行を見送る場合があります。

```rust
use persist_collections::{Auto, AggregateStrategy, MappedSum, logical::typed::laws::Scale};
let mut v = Auto.adaptive_aggregate(vec![1_u64; 128], MappedSum(Scale(2)),
    std::num::NonZeroU64::new(32).unwrap());
for _ in 0..64 { assert_eq!(v.total(), 256); }
assert_eq!(v.plan().strategy, AggregateStrategy::Delta);
assert_eq!(v.switches(), 1);
```

#### 4領域で共通の適応的最適化

`adaptive::Controller::step` は観測・予測・選択・移行の4関数を合成します。
同じ候補が2回続けて勝つと切り替えます。現方式が使えなくなった場合は即座に切り替えます。
移行が失敗すると現方式と保留中の候補を維持します。移行関数は失敗時に対象を変更しない契約です。

集計とメモリ上の IdRecords の索引は直近の操作回数から予測します。
索引の維持方式を変えるときは未反映IDの同期費用も見積もります。
`db.restrict` は維持管理用の読み取り回数に含まれますが、`data()` 経由の直接参照は含まれません。
検索と等値Joinは現在の条件・件数・キー順序などを確認し、利用できる各経路の直近2回の
推定コストを平均します。実行時間は計測しません。同種のクエリごとに制御器を使い回してください。
実行経路は毎回作り直します。Joinの索引作成は `with_index()` で明示します。

```rust
use persist_collections::{Auto, IdRecords, JoinTable, RecordPredicate, restrict};
let mut db = Auto.adaptive_index(IdRecords::empty(), 8.try_into().unwrap());
db.insert("blue".into())?;
assert_eq!(db.restrict(RecordPredicate::TextEq("blue")).len(), 1);

let mut search = Auto.adaptive_search();
let mut joins = Auto.adaptive_join();
let right = JoinTable::new([1, 1, 2], |x| *x).with_index();
for _ in 0..4 {
    let p = RecordPredicate::TextEq("blue").using(&mut search);
    assert_eq!(restrict(db.data(), p).count(), 1);
    let plan = right.plan_adaptive([1, 2], |x| *x, &mut joins);
    assert_eq!(plan.iter().count(), 3);
}
# Ok::<(), std::io::Error>(())
```

#### 最適化の目的を選ぶ

集計・検索・索引・Join の各適応型APIで `set_objective` を呼びます。
目的を変更すると保留中の候補と過去のスコアを破棄し、現方式と観測回数は維持します。
索引では内部の検索にも同じ目的を適用します。既定は CPU の推定作業量です。

メモリは1枠8バイトで追加の作業領域を概算します。共通の入力、結果、移行時の一時コピーは除きます。
レイテンシーは集計では観測した操作種別の最大コストと移行費用の按分、索引では維持と同期、
検索では処理量とアクセスの追加負担、Joinでは初回照合までの負担を見積もります。実測時間ではありません。

`DiskIo` は読み書きの合計バイト数です。組み込みの4領域はメモリ上で動くため全候補がゼロとなり、
現方式が有効なら維持します。ストレージを使う場合は `StrategyCostModel::evaluate` などの
見積もりに遅延の推定値を加え、利用可能な候補の `CostEstimate` を `Controller::step_costs` に渡せます。
`Weighted` は同期回数にも独立した重みを指定できます。各単位を共通尺度に換算する整数を指定し、
計算が上限を超える場合は最大値に固定します。

```rust
use persist_collections::{Auto, Objective, Weights, MappedSum, logical::typed::laws::Scale};
let mut v = Auto.adaptive_aggregate(vec![1_u64; 128], MappedSum(Scale(2)),
    8.try_into().unwrap());
v.set_objective(Objective::Memory);
for _ in 0..16 { assert_eq!(v.total(), 256); }
v.set_objective(Objective::Weighted(Weights {
    cpu: 1, latency: 8, memory: 2, ..Default::default()
}));
for _ in 0..16 { assert_eq!(v.total(), 256); }
```

#### Pareto最適化と制約付き選択

評価時に利用可能な候補から、上限を超えたものを除きます。次に CPU 作業量、追加メモリ、
ディスク読み書き合計、遅延、同期回数のすべてで同等以下のコストを持ち、少なくとも一つで
より低コストな別の候補がある場合、その候補に劣る方式を除きます。全指標が同じ候補は両方残ります。
この Pareto 前線から目的関数で選びます。現方式が前線から外れたらその場で移行し、
前線に残れば通常の2回確認を行います。検索と Join は現在の候補を絞ってからスコアを平均します。

4領域とも `PlanningMode::Pareto` を選べます。上限なしなら `memory_bytes: None`、
既定動作に戻す場合は `PlanningMode::Scalar` を指定します。下の例の100 MiBは評価時の
推定追加メモリの上限です。プロセス全体や移行中の実メモリを制限する機能ではありません。
複数資源に同時に上限を設ける場合は、方式ごとに一つの推定値を用意し、
`Constraints::frontier` と `Controller::step_constrained` を使います。候補がなければ
移行処理を呼ばずに `SelectionError::Infeasible` を返します。方式の重複はエラーです。
移行関数は失敗時に元の状態を保つ必要があります。

```rust
use persist_collections::{Auto, Objective, PlanningMode, MappedSum, logical::typed::laws::Scale};
let mut v = Auto.adaptive_aggregate(vec![1_u64; 128], MappedSum(Scale(2)),
    8.try_into().unwrap());
v.set_mode(PlanningMode::Pareto { memory_bytes: Some(100 * 1024 * 1024) });
v.set_objective(Objective::Latency);
for _ in 0..16 { assert_eq!(v.total(), 256); }
```

#### 集合操作で組み立てる最適化

`pareto` は配列・Vec・スライスなどを繰り返し走査し、入れ子の `restrict` で
制約を満たし、他の候補に支配されない要素を残します。同じ入力には同じ結果を返す
制約判定と厳密な優越判定を渡してください。元のアドレス・順序・重複は保たれます。
`argmin_by_key` は `map` で各候補を一度ずつ採点し、左からの `fold` で最初の最小値を残します。
空なら `None` を返します。共通制御器は同点時に現方式を優先し、その方式が候補に残っているかも
同じ畳み込みで判定します。最悪の走査時間は候補数の二乗に比例し、中間の候補一覧を確保せずに選択できます。

```rust
use persist_collections::{argmin_by_key, pareto};

// (memory, latency)
let plans = [(20, 100), (80, 20), (150, 5), (90, 50)];
let frontier = pareto(&plans, |x| x.0 <= 100,
    |a, b| a.0 <= b.0 && a.1 <= b.1 && a != b);
let best = argmin_by_key(frontier, |(_, x)| x.1);
assert_eq!(best, Some((1, &plans[1])));
```

#### 式の書き換え規則

型付き計画では `Auto.optimize` が連続する条件を短絡評価する論理積にまとめ、
直後に左畳み込みがある写像をその集計処理に組み込みます。適用した規則は
`FuseRestrict`、`ReorderRestrict`、`FuseMapFold` として記録されます。
通常の条件は記述順を守ります。`restrict_independent` は副作用がなく、他の条件を
満たさない入力にも単独で安全に適用できる条件にだけ使います。同じ標本数に対する
除外件数を指定すると、単位作業量あたりの除外件数が多い条件を先に試します。
同点なら順序を保ちます。融合済みの条件群はさらに融合できますが、他の条件と交換しません。
行の順序と畳み込み順は変わりません。

最適化処理自身も `rewrite::conjunction` と `rewrite::mapped_step` を使って
Pareto判定と採点を行います。遅延とディスクの上限が両方有効なときは、
読み書き量を加算する前に遅延を比較します。

```rust
use persist_collections::{Auto, logical::typed::{rows, laws::Rewrite}, rewrite::PredicateCost};
let input = [3, 2, 3, 9];
let query = rows(&input)
    .restrict_independent(PredicateCost { work: 5, rejects: 1 }, |&&x| x % 2 == 1)
    .restrict_independent(PredicateCost { work: 1, rejects: 1 }, |&&x| x < 8)
    .map(|&x| x * 2)
    .fold(0, |sum, x| sum + x);
let (result, trace) = Auto.optimize(&query).execute_with_trace();
assert_eq!(result, [12]);
assert_eq!(result, query.execute());
assert!(trace.rewrites.contains(&Rewrite::ReorderRestrict));
```

#### E-Graphによる等式飽和

0個以上の条件に1回の写像と左畳み込みが続く式で、明示的に `Auto.saturate` を使えます。
通常の型付き計画では引き続き局所的な書き換えを使います。
`RuleSet` は条件交換・条件融合・写像と畳み込みの融合を表す規則の集合です。
`all_rules()` から不要な規則を除けます。条件IDは記述順の添字です。
すべての候補で同じ純粋かつ全域的な関数を使ってください。
隣り合う独立した条件だけを交換し、順序を固定した条件を飛び越えません。
行の順序と畳み込み順は保持されます。

適用済みの条件集合ごとに途中式を共有し、新しいノードが増えなくなるまで規則を適用します。
`extract` は完成した各式を採点し、制約を満たす最小値のうち最初の式を返します。
既定の推定では1000行あたりの除外数を使い、行参照と写像結果は各8バイト、ディスクI/Oはゼロとします。
式全体の見積もりは `extract_with` で差し替えられます。
候補数は階乗規模に増え得ます。条件は最大64個、既定の上限は8192ノード、64ラウンド、10万式です。
上限超過はエラーです。`visit` は式数の上限に達する前に一部の式を返している場合があります。

```rust
use persist_collections::{Auto, Constraints, Objective, rewrite::PredicateCost,
    egraph::{all_rules, Limits, Test}};
let tests = [
    Test::Independent(PredicateCost { work: 10, rejects: 50 }),
    Test::Independent(PredicateCost { work: 1, rejects: 500 }),
];
let graph = Auto.saturate(&tests, &all_rules(), Limits::default()).unwrap();
let plan = graph.extract(1_000, Objective::Cpu, Constraints::default()).unwrap();
assert_eq!(plan.evaluated, 8);
assert_eq!(plan.expression.groups(), [vec![1, 0]]);
let answer = plan.expression.execute(&[1, 2, 2, 3, 4],
    |id, &x| if id == 0 { x > 1 } else { x % 2 == 0 },
    |&x| x * 2, 0, |sum, x| sum + x);
assert_eq!(answer, 16);
```

#### 関係代数の等式飽和

`Auto.saturate_relational` は整数行の `LogicalPlan` を受け取ります。
`JoinCommute` と `JoinAssociate` で、連続する内部等値結合ごとに左右の交換と木の回転を繰り返します。
その領域内で入力集合が同じ部分木を共有します。元の列配置と行位置の順序を復元するため、
同じ値を持つ行も出現回数どおりに残ります。`PushDown` は単一列の条件を射影や結合の手前に移します。
グループ化を越えられる条件はキーに対するものだけです。`FuseProject` はアフィン射影を合成します。
`GroupFold` はグループを作ってから集計する方法に加えて、キー別の直接集計を候補にします。
`FuseMapFold` は件数とラップ加算の集計に必要な列を直接評価できます。

`expression.joins()` と `expression.operators()` で計画を確認できます。
共通の抽出器は既定で推定件数と結合コストを使い、完成した式全体を比較します。
`extract_with` で推定方法を差し替えられます。1結合領域は最大10入力で、
式数の上限は列挙前に確認します。汎用の型付き計画とは別に明示的に呼び出します。

```rust
use persist_collections::{Auto, Constraints, Objective, egraph::{all_rules, Limits},
    logical::{Aggregate, Compare, LogicalPlan}};

let sales = LogicalPlan::source(2, [vec![1, 4], vec![2, 8], vec![1, 5]]).unwrap();
let tags = LogicalPlan::source(1, [vec![1], vec![1], vec![2]]).unwrap();
let q = sales.join(tags, 0, 0).unwrap()
    .restrict(1, Compare::Gt, 4).unwrap()
    .group_by(0).unwrap().fold(Aggregate::Sum(1)).unwrap();
let graph = Auto.saturate_relational(&q, &all_rules(), Limits::default()).unwrap();
let plan = graph.extract(Objective::Cpu, Constraints::default()).unwrap();
assert_eq!(plan.expression.execute(), [vec![1, 10], vec![2, 8]]);
assert_eq!(plan.expression.execute(), q.execute());
```

#### 型と性質から導くE-Graph

`Auto.saturate_typed` は型付き計画を借用し、クエリを実行せずに非巡回のグラフを組み立てます。
演算の出現ごとに元のRustの出力型を保つ同値類を作り、子から親へ一度たどって候補を導きます。
`rules()` は演算ごとの候補、`visit` は式全体の候補を列挙します。共通の
`extract` または `extract_with` で選択し、`actions()` で親から子の順に実行方法を確認できます。

入力の昇順性・一意性・全域の網羅性は、それぞれ単調・単射・全射の証拠を持つ写像で引き継ぎます。
通常の写像ではこれらを引き継がず、条件で絞ると網羅性を解除します。
グループ化の結果と単一行の集計結果には昇順性と一意性があります。
準同型は演算の型まで照合し、可換な場合だけ要素を交互に振り分けて集計します。
独立した条件は順序を交換できます。Joinは照合順序を逆にして元の出現順を復元でき、
順序付きキーなら既存の実行戦略も選べます。GroupByでは順序付きマップも候補になります。

射影 π に対して π(x) = π(y) ならば f(x) = f(y) となるとき、f は π のみに依存します。
内部結合の直後に `laws::left` または `right` で引数を片側に限定すると、
`restrict_on` はその側への条件押し下げ、B をキーの入力とする `join_on` は
A ⋈ (B ⋈ C) への再結合が候補になります。結果は元の ((A,B),C) の形と出現順に戻します。
関数は未結合の行でも定義され、副作用がないことが前提です。両側を受け取る任意の
クロージャは移動しません。押し下げ後の件数は半分と仮定し、二重ループの
結合順序だけが異なる候補の既定の作業量は同じです。

```rust
use persist_collections::{Auto, egraph::Limits, logical::typed::{
    rows, laws::{left, right}, graph::Action,
}};
let a = [1u8, 2];
let b = [(1u8, 8u16), (2, 9)];
let c = [9u16];
let ab = || rows(&a).join_eq(rows(&b), |x| **x, |y| y.0);
let filtered = ab().restrict_on(left(|x: &&u8| **x > 1));
let chain = ab().join_on(rows(&c), right(|b: &&(u8, u16)| b.1), |c| **c);
let g = Auto.saturate_typed(&chain, 2, Limits::default()).unwrap();
assert!(g.rules().any(|a| a == Action::Reassociate));
g.visit(|e| assert_eq!(e.execute(), chain.execute()));
assert_eq!(filtered.execute().len(), 1);
```

#### 実行時に永続化戦略を切り替える

`json` と `checksum` を有効にし、ロック・原子的な名前変更・ディレクトリ同期を
保証するUnixのローカルファイルシステムで、専用の空ディレクトリを用意します。
例では一時ディレクトリを使います。本番では永続的なパスを指定してください。

```rust
# #[cfg(all(unix, feature = "json", feature = "checksum"))]
# {
use persist_collections::{Json, Persistence::*, RecordStore, StoreOptions};
let root = tempfile::tempdir()?;
let mut db = RecordStore::<Json>::create_managed(root.path(), StoreOptions::new(Snapshot))?;
let id = db.insert("first".into())?;
db.migrate(Wal)?;
db.delete(id)?;
db.migrate(CowBTree)?;
assert_eq!(db.insert("second".into())?, 2);
db.migrate(Snapshot)?;
drop(db);
let db = RecordStore::<Json>::open_managed(root.path())?;
assert_eq!(db.options().persistence, Snapshot);
# }
# Ok::<(), std::io::Error>(())
```

既存ストアは一度だけ `db.into_managed(empty_directory)?` で取り込みます。
元データは独立したコピーとして残ります。以後は管理ディレクトリを使い、
内部ファイルに直接アクセスしないでください。再オープン時には同じコーデックを指定します。
保存方式は自動判定し、検索などの設定は既定値に戻ります。

移行中は排他ロックの下で書き込みを止め、新旧両方の保存領域を使用します。
全行と次のIDをコピーし、移行先を読み直して一致を確認してから同期し、
チェックサム付きの保存先情報を原子的に置き換えます。WALは専用のチェックポイントから開始します。
WALを離れる際は WalDelta を Rebuild に切り替えます。
`SaveOutcomeUnknown` の場合はいったんストアを閉じて再オープンしてください。
復旧時は保存先情報のディレクトリを同期した後で、使用しないデータを回収します。
[移行プロトコルの証明](verification/lean/MigrationCTL.lean)

[Rustから抽出した処理の証明](verification/lean/MigrationBridge.lean)では、
移行の制御と、ID順の全行・次のIDの照合を検証しています。各入出力操作が
規定の契約を満たすとき、処理の各段階がCTLのディスクモデルに対応します。
[ファイル操作の証明](verification/lean/FileSystem.lean)では、Rustから抽出した
アダプターの操作順も検証します。切り替えファイルの名前変更前は移行元、
名前変更から親ディレクトリの同期完了までは移行元か移行先、同期後は
旧ファイルの削除中でも移行先から復旧します。名前変更の原子性と同期成功時の
永続性はOSとファイルシステムに仮定しています。

[バイト書き込みの証明](verification/lean/ByteWrite.lean)では、Rustから抽出した
ループが短い書き込みの後に残りだけを送り、割り込み時には同じ部分を再試行する
ことを検証します。0バイト書き込みやI/Oエラーが起きると公開を中止します。
同期前の一時ファイルに破損したバイト列が残っても、名前変更前は移行元から
復旧します。有限の書き込み履歴を対象とし、切り替え情報の符号化の正しさを仮定します。

[3方式の書き込み証明](verification/lean/StrategyWrites.lean)では、同じループを
通常の更新にも適用します。全体スナップショットでは書き込み失敗時に公開名が
変わらず、WALでは末尾の未完フレームを読み飛ばします。COWでは追記先や
再利用領域が保護対象と重ならない限り、途中まで書いたページは復旧に影響しません。
正常な旧版と各方式の永続化契約が前提です。従来のWALには末尾欠損の証明が適用されます。

#### Unixでのセクター障害対策

[セクター復旧の証明](verification/lean/SectorRecovery.lean)では、未同期の4 KiB区画が
順不同で永続化される場合、ゼロ埋めされる場合、任意の内容に壊れる場合を扱います。
全体スナップショットは一時ファイルを同期してから名前を切り替えます。
WALの追記とCOWの通常更新では、旧ファイル長と既存データにまたがる区画を
チェックサム付きの複数のコピーとして `*.sector-undo` ディレクトリに退避します。再起動時はロック下で
修復してからログやページを読みます。復旧には書き込み権限が必要な場合があります。

退避ファイルは手で削除せず、元のファイルと同じ場所に保持してください。
退避情報は元のinodeに結び付いています。バックアップ、移設、旧版への切り戻しの前に
現行版で開いて復旧を完了してください。更新ごとに同期回数が増え、COWでは
空き領域ごとに最大2区画と末尾区画を重複を除いて保存します。

同期成功時の永続性、名前変更の原子性、過半数の退避コピーの健全性を仮定します。
破損範囲は書き込みが触れるファイル先頭基準の4096バイト区画までです。
無関係な確定済み区画の経年破損は対象外です。Unix以外は従来の書き込み経路です。
退避情報がない状態で完全長のWALフレームが壊れていればエラーになります。

#### ストア全体と独立したメタデータの冗長化

Unixで `json` と `checksum` を有効にし、専用の空ディレクトリを用意します。
通常の `RecordStore` の書き込み方法は変わりません。

```rust
use persist_collections::{Json, Persistence, ReplicatedBytes, ReplicatedStore,
    Replication, ReplicationUnit, StoreOptions};

let mut db = ReplicatedStore::<Json>::create_with_unit(
    "db", StoreOptions::new(Persistence::Wal), Replication::Majority3,
    ReplicationUnit::Page)?;
db.insert("first".into())?;
db.set_unit(ReplicationUnit::Log)?;
db.migrate(Persistence::CowBTree)?;
drop(db);
let mut db = ReplicatedStore::<Json>::open("db")?;
db.repair()?; // 過半数が一致する内容を新しい世代として再公開

let names = ReplicatedBytes::create("metadata", Replication::Majority5, b"schema-v1")?;
assert_eq!(names.read()?, b"schema-v1");
```

`view()` で既存の検索APIを読み取り専用で使えます。更新・チェックポイント・方式移行の
たびに、切り替え情報と本体の物理ファイルを一つにまとめて公開します。独立した
メタデータは別に確定され、二つのディレクトリをまたぐ取引は行いません。
再オープン時の検索設定は管理ストアと同じく既定値です。

[共通の冗長化証明](verification/lean/Replication.lean)では、最新の公開世代で
3個中2個または5個中3個の完全一致を求めます。消失したコピーも母数に含めます。
過半数が一致しなければ、古い世代が読めても復旧を停止します。更新エラー後は
セッションを閉じて開き直してください。修復にも過半数の一致が必要です。

世代名と親ディレクトリの健全性が前提です。全コピーが同じファイルシステム上にあり、
装置全体の消失は対象外です。既定の全体複製ではWALの追記でも全体を複製します。読み込み時や修復時には
複数の完全なコピーがメモリに載ります。プロセスの異常停止で作業ディレクトリや
古い世代が残る場合があります。

#### 複製単位を選ぶ

`ReplicatedStore` と `ReplicatedBytes` の両方で、コピー数とは独立に
`ReplicationUnit` を指定できます。`create` は従来形式の `Whole` を使います。
`set_unit` は現在の内容を新しい世代に書き出します。再オープン時には自動判別します。

| 方式 | 復元方法 |
| --- | --- |
| `Whole` | 完全なコピーを読み出す |
| `Page` | 保存イメージを先頭から4096バイトずつに分け、順番に連結する |
| `Log` | 基準版から各更新のバイト列の変更を順に再生する。32件の次の更新で基準版を作り直す |
| `Differential` | 基準版と最新の一つの差分から復元する |

ページは保存イメージ上の区画です。ログは複製用の変更履歴で、保存先のWALとは独立です。
差分とログの各変更は共通の先頭と末尾を残し、その間を置換します。離れた場所が変わると
置換範囲が広くなります。`repair()` は全コピーを新しく作り直し、基準版も更新します。

[復元の証明](verification/lean/ReplicationUnits.lean)では、構成表と各部品について
それぞれ過半数の一致を要求します。変更のない部品は同じコピー番号で内容を照合し、
ハードリンクを使える場合は再利用します。復元に旧世代のディレクトリは不要です。
書き込み量を減らせる一方で、更新時にも全体の読み込みと比較が必要です。

#### 複製単位の自動選択

`ReplicatedStore` と `ReplicatedBytes` のどちらでもセッションごとに有効化できます。
再起動すると最後に公開した方式が復元されます。自動選択を続ける場合は再度有効化します。
手動の `set_unit` が成功すると自動選択は解除されます。

```rust
use persist_collections::ReplicationTuning;
use std::time::Duration;

db.enable_adaptive(ReplicationTuning {
    horizon: Duration::from_secs(2),
    recovery_weight: 2,
    reserve_bytes: 1024 * 1024,
    staging_limit: None,
});
db.insert("next".into())?;
let plan = db.replication_plan().unwrap();
println!("{:?} {:?}", plan.selected, plan.candidates);
```

更新間隔を平滑化し、予測期間内の更新回数を1〜32回の範囲で見積もります。
変更範囲、変更ページ数、ログの深さ、基準版との差分を測り、切り替え時の書き直し、
後続の書き込み、同期、復旧の推定コストを比較します。スコアは比較用の値です。
現在の方式が容量条件を満たしていれば、同じ候補が2回続けて選ばれてから切り替えます。

容量内の候補について、`書き込み費用 + 4096 × 同期回数 + recovery_weight × 復旧費用`
を最小化します。計算は `u64` の上限で飽和します。同額なら現行方式を優先し、
次に全体・ページ・ログ・差分の順で選びます。初回の切り替えは保留されるため、
公開する方式の費用が一時的に最小値を上回る場合があります。
[Leanによる証明](verification/lean/ReplicaCost.lean)

[統合証明](verification/lean/ReplicaPipeline.lean)では、変更量の集計・更新予測・
容量判定・戦略選択・公開をCTLの復旧条件につないでいます。公開エラー時は
制御器の状態を維持します。ディスクに残った世代は再度開いて確認します。

[スライスの証明](verification/lean/ReplicaSlices.lean)は、前後からの比較と旧版・新版それぞれの4,096バイト単位の分割を扱います。変更ページ数は新版に存在するページだけを数えます。

[アダプターの証明](verification/lean/ReplicaIO.lean)では、バイト比較と変更範囲を
3コピー・5コピーの公開手順に接続しています。名前変更後に親ディレクトリの
同期が失敗すると結果は不明です。同期成功後に旧版の削除が失敗しても新版は確定済みです。

欠損したコピーも分母に含めます。復旧には対象ごとに3個中2個、または5個中3個の
バイト列が一致する必要があります。[多数決の証明](verification/lean/ReplicaVote.lean)は
Rustのバイト比較と二重ループを扱います。過半数がそろわない場合は読み取りを拒否します。

[再起動の証明](verification/lean/ReplicaNamespace.lean)では、古いディレクトリが残り列挙順が変わっても、公開履歴から最新世代を導けることを示しています。

再起動時に古い世代番号の重複があれば、ディレクトリの列挙順にかかわらず拒否します。
[復旧処理の証明](verification/lean/ReplicaStorage.lean)は、検証済みのログの適用、
各コピーの部分書き込み、最新世代の選択を扱います。複製先は専用ディレクトリにしてください。

空き容量から確保したい余裕を引き、指定があれば作業領域の上限も適用します。
これは見積もりで、実際の空き容量の予約は行いません。全候補が予算を超えた場合は
`StorageFull` で公開を中止します。管理ストアは更新エラー後に開き直してください。
公開が成功した場合だけ選択結果を記録します。計画のために旧版全体の追加読み取りが
発生します。明示的な修復や手動の方式変更はこの自動選択の対象外です。

#### 退避コピーの数を選ぶ

Unixで `json` と `checksum` を有効にし、ストアを閉じた状態でWALまたはCOWの
実データディレクトリを指定します。設定はその場所での次回以降の更新に適用されます。
移行で新しく作った保存先は既定の `Majority3` で始まります。

```rust
use persist_collections::UndoStrategy;
UndoStrategy::Majority5.configure("my-wal-store")?;
```

`Majority3` は3個中2個、`Majority5` は5個中3個のバイト列の一致を必須とします。
全コピーを同期してからまとめて公開し、復旧時は作成時の個数で判定します。
多数決の後にチェックサムと対象ファイルを検証します。過半数が一致しなければ
本体を書き換えずにエラーを返します。旧形式の単一ファイルも引き続き読み込めますが、
冗長性はありません。全体スナップショットは一時ファイル方式のままです。

[証明](verification/lean/UndoReplicas.lean)では、使用中のディレクトリとコピー数を
示す情報が残ることを仮定します。コピーは同じファイルシステム上に置かれます。
ディレクトリ全体の消失、装置の故障、過半数が同じ誤った内容になる場合は保証対象外です。
コピー数を増やすと必要な容量と同期回数も増えます。

#### 更新と復旧を何度も繰り返す場合

[Leanの帰納証明](verification/lean/RepeatedRecoveryCTL.lean)では、各方式で更新・確定・
クラッシュ・復旧を何度繰り返しても、最後に確定した版を下回らないことを示しています。
現在見えている版と最後の確定版を別々に追跡し、復旧しただけでは未確定の更新を
確定扱いにしません。版番号が同じ場合は内容の一致も要求します。

どのクラッシュ地点にも復旧できる遷移があり、許される復旧結果はすべて確定版以降の
完全な一版です。無限に続く実行の各時点でも成立します。ただし再クラッシュが続く
経路で必ず復旧が完了するという保証は含みません。

#### 3方式に共通のCTL復旧条件

`RecoveryGraph` は各段階に実行中・クラッシュ・復旧済みの状態を作ります。
復旧しうる結果をすべて列挙し、参照履歴の「最後の確定版から公開可能な最新版まで」を
両端を含む添字の組で指定します。次のIDも含めて一版全体を比較します。
独自の判定には `from_cuts` を使い、読み取り失敗も不正な結果として渡します。
復旧候補が空なら復旧可能性を満たさず、候補が一つでも不正なら安全性を満たしません。

例はスナップショットの非公開書き込み、置き換えの結果不明、ディレクトリ同期の順です。
WALでは末尾の欠損やチェックポイント公開前後の再生を、COWでは複数の未確定ルートを扱います。
実ファイルの検査は `cargo test --test recovery_ctl` と
`cargo test --lib restart_at_each_barrier` で実行できます。[Lean証明](verification/lean/RecoveryCTL.lean)

```rust
use persist_collections::logical::typed::modal::recovery::RecoveryGraph;
let versions = [(2, "a"), (3, "ab")];
let cuts = [vec![versions[0]], versions.to_vec(), vec![versions[1]]];
let graph = RecoveryGraph::from_versions(&cuts, &versions, &[(0,0), (0,1), (1,1)]).unwrap();
assert!(graph.verified());
```

#### CTLによるCOW B+木の障害復旧の検証

`cargo run --example cow_recovery_ctl` で、1回の更新の各段階を検証できます。
開始時点では確定版と任意個の未確定版が復旧候補です。割り当て、書き込み途中、
書き込み完了、ページ同期までは候補が変わりません。ルートの置き換えで新版を
候補に加え、ディレクトリ同期で新版を確定して旧候補を外します。

`AG((crashed → EX recovered) ∧ (recovered → complete ∧ recent))`

復旧を1遷移として表します。どのクラッシュ地点からも復旧する道があり、復旧した
結果は必ず最後の確定版以降の完全な一版です。再クラッシュが無限に続く場合の
復旧完了は保証しません。早すぎる公開、確定後の巻き戻り、復旧不能も反例として検査します。
`cargo test --lib restart_at_each_barrier` は実際に子プロセスを停止し、読み戻した
レコードと次のIDを使って同じCTL式を検査します。[Lean証明](verification/lean/CowCTL.lean)

#### 計算木論理（CTL）

`Model::ctl` は入れ子の式を内側から評価し、条件を満たす開始状態の集合を返します。
状態の条件には `Atom`、`And`、`Or`、`Not` を使えます。E はある経路、A はすべての経路を表します。
Until はいつか Q が成立し、それより前の全状態で P が成立することを要求します。
経路には行き止まり（dead）で終わる有限の極大経路も含めます。
EX と AX は実際の辺だけを調べるため、行き止まりでは EX は偽、AX は真です。
下の例では 0 から 2 への分岐が AU の反例になり、同時に EG を満たす経路になります。
全状態に遷移先がある場合、enabled は全状態の集合です。
個々の実行計画は `eu`、`au`、`eg`、`reachable`、`live`、`safe` から取得できます。

| CTL | μ-calculus |
| --- | --- |
| EX P / AX P | ◇P / □P |
| EF P / AF P | μX. P ∪ ◇X / μX. P ∪ (enabled ∩ □X) |
| EG P / AG P | νX. P ∩ (dead ∪ ◇X) / νX. P ∩ □X |
| E[P U Q] | μX. Q ∪ (P ∩ ◇X) |
| A[P U Q] | μX. Q ∪ (P ∩ enabled ∩ □X) |

```rust
use persist_collections::logical::typed::modal::{Model, ctl::Formula::*};
let m = Model::new([0u8,1,2].into(), [(0,1),(0,2),(1,1)]).unwrap();
let p = || Box::new(Atom([1].into()));
let guard = || Box::new(Atom([0].into()));
assert_eq!(m.ctl(&AG(Box::new(EF(p())))).unwrap(), [1].into());
assert_eq!(m.ctl(&EU(guard(),p())).unwrap(), [0,1].into());
assert_eq!(m.ctl(&AU(guard(),p())).unwrap(), [1].into());
assert_eq!(m.ctl(&EG(Box::new(Atom([0,2].into())))).unwrap(), [0,2].into());
```

#### 様相μ計算

有限の状態集合の外にある辺の端点や命題の要素はエラーになります。
各クエリは式を満たす開始状態を返します。`diamond()`（◇、ある遷移先）と
`box_all()`（□、すべての遷移先）を Rule の演算や μ・ν と合成できます。
遷移先がない状態では □ は真、◇ は偽です。

| クエリ | 式 | 意味 |
| --- | --- | --- |
| reachable | μX. P ∪ ◇X | 現在を含めて P に到達できる |
| safe | νX. P ∩ □X | 到達可能な全状態で P が成り立つ |
| live | μX. P ∪ (◇true ∩ □X) | 行き止まりで終わる経路も含め、すべての極大経路でいつか P を訪れる |
| fair | νZ. μY. (P ∩ ◇Z) ∪ ◇Y | P を無限回訪れる無限経路が存在する（Büchi 条件） |

例では 0 から 1 でループする経路が公平性を満たします。一方、3 で終わる分岐があるため
0 は活性を満たしません。差分反復は到達可能性だけに適用し、ν の2式では双対評価も選べます。
公平性では外側の反復ごとに内側の μ を再計算します。

```rust
use persist_collections::logical::typed::{modal::Model, nu};
let m = Model::new((0u8..4).collect(), [(0,1), (1,1), (0,2), (2,3)]).unwrap();
assert_eq!(m.diamond().apply(&[1].into()), [0,1].into());
assert_eq!(m.box_all().apply(&[1].into()), [1,3].into());
assert_eq!(m.reachable([1].into()).unwrap().execute(), vec![0,1]);
assert_eq!(m.safe([0,1,2].into()).unwrap().execute(), vec![1]);
assert_eq!(m.live([1].into()).unwrap().execute(), vec![1]);
let body = m.diamond().restrict(|&x| x == 1).least(m.states().clone(), m.diamond());
let q = nu(m.states().clone(), body);
assert_eq!(q.execute(), vec![0,1]);
assert_eq!(q.execute(), m.fair([1].into()).unwrap().execute());
```

#### 最大固定点 ν

`nu(U, F)` は有限な全体集合Uから始め、`X = U ∩ F(X)` になるまで要素を取り除きます。
要素が減る反復は最大 |U| 回です。E-Graphには直接評価と、双対関数
`F*(X) = U ∖ F(U ∖ X)` を空の初期集合からμで評価して補集合を取る `DualNu` があります。
既定コストでは直接評価を優先します。結果はいずれも昇順で重複がありません。

Rule内の `.least(U, body)` は直前の結果とUの共通部分を初期集合に、
`.greatest(U, body)` は同じ共通部分を上限集合にします。入れ子の固定点と
`.dual(U)` には差分評価を適用しません。関数は純粋かつ全域で、等しい入力を同じように扱います。

最初の例は循環に到達できる頂点、次の例は1本以上の辺で自分に戻れる頂点を求めます。
後者は頂点の組を列挙するため、必要な領域は頂点数の2乗に比例します。最後は頂点2を除外し、
すべての遷移先が集合内に残る最大の安全集合を求めます。Uには全辺の端点を含めてください。
遷移先のない安全な頂点も残ります。

```rust
use std::collections::BTreeSet;
use persist_collections::logical::typed::{nu, recursion::variable};
let u: BTreeSet<u8> = (0..4).collect();
let edges = [(0, 1), (1, 2), (2, 1)]; // 0 → 1 ⇄ 2, isolated 3
let pred = || variable::<u8>().expand(|v| {
    edges.iter().filter(|&&(_, y)| y == v).map(|&(x, _)| x).collect()
});
assert_eq!(nu(u.clone(), pred()).execute(), vec![0, 1, 2]);

let pairs = u.iter().flat_map(|&x| u.iter().map(move |&y| (x,y))).collect();
let step = |(start, v)| edges.iter()
    .filter(|&&(x, _)| x == v).map(|&(_, y)| (start, y)).collect();
let paths = variable::<u8>().expand(|x| step((x,x)))
    .least(pairs, variable::<(u8,u8)>().expand(step));
let cyclic = nu(u.clone(), paths.restrict(|(x,y)| x == y).map(|(x,_)| x));
assert_eq!(cyclic.execute(), vec![1, 2]);

let invariant = nu(u.clone(), pred().dual(u).restrict(|&x| x != 2));
assert_eq!(invariant.execute(), vec![3]);
```

#### 最小固定点 μ

`typed::mu(U, S, rule)` は有限集合上で `X = S ∪ (U ∩ rule(X))` の最小解を計算します。
初期集合SがUの外に要素を持つ場合はエラーです。途中の型は変更でき、反復に戻すときだけ
Uに制限します。要素が増える反復は最大 |U| − |S| 回です。結果は昇順で重複がなく、
通常の型付き計画として後続の集計などに渡せます。

`variable`、`then`、`map`、`restrict`、`expand`、`union` を合成した式では、新しく得た
要素だけを使う差分評価も候補になります。`join` は同じ再帰変数を使う2式の組から
Optionを返す関数で結合します。既存の行と新しい行の組を取りこぼさないよう全体評価を使います。
E-Graphでは各μを1演算として扱います。関数は停止し、純粋で、等しい入力を同じように
扱う必要があります。再帰内の否定や集計は対象外です。到達可能性検索は隣接索引を使った
展開とμで計算し、抽象解析の反復上限はμの評価に適用しません。

```rust
use persist_collections::{Auto, egraph::Limits,
    logical::typed::{mu, recursion::variable, graph::Action}};
let successor = variable::<u8>().restrict(|x| *x < 10).map(|x| x + 1);
let even = successor.then(variable::<u8>().map(|x| x + 1));
let q = mu((0..=6).collect(), [0].into(), even).unwrap();
let graph = Auto.saturate_typed(&q, 7, Limits::default()).unwrap();
assert!(graph.rules().any(|a| a == Action::DeltaMu));
graph.visit(|e| assert_eq!(e.execute(), vec![0, 2, 4, 6]));
```

#### 固定点計算と再帰的な到達可能性検索

`Catalog::reachable(集合番号, 始点列, 終点列, 開始値, 設定)` は有限の辺集合で反射推移閉包を
計算します。訪問済みの頂点を記録して循環を処理し、開始値を含めて各頂点を昇順に1回ずつ返します。
計画時には辺を走査し、1頂点が取り得る値域を推論します。結果全体に移すのは値域のみです。
推論の反復回数は実際の探索を制限しません。

`fixed::solve` は同じスキーマ上の縮約済み初期状態と、純粋・全域・健全な抽象変換を受け取ります。
最初は合流を繰り返し、既定では2回後から拡大する区間を未知に広げます（Widening）。
初期状態と次の変換結果を含むことを確認し、両者の合流との交差で精度を戻す際にも
この2条件を再検査します（Narrowing）。最小固定点より広い結果になることがあります。
既定の上限は上昇64回、精度回復4回です。上限までに確認できない場合や拡大が安全でない場合は
`fallback` を立てて未知の状態を返します。独自の変換結果を実行計画に注入することはできません。

```rust
use persist_collections::{Auto, egraph::Limits,
    logical::typed::attributes::{Catalog, fixed::Policy}};
let edges = [vec![1, 2], vec![2, 3], vec![3, 1], vec![2, 2]];
let c = Catalog::new(vec![(2, &edges)], []).unwrap();
let (flow, report) = c.reachable(0, 0, 1, 1,
    Policy { delay: 0, ..Policy::default() }).unwrap();
assert!(!report.fallback);
assert_eq!(flow.inferred().bounds(0).unwrap(), Some(&(1, 3)));
let q = flow.restrict_range(0, 1, 3).unwrap().distinct().plan();
let g = Auto.saturate_typed(&q, 3, Limits::default()).unwrap();
g.visit(|p| assert_eq!(p.execute(), vec![vec![1], vec![2], vec![3]]));
```

#### 6領域の縮約直積

同じ論理スキーマ上で `attributes::domain::Lattice` の `meet`、`join`、`refines` を使えます。
meetは可能性の共通部分を取り、保証を合わせます。joinは件数の和集合、値域を両方とも含む
最小の区間、両方で保証される事実を取ります。一意キー・関数従属性・順序付き列の包含・
属性依存性の証拠は集合の逆包含順です。参照列の組は十分条件なので、異なる証拠から
参照列の共通部分だけで計算できるとは推論しません。

`Product::reduce` は包含による値域伝播を変化がなくなるまで繰り返し、属性依存性を
関数従属性に変換します。定数列の閉包がキーを含めば最大1行となり、空のキーが成立します。
空の値域なら0行しか許されず、非空の件数制約と矛盾するとBOTTOMです。
有限の規則で導ける範囲を扱います。論理IDは `Inferred::logical_columns` で確認し、
`inferred().reduced()` は同じ論理ID体系の中だけで合成します。手動で構築した直積は
仮定を表し、Flowへ注入できません。集合間の包含はカタログで管理し、Flow内の等値条件は
双方向の包含として扱います。

```rust
use persist_collections::logical::typed::attributes::{
    analysis::Cardinality, domain::{Inclusion, Interval, Lattice, Product, Reads},
};
let mut a = Product::<i32>::top();
a.inclusions.0.insert(Inclusion(vec![(0, 1)]));
a.ranges.constrain(1, Interval::closed(7, 7));
let mut b = Product::top();
b.supports.0.insert(Reads { inputs: [0].into(), output: 2 });
b.keys.0.insert([2].into());
let result = a.reduce().meet(&b.reduce());
assert_eq!(result.facts().card, Cardinality::AT_MOST_ONE);
```

#### 抽象解釈

Flowと同じ変換関数を、行データやコールバックを評価せずに実行できます。列数だけが
分かる初期状態か、同じカタログのクエリから複製した性質を与えます。`then` で直列に、
`pair` で左右の入力を別々に解析します。下の例では右の結合キーが7に限定されるので、
その列でグループ化した結果は0件または1件です。

件数の抽象領域は「0件・1件・複数件」のべき集合です。`refines` は包含関係、
`meet` は共通部分、`join` は和集合です。EMPTYは0行の結果、BOTTOMは実現可能な
結果がない状態です。キー・従属性・出典・値域と組み合わせ、キーが定数なら最大1行、
最大1行なら任意の射影が一意と推論します。全体の精度順序はLeanで意味論的に定義し、
Rustでは各領域と直積の束演算を公開しています。同じスキーマ内の反復には `fixed::solve` を使います。

```rust
use persist_collections::logical::typed::attributes::{
    Inferred, column, analysis::{self as ai, Cardinality, Transfer},
};
let infer = ai::range(1, 7, 7)
    .then(ai::map(&[column(1), column(0)]))
    .pair(ai::identity())
    .then(ai::join(&[0], &[0]))
    .then(ai::group_by(&[2]));
let facts = infer.run((Inferred::unknown(2), Inferred::unknown(1))).unwrap();
assert_eq!(facts.bounds(0).unwrap(), Some(&(7, 7)));
assert_eq!(facts.cardinality(), Cardinality::AT_MOST_ONE);
```

#### 中間集合への制約伝播

`Catalog::query` から演算を連結し、最後に `plan()` を呼びます。各段階で
`inferred()` から値域、従属性（`determines`）、一意性、空と判明しているかを確認できます。
射影で列が移動しても属性を追跡し、自己結合では左右を区別します。通常の条件は元の制約を
維持し、明示的な範囲条件では値域を狭めます。計算列は入力から出力への従属性を持ちます。
内部等値結合の除去は左側だけを使う直後のmap、包含関係、同じカタログの一意な右側の
元集合が条件です。group_byはキー順に各非空グループのキーと集計値を返し、全体のfoldは
空入力でも初期値を1行返します。下の例では複合キーの片側が定数になり、残る列が一意になります。

推論は安全に分かる範囲に限定します。純粋な全域関数と安定した正しいOrd実装が前提です。
中間行はメモリに保持します。件数の見積もりは制約の根拠に使いません。

```rust
use persist_collections::{Auto, egraph::Limits,
    logical::typed::attributes::{Catalog, Columns, Constraint::Unique, column}};
let rows = [vec![1, 7, 10], vec![1, 8, 20], vec![2, 7, 30]];
let c = Catalog::new(vec![(3, &rows)], [Unique(Columns(0, vec![0,1]))]).unwrap();
let selected = c.query(0).unwrap().restrict_range(1, 7, 7).unwrap()
    .map(vec![column(0), column(2)]).unwrap();
assert!(selected.inferred().is_unique(&[0]).unwrap());
let q = selected.group_by(&[0], 0, |sum, r| sum + r[1]).unwrap()
    .distinct().fold(0, |sum, r| sum + r[1]).distinct().plan();
let g = Auto.saturate_typed(&q, 3, Limits::default()).unwrap();
g.visit(|p| assert_eq!(p.execute(), vec![vec![40]]));
```

#### 制約の推論

`Catalog` は借用した各集合に0から番号を付け、宣言された制約を実データで検証します。
`Columns(集合番号, 列番号の列)` は順序を保持します。包含関係は中間の射影が一致する場合に
連鎖します。別々の列の包含から列の組の包含は導きません。閉区間は包含先から包含元へ伝え、
変化がなくなるまで共通部分を取ります。下の例では列1が定数なので、列0だけで一意キーの
列2が決まります。

射影とグループ化には `table`、包含推論を使う結合には `Catalog::join_project` を使います。
範囲条件は全件一致なら省略、交わりがなければ空結果に置換でき、部分一致では残ります。
構築時の検証走査は候補コストに含みません。更新後は再構築してください。

```rust
use persist_collections::{Auto, egraph::Limits, logical::typed::{
    attributes::{Catalog, Columns, Constraint::*}, graph::Action,
}};
let rows = [vec![10, 7, 101], vec![20, 7, 102]];
let regions = [vec![7]];
let c = Catalog::new(vec![(3, &rows), (1, &regions)], [
    Included(Columns(0, vec![1]), Columns(1, vec![0])),
    Range { table: 1, column: 0, low: 7, high: 7 },
    Functional { table: 0, from: vec![0, 1], to: vec![2] },
    Unique(Columns(0, vec![2])),
]).unwrap();
assert!(c.table(0).unwrap().is_unique(&[0]).unwrap());
let q = c.restrict_range(0, 1, 6, 8).unwrap();
let g = Auto.saturate_typed(&q, 2, Limits::default()).unwrap();
assert!(g.rules().any(|a| a == Action::SkipRange));
g.visit(|p| assert_eq!(p.execute(), rows));
```

#### 関数従属性

`CheckedRows::with_fd(X,Y)` は借用した集合でXが等しい行のYが等しいことを検証します。
同じ行が複数あっても成立するため、出現の一意性は `with_key` で別途検証します。
従属性を繰り返し適用した閉包がキーを含むと、列の直接射影ではDistinctを省けます。
GroupByはキー順に並べて各行を1件のグループに包む処理で代替できます。

射影付きの内部等値結合 `join_project` は、右キーの一意性に加えて全左キーの参照先が
存在し、出力式の依存集合が左側だけに収まる場合にJoinを省きます。
構築時の検証は入力を走査し、候補のコストには含みません。更新後は再検証してください。
安定した正しいOrd実装と純粋な全域関数が前提です。対象は下記の検証付き演算で、
任意の結合クロージャから等値条件を推定することはありません。

```rust
use persist_collections::{Auto, egraph::Limits, logical::typed::{
    attributes::{CheckedRows, column}, graph::Action,
}};
let departments = [vec![20, 2], vec![10, 1]];
let employees = [vec![10], vec![20], vec![10]];
let d = CheckedRows::new(2, &departments).unwrap()
    .with_fd(&[0], &[1]).unwrap().with_key(&[1]).unwrap();
let e = CheckedRows::new(1, &employees).unwrap();
assert!(d.is_unique(&[0]).unwrap());
let distinct = d.project(&[0]).unwrap().distinct();
let groups = d.group_by(&[0]).unwrap();
let joined = e.join_project(&d, &[0], &[0], vec![column(0)]).unwrap();
let g = Auto.saturate_typed(&joined, 3, Limits::default()).unwrap();
assert!(g.rules().any(|a| a == Action::SkipJoin));
g.visit(|p| assert_eq!(p.execute(), employees));
```

#### 属性の有限集合による依存関係

同じ型の列を持つ `Vec<T>` 行では `plan()` の前に `typed::attributes` を使えます。
従来のタプルAPIも利用できます。列番号は各入力の先頭を0とします。依存集合は
参照し得る列の上限です。定数は空集合、zipは和集合、合成では参照先の列ごとに
定義式の依存集合を代入します。下の例では {0} → {1,2} → 右入力の {0,1} と伝播します。
`PushThrough(d)` はmap・restrict・内部結合を計d段越える候補です。左右両方に依存する場合は
その結合で止まり、空集合なら左へ進みます。除外される行でも関数は全域かつ純粋である必要があります。
射影を再計算する場合があります。既定のCPU見積もりは同点で、メモリは絞り込み前の行を
保持する段数が少ない候補を優先します。独自の評価には `extract_with` が使えます。

```rust
use persist_collections::{Auto, egraph::Limits,
    logical::typed::attributes::{Relation, column, constant}};
let a = [vec![1u32], vec![2]];
let b = [vec![3, 4], vec![0, 1]];
let sum = column::<u32>(1).zip(column(2)).map(|(x,y)| x.saturating_add(y));
assert_eq!(sum.dependencies(), &[1,2].into());
let q = Relation::rows(1, &a).unwrap()
    .join(Relation::rows(2, &b).unwrap(), constant(true)).unwrap()
    .map(vec![sum]).unwrap()
    .restrict(column(0).map(|x| x > 5)).unwrap().plan();
let graph = Auto.saturate_typed(&q, 2, Limits::default()).unwrap();
assert_eq!(graph.visit(|e| assert_eq!(e.execute(), vec![vec![7],vec![7]])), 3);
```

件数は各段階の推定値、条件の除外件数は1000行当たりです。メモリは1枠8バイトで概算し、
ディスクI/Oはゼロとします。式全体のコストは `extract_with` で変更できます。
関数は副作用がなく、入力ごとに結果が一意に定まり、すべての対象入力で正常に終了する必要があります。

```rust
use persist_collections::{Auto, Constraints, Objective, egraph::Limits,
    logical::typed::{graph::Action, laws::{Identity, domain}}};
let q = domain::<u8>().map_with(Identity).sort().distinct().covers_domain();
let graph = Auto.saturate_typed(&q, 256, Limits::default()).unwrap();
assert!(graph.rules().any(|r| r == Action::SkipSort));
let plan = graph.extract(Objective::Cpu, Constraints::default()).unwrap();
assert_eq!(plan.expression.actions(), [Action::KnownCoverage]);
assert_eq!(plan.expression.execute(), q.execute());
```

### 論理クエリ計画

```rust
use persist_collections::{Auto, logical::{
    Aggregate::Sum, Column, Compare::Gt, LogicalPlan, PlanError,
}};

let orders = LogicalPlan::source(2, [vec![1, 2], vec![2, 0], vec![1, 3]])?;
let products = LogicalPlan::source(2, [vec![1, 10], vec![2, 20]])?;
let query = orders.join(products, 0, 0)?
    .map([Column::new(3), Column::new(1).affine(2, 0)])?
    .restrict(1, Gt, 0)?
    .group_by(0)?
    .fold(Sum(1))?;

let plan = Auto.optimize(&query);
let (rows, decisions) = plan.execute_with_trace();
assert_eq!(rows, vec![vec![10, 10]]);
assert_eq!(rows, query.execute());
assert_eq!(decisions.len(), 1);
# Ok::<(), PlanError>(())
```

符号付き64ビット整数の行から式を組み立てます。入力は固定し、空でも列数を指定します。列番号は0始まりで、構築時に検証します。例の注文は商品IDと数量、商品は商品IDとカテゴリです。正の数量を2倍し、カテゴリ別に合計します。

元の式の `execute()` は指定された木をそのまま実行します。`Auto.optimize` は連続する列変換と条件をそれぞれまとめ、条件が参照する列を追って結合前まで移します。集計の境界は越えません。書き換えた式は `plan.logical()` で確認できます。実行時には絞り込み後のデータで二項結合の戦略を選びます。連続する等値結合の入力が3〜10表なら結合グラフを使い、それを超えるときは根で二項結合を使って各部分木を再帰的に最適化します。実行履歴から二項結合のコスト、または結合木と推定作業量を確認できます。

結合は左の行順を優先し、左右の列を連結します。`Column::new(i).affine(m,b)` は m×x+b を計算します。整数演算は64ビットで折り返します。全体の `Count` と `Sum(i)` は空入力でも0の1行を返します。グループ集計はキー昇順で［キー、集計値］を返し、空入力なら0行です。`group_by` 直後の `execute()` で各グループの行も取得できます。中間結果はメモリに保持します。[Leanの同値性証明](verification/lean/LogicalPlan.lean)も参照してください。

### 2つの集合の結合

`join(left, right, relation)` は任意の二項述語を使う内部結合です。左の各要素について条件を満たす右の要素を入力順に返します。条件に合う値が左にm回、右にn回現れると、その組はm × n回現れます。

```rust
use persist_collections::{All, Matching, fold, join, map, restrict};

let orders = [("tea", 2_u64), ("tea", 3), ("milk", 0)];
let prices = [("tea", 4_u64), ("milk", 5)];
let active = restrict(&orders, Matching(|_, order: &(&str, u64)| order.1 > 0));
let matches = join(active, restrict(&prices, All),
    |(_, order), (_, price)| order.0 == price.0);
let amounts = map(matches, |((_, order), (_, price))| order.1 * price.1);
assert_eq!(fold(amounts, 0, |a, x| a + x), 20);

assert_eq!(join([1, 1], [1, 1, 1], |a, b| a == b).count(), 6);
```

二重ループで左側を順に読み、最初の左要素を取り出した時点で有限の右側を一度だけ保持します。左側が空なら右側を読みません。左右の件数がL、Rのとき比較回数は O(L × R)、追加領域は O(R) です。条件判定前に候補を複製するため、大きなレコードには参照や `restrict` の借用結果を使ってください。[Leanで出力順・重複度・mapとfoldの合成を証明しています](verification/lean/Joining.lean)。

#### 結合戦略の選択

```rust
use persist_collections::{JoinStrategy, JoinTable};

let prices = JoinTable::new([("tea", 4), ("tea", 5)], |p| p.0).with_index();
let plan = prices.plan([("tea", 2), ("tea", 3)], |o| o.0, JoinStrategy::Auto).unwrap();
assert_eq!(plan.strategy(), JoinStrategy::NestedLoop);
let amounts: Vec<_> = plan.iter().map(|(o, p)| o.1 * p.1).collect();
assert_eq!(amounts, [8, 10, 12, 15]);
```

結合は左右の直積を入力順に並べ、関係を満たす組だけを残す操作です。任意の述語には `join_with` で `NestedLoop` または `Auto` を指定できます。等値結合では左右のキーを取り出す関数を渡し、戦略だけを交換できます。左の入力順と、各左要素に対応する右の入力順を保ちます。

等値結合の `Auto` は適用可能な方式の中から推定作業量が最小のものを選びます。

1. `Index` は `with_index` で右側の同じスナップショットから作ったメモリ上の BTreeMap を再利用します。
2. `Merge` は左右のキーがともに昇順（同値可）のときに使えます。隣接する全組を検査し、同じキーの区間を再利用します。
3. `Hash` は右側に一時ハッシュ表を作ります。Ord・Eq・Hash の整合性が必要です。
4. `NestedLoop` はすべての組を調べます。

使えない戦略を指定すると `UnsupportedJoin` を返します。等値結合では左右の入力とキーをメモリに保持し、`iter()` が参照の組を順次返します。Ord のみのキーには `plan_ordered` が使えます。[Leanでの同値性証明](verification/lean/JoinStrategy.lean)も参照してください。

#### 結合のコスト推定

`plan.costs()` で左右の実件数 L・R、推定一致件数 M、利用できる方式ごとのコストを確認できます。既定では各入力を最大128区間に分け、各区間の中央のキーに区間の件数を重みとして与えます。左右のキー別頻度を掛けて合計した値が M です。両側とも128件以下なら全件を数えます。大きな入力に周期性がある場合、推定に偏りが出ることがあります。右側のキーと同じ意味のテキストを集計したヒストグラムがあれば、頻度の推定に使えます。推定値がない場合は標本を使います。

同点時の優先順に、推定作業量は NestedLoop が L×R+M、Merge が L+R+M、Index が L×(1+ceil(log₂(max(1,R))))+2M、Hash が 2×(L+R)+1+2M です。全方式で出力の作業量を数え、索引とハッシュでは行位置からの間接参照も数えます。飽和演算を使い、共通の準備・標本抽出・既存索引の構築は含めません。実時間の最短は保証しません。手動指定では推定を省きます。性質だけを受け取る低水準の `choose_join` に直接 Auto を渡す場合は従来の優先順です。

古い統計で一致件数が0と推定されても、実際に一致する組はすべて返ります。

```rust
use persist_collections::{AssociateKey, Auto, Histogram, JoinTable, PersistentBPlusTree};

let mut source = PersistentBPlusTree::new();
source.associate_key(1_u64, "old").unwrap();
let stats = Histogram::analyze(&source);
let table = JoinTable::new(["x", "x", "a", "y", "x", "x"], |s| *s);
let plan = Auto.with_statistics(&stats).plan_join(&table, ["x", "y", "x", "x"], |s| *s);
assert_eq!(plan.costs().unwrap().matches, 0);
assert_eq!(plan.iter().count(), 13);
```

#### 複数の結合順序を選ぶ

キー型と行型がそれぞれ共通の JoinTable を2〜12個渡します。全入力で同じキーを使う等値内部結合が対象です。右に1表ずつ加える全順序の中から、二項結合の推定作業量の合計が最小のものを部分集合の動的計画法で選びます。比較する遷移数は O(n·2ⁿ) です。Merge は部分集合内の全入力が整列済みの場合に候補にします。計画作成・中間行の複製・最終整列はコストに含みません。

部分集合ごとに同じキーの推定頻度を掛け、全キーで合計します。標本にないキーの寄与は0です。テキストキーなら `Auto.with_statistics(&histograms).plan_joins(&inputs)` に同じ順の統計配列と入力配列を渡せます。推定値で行を除外することはありません。次の例では大きい2表を先に結ぶと5,000組になりますが、3表目を先に含めればこの中間結果を作らずに済みます。

`order()` で0始まりの表番号、`steps()` で各段階の推定と戦略を確認できます。実行時は中間結果をメモリに保持し、元の入力順に並べた行位置の組を辞書順に整列します。`positions()` は位置の組を、`execute()` は対応する行への参照を返します。同じ値の行も区別します。結果が大きいとメモリ消費も増えます。

```rust
use persist_collections::{Auto, JoinTable};

let inputs = [
    JoinTable::new(0..100, |i| i % 2),
    JoinTable::new(0..100, |i| i % 2),
    JoinTable::new([2], |i| *i),
];
let fixed = Auto.joins_in_order(&inputs, &[0, 1, 2]).unwrap();
let plan = Auto.plan_joins(&inputs).unwrap();
assert_eq!(fixed.steps()[0].costs.matches, 5000);
assert_eq!(plan.steps()[0].costs.matches, 0);
assert!(plan.estimated_work() < fixed.estimated_work());
assert!(plan.execute().is_empty());
```

#### 結合グラフと Bushy Tree

```rust
use persist_collections::{Auto, JoinGraph, JoinTree::Leaf};

let mut graph = JoinGraph::new([2, 3, 2, 2]).unwrap();
graph.connect(0, [7, 9], 1, [7, 9, 7]).unwrap();
graph.connect(1, ["tea", "tea", "milk"], 2, ["milk", "tea"]).unwrap();
graph.connect(2, [true, false], 3, [false, true]).unwrap();

let plan = Auto.plan_graph(&graph);
let bushy = Leaf(0).join(Leaf(1)).join(Leaf(2).join(Leaf(3)));
let fixed = Auto.graph_with_tree(&graph, bushy).unwrap();
assert_eq!(plan.positions(), fixed.positions());
assert_eq!(plan.positions(), vec![vec![0,0,1,0], vec![0,2,0,1], vec![1,1,1,0]]);
```

2〜10表の件数を宣言し、各辺に左右のキー列を元の行順で渡します。1本の辺の左右は同じ型にそろえ、辺ごとに異なる型を使えます。キー列は登録時に符号化します。`positions()` が返す0始まりの位置で元の行を読むときは、登録時と同じ版を使ってください。自己結合には同じ表を別々の入力として登録します。

各分岐で、左右をまたぐ**すべての辺**を1つの複合キーとして比較します。閉路や同じ2表間の複数条件も扱えます。辺のない分割は直積となり、結果が大きくなる場合があります。同じ値の行も元の位置で区別し、中間結果をメモリに保持して最後に入力宣言順の位置の組で辞書順に整列します。

`Auto.plan_graph` は部分集合の動的計画法で全二分割を比較します。分割の探索回数は O(3ⁿ) です。実件数の積に、キーの全件頻度から計算した各辺の一致率を掛けます。辺同士の相関が強いと独立性を仮定した推定に偏りが出ます。`steps()` は左右の子、親の順で各段階のコストを返します。グラフの中間結果では整列や再利用できる索引を仮定せず、キーのある分割は既存の NestedLoop と Hash を比較し、直積は NestedLoop を使います。`estimated_work()` は辞書作成・行の複製・最終整列を含みません。手動の木には各表をちょうど1回ずつ指定します。

### restrict・map・fold の合成

`map` は次の要素が必要になった時点で変換します。この例では2が2回現れ、どちらも合計に含まれます。後続の処理で元のアドレスを使う場合は、変換結果の組に含めます。

```rust
use persist_collections::{Matching, fold, map, restrict};

let xs = [2_u64, 3, 2, 4];
let even = restrict(&xs, Matching(|_, x: &u64| x % 2 == 0));
let squares = map(even, |(_, x)| x * x);
let total = fold(squares, 0, |acc, x| acc + x);
assert_eq!(total, 24);
```

変換と集計の間に中間配列は作りません。検索戦略自体がバッファを使う場合はあります。[Leanの証明](verification/lean/Mapping.lean)では、純粋な写像を合成できることと、条件判定を先に行う1回の左畳み込みにまとめても結果が一致することを示しています。u64 の加算でオーバーフローを検出するには、最後を `sum(squares)` に変更します。

### 左畳み込みとグループ別集計

`fold` は入力順に重複も含めて各要素を処理し、空入力では初期値を返します。`Grouped::fold_groups` はキーごとに初期値を作り、各グループ内の入力順を保ちます。

```rust
use persist_collections::{count, fold, group_by, max, min, sum, FoldOverflow};

let xs = [3_u64, 2, 3, 4, 1];
assert_eq!(fold(xs, 0, |a, x| a * 10 + x), 32341);
assert_eq!(count(xs), Ok(5));
assert_eq!(sum(xs), Ok(13));
assert_eq!(sum([u64::MAX, 1]), Err(FoldOverflow));
assert_eq!((min(xs), max(xs)), (Some(1), Some(4)));

let groups = group_by(xs, |x| x % 2);
let digits: Vec<_> = groups.fold_groups(|_| 0, |a, x| a * 10 + x).collect();
assert_eq!(digits, [(&0, 24), (&1, 331)]);
let totals: Vec<_> = groups.iter().map(|(_, vs)| sum(vs.iter().copied())).collect();
assert_eq!(totals, [Ok(6), Ok(7)]);
```

`count` と符号なし整数用の `sum` は、空なら `Ok(0)`、u64 の上限を超えると `Err(FoldOverflow)` を返します。どちらも有限の入力を最後まで消費します。`min` と `max` は空なら `None`、同順位なら最初の要素を返します。[Leanの証明](verification/lean/Folding.lean)では、各グループの集計がキーで絞ってから畳み込んだ結果と一致します。更新操作が可換なら、並べ替えても結果は変わりません。

### 頻度集計と上位K件の選択

`frequencies` は等しいキーをまとめて数えます。`top_k` は各組をスコア降順、同点ならキー昇順で選びます。同じ組が複数あれば重複を保ちます。どちらも順序を持つキーのイテレータで使えます。[Leanで全件整列の先頭K件と一致することを証明しています](verification/lean/Ranking.lean)。

```rust
use persist_collections::{frequencies, top_k};

let counts = frequencies(["pear", "apple", "pear", "plum", "apple"]);
assert_eq!(counts, [("apple", 2), ("pear", 2), ("plum", 1)]);
assert_eq!(top_k(counts, 2), [("apple", 2), ("pear", 2)]);
```

1区間にn件ある場合、頻度集計は時間 O(n log n)、一時領域 O(n) です。異なるキーがd種類なら、上位の選択は時間 O(d × (K + 1))、追加領域 O(K) です。ヒストグラムでは K = 16 を使います。

### 本文の完全一致をハッシュ索引で検索する

```rust
use persist_collections::{AccessPath, AssociateKey, Auto, HashIndex, HashLookup,
                          PersistentBPlusTree, RecordPredicate::*, restrict};

let mut tree = PersistentBPlusTree::new();
for id in 0..128 {
    tree.associate_key(id, if id == 7 { "rare" } else { "common" })?;
}
let view = HashIndex::build(&tree);
let p = TextEq("rare");
assert_eq!(Auto.explain(&view, &p).path, AccessPath::HashLookup);
assert_eq!(Auto.explain(&view, &TextEq("common")).path, AccessPath::FullScan);
let narrow = IdBetween(1..=3).and(TextEq("common"));
assert_eq!(Auto.explain(&view, &narrow).path, AccessPath::OrderedRange);
assert!(restrict(&view, p.clone().using(HashLookup)).eq(restrict(&view, p.using(Auto))));
# Ok::<(), std::io::Error>(())
```

B+木または `IdRecords` の一つの版を借りて読み取り専用の索引を作ります。全件を1回走査し、本文の参照をキーに、各行のIDと参照をID昇順で保持します。複数の検索で再利用できます。元の集合を更新するときは索引の利用を終え、新しい版で再構築します。借用中は本文の値が変わらないことが前提です。

`Auto` と `Auto.with_statistics(&stats)` は全件走査・範囲走査の費用と 1 + 2f を比較します。f は最初の本文一致条件に対応する索引の正確な件数です。初回構築費は含みません。候補 f 件にID範囲を含む元の条件を適用します。ヒストグラムは範囲走査の見積もりに使います。同点では全件走査、範囲走査、ハッシュ検索の順に優先します。索引か本文条件がなければ、明示指定の `HashLookup` は全件走査に戻り、自動選択ではハッシュを候補から外します。索引に該当する本文がない場合は候補0件です。[Leanで順序を含む同値性を証明しています](verification/lean/HashLookup.lean)。

### 更新に合わせて索引と統計を維持する

```rust
use persist_collections::{apply, restrict, Auto, IdChange, IdRecords,
                          Maintained, Maintenance, RecordPredicate};

let mut rows = Maintained::new(IdRecords::empty(), Maintenance::Deferred);
let id = rows.insert("note".into())?;
let p = RecordPredicate::TextEq("note");
assert_eq!(restrict(&rows, p.clone().using(Auto)).count(), 1);
assert_eq!(Auto.explain(&rows, &p).hash_candidates, None);
rows.flush();
assert_eq!(Auto.explain(&rows, &p).hash_candidates, Some(1));
rows.set_policy(Maintenance::Immediate);
apply(&mut rows, IdChange::Delete { id })?;
rows.set_policy(Maintenance::Rebuild);
let next = rows.insert("note".into())?;
rows.delete(next)?;
assert_eq!(restrict(&rows, p.using(Auto)).count(), 0);
# Ok::<(), std::io::Error>(())
```

本文の値が安定している `IdRecords` または `PersistentBPlusTree<u64, V>` を包んで使います。木の `insert(key, value)` は既存キーも上書きできます。`delete` と `apply`（`MapChange` を含む）も同じ方式で処理します。元の集合は `source()` で参照し、`into_inner()` で取り出せます。

| 方式 | 更新成功後の処理 |
| --- | --- |
| `Immediate` | キーと本文別のID列で変更対象だけを更新します。配列内の移動は最大で件数に比例します。 |
| `Deferred` | 変更前の本文をIDごとに一度だけ記録します。`flush()` までは古い索引・統計を使わず、現在の集合を検索します。 |
| `Rebuild` | 更新のたびに現在の集合を全件走査して作り直します。 |

方式の変更時には保留分を反映します。`rebuild()` で随時再構築もできます。維持するのはメモリ上のデータで、`flush()` は永続化を行いません。件数に比例する追加メモリを使い、昇順のID列を二分探索して範囲件数と本文頻度を正確に数えます。`Auto` はこの統計を使い、ハッシュ候補ごとに元の集合から行を取得する費用も加味します。別途作成したヒストグラムは独立したスナップショットです。[維持方式の同値性証明](verification/lean/IndexMaintenance.lean)も参照してください。

### 複数スレッドからのWAL挿入

JSONとチェックサムを有効にし、専用スレッドで受信します。待ち時間を設けず、受信済みの最大16件で同期を共有します。キュー容量は件数です。IDは受信順で、各要求はローカルでの耐久化後に成功します。書き込みスレッドの終了を待つ前に全クライアントを破棄してください。グループ全体の原子性や複製先での確定は保証しません。結果不明時は再オープンして既存レコードを照合してから再試行してください。[実測結果](tools/bench/performance.ja.md)。

```rust
# #[cfg(all(feature="json",feature="checksum"))]
# fn queued() -> std::io::Result<()> {
use persist_collections::{IndexedWal, IndexRecovery, Json, WalInserts};
let dir = tempfile::tempdir()?;
let mut db = IndexedWal::<Json>::open(dir.path(), IndexRecovery::Rebuild)?;
let (client, inbox) = WalInserts::channel(32);
std::thread::scope(|scope| -> std::io::Result<()> {
    let writer = scope.spawn(|| inbox.serve(&mut db));
    let other = client.clone();
    let first = scope.spawn(move || other.insert("red".into()));
    let second = client.insert("blue".into());
    drop(client);
    let red = first.join().unwrap()?;
    writer.join().unwrap()?;
    assert_ne!(red, second?);
    Ok(())
})
# }
```

### クラッシュ後のID索引の復旧

作成済みのディレクトリを使います。JSONとチェックサムの機能が必要です。WALのCLIと同じ排他ロックを保持するため、再オープン前にセッションを破棄します。CLIでオプションを省略すると従来のWAL処理を使います。

| IndexRecovery / CLI | 保存と再起動時の動作 |
| --- | --- |
| `Saved` / `saved` | 本体の更新・チェックポイントの確定後に `secondary.saved` を保存し、復旧後の本体と照合します。 |
| `Rebuild` / `rebuild` | 索引ファイルを使わず、本体の復旧後に一度だけ再構築します。 |
| `WalDelta` / `wal-delta` | チェックポイント時に `secondary.base` を保存します。基点の索引を検証または再構築し、それ以降の完全なWALレコードだけを本体と索引に反映します。 |

```rust
# #[cfg(all(feature="json",feature="checksum"))]
# fn example() -> std::io::Result<()> {
use persist_collections::{Auto, IndexRecovery, IndexedWal, Json, RecordPredicate, restrict};

let dir = tempfile::tempdir()?;
let mut db = IndexedWal::<Json>::open(dir.path(), IndexRecovery::WalDelta)?;
db.insert("first".into())?;
db.checkpoint()?;
assert!(db.index_save_error().is_none());
db.insert("second".into())?;
drop(db);

let db = IndexedWal::<Json>::open(dir.path(), IndexRecovery::WalDelta)?;
assert!(db.recovery().loaded_index);
assert_eq!(db.recovery().index_deltas, 1);
let p = RecordPredicate::TextEq("second");
assert_eq!(restrict(db.records()?, p.using(Auto)).next().unwrap().0, 2);
# Ok(())
# }
# fn main() -> std::io::Result<()> {
# #[cfg(all(feature="json",feature="checksum"))]
# example()?;
# Ok(())
# }
```

```sh
mkdir wal-demo
persist-collections --strategy wal --index-recovery wal-delta wal-demo insert first
persist-collections --strategy wal --index-recovery wal-delta wal-demo checkpoint
persist-collections --strategy wal --index-recovery wal-delta wal-demo insert second
persist-collections --strategy wal --index-recovery wal-delta wal-demo query second
```

索引には正確な統計に使う昇順のキー列と本文ごとのID列を含めます。起動時に版、チェックサム、連番、全IDと本文の対応、順序、漏れの有無を検証するため、検証費用は最大 O(n log n) です。索引の欠落・不整合時は再構築します。索引だけの保存エラーは `index_save_error()` で確認できます。本体の確定は取り消されません。本体の書き込みに失敗した場合は再オープンして結果を確認してから再試行を判断してください。

復旧する版は本体のチェックポイントと連続したWALで決まります。書きかけの末尾は無視し、完全なフレームの破損や連番の欠落はエラーにします。応答前にクラッシュした更新が含まれる場合もあります。[Leanの証明](verification/lean/IndexRecovery.lean)では、デコード済みのフレームと有効な公開済みチェックポイントを前提にしています。テストではファイルの切断や公開前後の状態を再現します。対象はWAL方式のID付きレコードです。

### 再起動をまたぐ戦略の組み合わせ

WALモデルの指定は検索4通り × 統計3通り × 維持管理3通り × 索引復旧3通りの108通りです。手動検索は統計を参照しません。自動選択では `Auto` で現在の正確な件数、`Auto.with_statistics(&histogram)` で推定値、`Auto.with_statistics(&NoStatistics)` でID範囲の幅による上限を使います。反映済みの索引では本文別のID列の長さも参照できます。

オープン時の維持方式は毎回即時更新です。以降の更新には `set_maintenance` で方式を指定できます。保留中は正確な件数を使わず、明示されたハッシュ検索は全件走査に戻ります。`flush_index()` はメモリだけに反映します。Savedでは索引公開前に反映するので、遅延できるのは各コミットまでです。WalDeltaではチェックポイント時に反映し、Rebuildでは索引を保存しません。本体の復旧結果が同じなら、設定を変更しても検索結果は順序まで一致します。[統合証明](verification/lean/Composition.lean)を参照してください。

```rust
# #[cfg(all(feature="json",feature="checksum"))]
# fn example() -> std::io::Result<()> {
use persist_collections::{Auto, IndexRecovery, IndexedWal, Json, Maintenance,
                          NoStatistics, RecordPredicate, restrict};

let dir = tempfile::tempdir()?;
let mut db = IndexedWal::<Json>::open(dir.path(), IndexRecovery::WalDelta)?;
db.set_maintenance(Maintenance::Deferred)?;
db.insert("note".into())?;
db.checkpoint()?;
db.insert("note".into())?;
let p = RecordPredicate::TextEq("note");
assert_eq!(Auto.explain(db.records()?, &p).hash_candidates, None);
assert_eq!(restrict(db.records()?, p.clone().using(Auto)).count(), 2);
drop(db);

let db = IndexedWal::<Json>::open(dir.path(), IndexRecovery::Rebuild)?;
let query = p.using(Auto.with_statistics(&NoStatistics));
assert_eq!(restrict(db.records()?, query).count(), 2);
# Ok(())
# }
# fn main() -> std::io::Result<()> {
# #[cfg(all(feature="json",feature="checksum"))]
# example()?;
# Ok(())
# }
```

### 永続化方式をまたぐ検索結果の一致

全体スナップショット、WAL、コピーオンライトB+木で同じ論理版に復旧した場合、同じ条件の検索結果は行の順序まで一致します。論理版はIDと本文の対応、および次の採番値で定義します。最大IDを削除しても採番値は戻りません。ファイル位置、WALの連番、ルートの世代番号は方式ごとに異なります。

[Leanの証明](verification/lean/Persistence.lean)では、スナップショットの原子的な公開、WALの再生、Rustから抽出したCOWの範囲走査を接続し、復旧した版に適用可能な検索計画を比較します。結果不明の更新があると、方式ごとに異なる版が残る場合があります。比較するのは同じ版に復旧した場合です。[前提と証明範囲](verification/README.md#cross-backend-recovery)も参照してください。

## ファイル形式を選ぶ

CLIの既定はJSONです。CLIのビルドには、既定で有効になる `json`、`msgpack`、`postcard`、`checksum` のCargo機能が必要です。ファイルの拡張子は保存形式の選択に影響しません。ファイルを開くたびに同じ形式を `--format` で指定してください。`list` の出力形式はどの保存形式でもJSONです。

```sh
cargo run -- --format msgpack records.msgpack insert "最初のメモ"
cargo run -- --format msgpack records.msgpack list
cargo run -- --format postcard records.postcard insert "最初のメモ"
cargo run -- --format postcard records.postcard list
```

Rust側では `JsonSnapshot`、`MessagePackSnapshot`、`PostcardSnapshot` が同じ `open_vec`、`open_array`、`open_value` を提供します。ファイルの読み書きと置換は `FileSnapshot<F>` が担当します。追加の形式は `SnapshotFormat` を実装して、`FileSnapshot<YourFormat>` として利用できます。データ型と形式はコンパイル時に決まります。

既定では3形式とチェックサム機能が有効です。ライブラリをPostcardだけで使う場合は、依存関係に `default-features = false, features = ["postcard"]` を指定します。Postcardのファイルには形式バージョンが付きます。読み込みには書き込み時と互換性のあるRust型が必要で、保存する型の構造を変更する場合はデータ移行を検討してください。読み込み時は符号化されたスナップショットをメモリに保持します。 [Postcard形式仕様](https://postcard.jamesmunns.com/wire-format)

## Rustから使う

メモリのみで使う場合は `Stored::memory` を選びます。値にSerdeの実装は不要です。

```rust
use persist_collections::Stored;

fn main() {
    let mut numbers = Stored::memory(vec![1, 2]);
    numbers.get_mut().push(3);
    assert_eq!(numbers.into_inner(), vec![1, 2, 3]);
}
```

次の例は固定長配列をJSONに保存し、開き直して値を確認します。試すときは作業用ディレクトリで実行してください。

```rust
use persist_collections::JsonSnapshot;

fn main() -> std::io::Result<()> {
    let mut slots = JsonSnapshot::new("slots.json")?.open_array([0, 0, 0])?;
    slots.get_mut()[1] = 42;
    slots.save()?;

    let reopened = JsonSnapshot::new("slots.json")?.open_array([0, 0, 0])?;
    assert_eq!(reopened.get()[1], 42);
    Ok(())
}
```

`Vec` には `open_vec(vec![1, 2])`、構造体などのSerde対応型には `open_value(initial_value)` を使います。初期値を使うのはファイルが見つからない場合です。データが壊れている場合や配列の長さが異なる場合はエラーを返します。保存先の親ディレクトリは先に作ってください。`Vec` と固定長配列をJSON形式で保存すると、ファイルの内容はJSON配列になります。読み込みには `Deserialize`、保存には `Serialize` が必要です。独自の型にderiveを使う場合は、プロジェクトの依存関係に `serde = { version = "1", features = ["derive"] }` を追加します。

変更の保存には明示的に `save()` を呼びます。値を破棄したときの自動保存はありません。ライブラリから同じファイルを複数の書き手で操作する場合は、読み込みから保存までの排他制御を呼び出し側で行ってください。排他制御がなければ、最後に成功したファイル置換の内容が残ります。独自のバックエンドは `Save<C>` を実装し、`Stored::with_backend` で組み合わせられます。

## 常駐プロセスのメモリを使う

Linux、macOS、WSLでは、端末を1つ開き、ローカルのUnixファイルシステムに非公開ディレクトリを作って常駐プロセスを起動します。

```sh
mkdir -m 700 "$HOME/.persist-collections-demo"
cargo run -- daemon serve "$HOME/.persist-collections-demo/store.sock"
```

別の端末から、同じソケットを指定して操作します。

```sh
cargo run -- --backend daemon --format postcard "$HOME/.persist-collections-demo/store.sock" insert "最初のメモ"
cargo run -- --backend daemon --format postcard "$HOME/.persist-collections-demo/store.sock" list
cargo run -- --backend daemon --format postcard "$HOME/.persist-collections-demo/store.sock" delete 1
```

Rustでは `DaemonSnapshot::<Postcard>::open_vec`、`open_array`、`open_value` にソケットのパスと初期値を渡し、ファイルと同じ `save()` を呼びます。1ソケットにつき1スナップショットを保持します。最初に保存したクライアントが形式を決めるので、以後は同じ形式とRust型を使ってください。独自形式には `daemon::DaemonFormat` で固有の識別子を指定できます。

常駐バックエンドでの保存成功は、そのプロセスのRAMへの反映を意味します。CLIを終了してもデータは残り、常駐プロセスを停止すると消えます。ファイルバックエンドはファイルへの同期と置換を行い、`Memory` は呼び出し元のプロセスに保持します。どの形式で符号化するかとは独立した選択です。

古い状態を持つクライアントからの保存は競合になります。開き直して最新の状態に変更を適用してください。保存応答が途切れたときは、再試行の前に開き直して状態を確認してください。接続は開始時の常駐プロセスに結び付いており、自動再接続は行いません。操作がない接続は30秒で切断します。同時接続は16件、スナップショットは16 MiBまでです。

ソケットのディレクトリにアクセスできる、信頼済みのクライアント向けです。常駐プロセスは Ctrl+C で停止できます。同じパスを再利用するときは、停止を確認して残ったソケットファイルを削除するか、新しいパスを選んでください。Windowsネイティブではファイルバックエンドを利用してください。

## バックアップと復元

```sh
cargo run -- records.json backup backup.json
cargo run -- recovered.json restore backup.json
cargo run -- recovered.json list
```

両コマンドともレコードと次のIDを取得・検証し、新しいファイルに保存します。CLIは読み込み元がファイルなら読み込み中に、書き込み先のファイルは保存中にロックします。破損時は元のファイルを保管し、復元したファイルを確認してから使ってください。復元したファイルでは採番がバックアップ時点に戻るため、それ以降に発行したIDが再び使われる場合があります。バックアップは別の記憶装置にも置いてください。

常駐RAMからのバックアップでは、`--format` が常駐側の形式、`--backup-format` がバックアップファイルの形式です。常駐側に保存済みの状態がなければエラーになります。復元では `--format` が新しいファイルの形式、`--backup-format` が読み込むバックアップの形式です。`--backup-format` を省略すると両方に同じ形式を使います。

```sh
cargo run -- --backend daemon --format postcard --backup-format json-crc32 "$HOME/.persist-collections-demo/store.sock" backup backup.json
cargo run -- --format msgpack --backup-format json-crc32 recovered.msgpack restore backup.json
cargo run -- --format msgpack recovered.msgpack list
```

Rustでは同期API `backup_once(read_snapshot, write_backup)` を使い、取得元と書き込み先を関数やクロージャで渡せます。たとえば `DaemonSnapshot::<F>::read_value` や `FileSnapshot::<F>::read_value` と、`FileSnapshot::<G>::create_value` を組み合わせます。読み込みと復元には同じレコード型を使います。このAPIは取得した時点の状態を丸ごと保存します。実行するタイミングは `save()` から独立して決められます。

## チェックサムで破損を検知する

形式名に `-crc32` を付けます。Rustでは `FileSnapshot<Checked<YourFormat>>` を使います。

```sh
cargo run -- --format postcard-crc32 checked.postcard insert "最初のメモ"
cargo run -- --format postcard-crc32 checked.postcard list
```

CRC-32は、形式として読める値の変化も含め、偶発的な破損の検知に使えます。読み込み時はデータをメモリに保持し、デコード前に検証します。ファイルにはバージョン付きのヘッダーとチェックサムが付きます。チェックサムなしのファイルは元の形式名で開いてください。

## 保存の範囲とテスト

CLIは1ストアに1コレクションを保存します。複数操作をまとめるトランザクションは現在の対象外です。

保存では同じディレクトリに一時ファイルを書き、内容を同期してから保存先を置換します。Unixではその後に親ディレクトリも同期します。その他の環境では親ディレクトリの同期は行いません。保存先がシンボリックリンクの場合はリンク自体が置き換わり、ファイルの権限も変わることがあります。置換後にエラーが出た場合、新しい内容が見えている可能性があるので、再試行前に開き直して状態を確認してください。

`cargo test --locked` で旧ファイルの読み込み、バックアップ・復元を確認できます。保存途中のエラーとプロセス強制終了は、一時ファイルへの書き込み後、ファイル同期後、置換後の3段階で検証します。GitHub ActionsはLinux、Windows、macOSで実行します。実機の電源断からの復旧は未検証です。

## ライセンス

[MIT](LICENSE)

[ログ再生の検証](verification/lean/ReplicaReplay.lean)では、基準版、順序付きの変更、長さの検査から復元結果を導いています。
[再生ループの証明](verification/lean/ReplicaReplayLoop.lean)では、メモリ確保が失敗し得る場合でも、Rust のログ・差分再生が成功したときの内容を復旧保証に接続しています。
各項目の読み込みが成功したモデルでは、記述子とデータを zip で対応付けても末尾の変更が欠落しないことも証明しました。
Rust から抽出したマニフェスト検査で、基準版の存在、変更数の上限、基準版の世代の妥当性を証明しました。
正常なフレームが過半数残る場合の読み込みを再生モデルにつなぎ、過半数がない場合は採用しないことも証明しました。
[フレーム検証](verification/lean/ReplicaFrame.lean)では、チェックサムの一意性を仮定せず、過半数のバイト列が復号モデルの検査を通る必要十分条件を証明しました。
[フレーム検査の抽出](verification/lean/ReplicaStrip.lean)では、過半数による選択後にタグ全体と本文長を検査し、途中で切れたタグを拒否することを証明しました。
[共通タグの証明](verification/lean/ReplicaTag.lean)では、Rust の書き込みと読み取りが共有する16バイトの生成処理を検証し、各部品の読み取りを復旧保証につなげました。
[フレーム長と基準版の検証](verification/lean/ReplicaEnvelope.lean)では、長さの加算が成功する条件と、基準版が以前の全バイトを置き換える条件を証明しました。
[ページ再構成の証明](verification/lean/ReplicaPages.lean)では、読み込んだ各ページを所定の位置から取り出せることと、総バイト数がマニフェストと一致することを検証しました。
[最終検査と復旧](verification/lean/ReplicaFinal.lean)では、ページ・ログ・差分の再構成結果を適応的な戦略選択と条件付きのCTL復旧保証につなげました。
[履歴サイズの証明](verification/lean/ReplicaHistory.lean)では、合計がプラットフォームの上限に収まる条件を示し、全体複製の観測も共通の復旧条件に接続しました。
[複製の読み取り検査](verification/lean/ReplicaRead.lean)では、想定より短い・長い読み取りを除外しても、正しい長さの過半数が維持されることを証明しました。
[二段階の多数決](verification/lean/ReplicaSize.lean)では、ファイルサイズが過半数で一致しても、内容そのものが過半数で一致しなければ採用されないことを証明しました。
[世代名の検証](verification/lean/ReplicaName.lean)は世代番号の一意性を前提とします。複製ディレクトリの手動改名や方式間でのファイル移動は避けてください。
[外側のエンベロープ検証](verification/lean/ReplicaSeal.lean)では、抽出した読み取り処理が世代名と末尾4バイトのチェックサムを検査することを証明しました。
[非公開スロットの復旧証明](verification/lean/ReplicaSealWrite.lean)では、同期に失敗したコピーが読み取れても公開されず、元の版が復旧対象となることを示しました。
[チェックサム入力の検証](verification/lean/ReplicaDigest.lean)では、書き込みと読み取りで同じ2つのバイト列を使うことを証明し、逐次計算と一括計算の一致という前提を取り除きました。
[公開済みコピーの証明](verification/lean/ReplicaPublished.lean)では、読み取りごとに消失・読み取り失敗・破損が合計で3個中1個、5個中2個以内なら元のペイロードを復元できることを示しました。
[公開処理と多数決](verification/lean/ReplicaCommit.lean)では、各位置の書き込み結果と読み取り結果を比較して障害数を計算します。結果不明の世代を読むには復旧時にその世代が残っている必要があります。
[復旧用の複製グループ](verification/lean/ReplicaGroup.lean)では、サイズ検査後にも同一バイト列が過半数を占めることを導出し、不正入力の拒否も含めて復旧モデルとデコーダーを接続しました。
[全体複製の再起動証明](verification/lean/ReplicaWhole.lean)では、選択した世代のペイロードが意図した内容に復号されるという前提で、世代選択・多数決からCTLの復旧保証までを接続しました。
[分割ファイルの多数決](verification/lean/ReplicaParts.lean)では、マニフェスト順とスロット位置を保ちます。各パーツで正常なコピーが過半数必要です。
[分割複製の再起動証明](verification/lean/ReplicaImage.lean)では、ページ・ログ・差分の標準計画についてマニフェストと各パーツの多数決をCTL復旧保証につなげました。実際のマニフェストの復号は別の検証課題です。
[分割ファイルの書き込みと再利用](verification/lean/ReplicaEmit.lean)では、検査済みハードリンクまたは書き込み完了時の内容と再起動時の観測を比較します。同じファイルの破損が複数世代に影響する場合があります。
[ログ・差分の履歴](verification/lean/ReplicaTimeline.lean)では、基準版だけの書き込み、32件の編集後のログ更新時の基準版切り替え、空の差分基準版の置き換えを検証しました。
[履歴からの再起動](verification/lean/ReplicaHistoryCTL.lean)では、保持した編集履歴と基準版だけのリセットを、数学的な編集の畳み込みを通じてCTL復旧保証に接続しました。
[抽出した再生ループ](verification/lean/ReplicaPatchChain.lean)の成功時の結果が履歴の畳み込みと一致することを確認しました。完走には生成元の順序、中間画像がVecの上限に収まること、メモリ確保の成功が必要です。
[書き込み履歴の不変条件](verification/lean/ReplicaOrigins.lean)では、世代番号の増加と入力サイズの上限から、差分の再利用を含む再生順序と中間サイズの上限を導きます。
[フレームの同一性](verification/lean/ReplicaFrames.lean)では各パーツの生成元・位置・内容を識別できます。再利用したページの生成元は昇順である必要がありません。
[ページの再構築](verification/lean/ReplicaPageWriter.lean)では、空の入力と端数ページを含め、ページ数・各ページ長・最終チェックサムの検査に通ることを証明しました。
[抽出したページ出力ループ](verification/lean/ReplicaEmitPages.lean)では、4096バイトずつ順に処理し、空入力では呼び出さず、最初のエラーで停止して元のエラーを返すことを検証しました。
[ページ出力のコールバック](verification/lean/ReplicaPageCallback.lean)では、スロットごとの保存条件の下で、抽出したループから生成元の再利用・ページ記録の蓄積・順序通りの読み戻しを導きました。
[パーツのスロット処理](verification/lean/ReplicaSlotLoop.lean)では、設定された全コピーの処理に成功してからパーツを記録します。不一致のリンクは削除に成功した場合だけ書き直します。
[ページの保存条件](verification/lean/ReplicaSlotContract.lean)では、全スロットの書き込み成功と実際に出力した各ページの障害数上限から、元のバイト列が読み戻せることを導きます。
[ページ複製のCTL復旧](verification/lean/ReplicaPageCTL.lean)では、復旧時に選ばれた世代と、抽出したページ・スロット出力ループおよびマニフェストの多数決を接続しました。
[ログ・差分のスロット復旧](verification/lean/ReplicaChainSlots.lean)では、基準版だけのリセットを含め、各パーツの書き込みと再起動時の障害数上限を履歴再生とCTL復旧保証に接続しました。
[復号した履歴の再利用](verification/lean/ReplicaRestage.lean)では、ヘッダーとブロックが欠落なく対応し、先頭ブロックが差分の基準版になることを証明しました。
[更新失敗時の復旧](verification/lean/ReplicaEditFailure.lean)では、ログ・差分の最初に失敗したパーツを特定し、読み取り可能な旧版が復旧対象に残ることを証明しました。
[編集出力の検証](verification/lean/ReplicaEditLoop.lean)では、ログ履歴・差分・基準版だけの出力を順に処理し、最初のエラーで停止することを確認しました。
[編集入力の検証](verification/lean/ReplicaEditInput.lean)では、ログ継続・差分・基準版リセットの分岐と抽出した出力ループを接続しました。
[復号結果からの編集入力](verification/lean/ReplicaDecodedInput.lean)では、前回のマニフェストの多数決とパーツの読み取りから、次の書き込みに渡す型付きヘッダーとブロックを導きます。
[位置ごとの再利用](verification/lean/ReplicaPosition.lean)では、次の出力位置にある以前のブロックと左右の編集境界を比較して生成元を決定します。
[マニフェスト全体の多数決](verification/lean/ReplicaManifestVote.lean)では、採用されたメタデータと読み取り失敗を含む各スロットの観測から、位置付きの編集記録を復元します。
[マニフェストのCTL復旧](verification/lean/ReplicaManifestCTL.lean)では、多数決で選んだマニフェストから、選択された世代のパーツ復元・再生・復旧版の確認までを接続しました。
[世代更新の反復](verification/lean/ReplicaRenew.lean)では、世代ごとの破損上限の下でログ・差分の更新を何度繰り返しても、多数決と読み戻しが成立することを示しました。
[パーツ別の障害マスク](verification/lean/ReplicaMask.lean)では、欠損や任意の破損が生じるコピーの位置がパーツごとに異なる場合も扱えます。
[共有inodeモデル](verification/lean/ReplicaInode.lean)では、世代をまたいで同じファイルを参照する場合に、共通の物理障害から各パーツの破損上限を導きます。
[ハードリンク履歴](verification/lean/ReplicaLinks.lean)では、同じ位置の再利用と新規作成を繰り返しても、パーツ内のコピーが別々の実体を指すことを証明しました。
[書き込みと配置の接続](verification/lean/ReplicaPlacement.lean)では、ファイル操作の前提を明示し、ログ・差分の同じ書き込み履歴から各スロットの識別子と保存内容を導出しました。
[世代履歴の帰納証明](verification/lean/ReplicaPlacement.lean)では、同じ複製数で空の状態から更新した場合に、前世代のスロットの識別子が重複しないことを過去の書き込みから導きます。
[再利用判定の抽出](verification/lean/ReplicaReuseGuard.lean)では、前世代の生成元を引き継ぎハードリンクを許可する条件として、両端の長さと本体全バイトの一致を確認します。
[書き込み位置の不変条件](verification/lean/ReplicaPrefix.lean)では、再利用判定と書き込みの位置が一致し、失敗したパーツが記録に追加されないことを示します。
[書き込み失敗時のCTL復旧](verification/lean/ReplicaStopCTL.lean)では、最初の未記録パーツで失敗したスロットを特定し、公開拒否と元の世代からの復旧を証明します。
[一時領域の保護](verification/lean/ReplicaPrivate.lean)では、リンク作成・削除・新規作成・部分書き込みをどこで中断しても、元世代のデータが変わらないことを示します。
[スロットごとのファイル操作](verification/lean/ReplicaAttempt.lean)では、部分書き込みや同期失敗で残るバイト列と、抽出した処理の成否を対応付けます。
[スロットの実行順序](verification/lean/ReplicaOrdered.lean)では、抽出したループと一時ファイル操作を接続し、最初に失敗したスロットより後の名前が変更されないことを示します。
[パーツ間の実行順序](verification/lean/ReplicaPartsOrder.lean)では、成功した全パーツから最初の失敗までを接続し、元データと未処理のパスが保護されることを示します。
[任意の一時書き込み履歴](verification/lean/ReplicaAllEffects.lean)について、破損数の上限と新規作成の前提の下で、固定した元世代からのCTL復旧を示します。
[リンク先の上限付き読み取り](verification/lean/ReplicaLinkRead.lean)では、長いファイルの先頭部分だけを誤って一致と判定しないことを証明します。
[新規スロットの書き込み](verification/lean/ReplicaFreshIO.lean)では、後続の書き込みが先行スロットを変更せず、最終的な内容が書き込んだバイト列と一致することを示します。
[パーツ間の配置](verification/lean/ReplicaBlocks.lean)では、論理識別子を重複なく割り当てたとき、後続パーツの書き込みが先行パーツのデータと名前を保持することを示します。
[一時ファイル名の解決](verification/lean/ReplicaTargets.lean)では、リンクと新規作成の両方について、成功後のファイル名から各コピーの識別子と観測内容を導きます。
[全パーツの配置と読み戻し](verification/lean/ReplicaAssembly.lean)では、各パーツの実行履歴から全体の配置を導き、ログ・差分更新後の読み戻しが元のデータと一致することを示します。
[書き込み成功の導出](verification/lean/ReplicaDerived.lean)では、復元した入力と各パーツの成功履歴から、編集ループの成功と最大33件の上限を証明します。
[実行履歴とマニフェストのCTL復旧](verification/lean/ReplicaTraceCTL.lean)では、選択された更新世代の書き込みと生存条件を履歴から導き、同一の多数決結果で復旧を検証します。
[世代ディレクトリの復旧](verification/lean/ReplicaDirectory.lean)では、名前変更・親ディレクトリ同期の中断・旧世代削除を経て選ばれた世代のファイル対応を導きます。
[ディレクトリのCTL復旧](verification/lean/ReplicaDirectoryCTL.lean)では、選択された旧世代または新世代のファイル対応から、同一の多数決結果・復元バイト列・復旧版までを接続します。
[同一ディレクトリからの復旧](verification/lean/ReplicaFolder.lean)では、選択された世代のマニフェストと各パーツを同じディレクトリから取得し、固定したデコーダーで復旧します。
[マニフェストの媒体障害](verification/lean/ReplicaFolderMedia.lean)では、各コピーの実体が異なることと正常ファイルの読み取りから、破損行数の上限を導きます。
[共通の媒体障害](verification/lean/ReplicaSharedMedia.lean)では、マニフェストとパーツの復旧に同じファイル実体の表と破損数上限を適用します。
[マニフェストの保存](verification/lean/ReplicaManifestStore.lean)では、公開処理が拒否されなかった場合の書き込み範囲と、破損前に保存された内容を証明します。
[マニフェストの割り当て境界](verification/lean/ReplicaFloor.lean)では、パーツの書き込み履歴から、既存ファイルと重複しない論理識別子の範囲を導きます。
[保存サイズの上限](verification/lean/ReplicaCapacity.lean)では、世代名・実際の保存データ・4バイトの末尾情報の合計が読み取り上限を超える場合、公開前に拒否します。
[ファイル表への書き込み](verification/lean/ReplicaDiskSink.lean)では、抽出したバイト書き込みループが対象外のファイルを変更せず、既存ファイルへの新規作成が失敗することを証明します。
[公開処理の状態遷移](verification/lean/ReplicaDiskSequence.lean)では、3または5コピーの公開処理から保存結果を導出し、ディレクトリの復旧証明に接続します。
[既存ファイルの保護](verification/lean/ReplicaOccupied.lean)では、公開拒否・結果不明・成功のすべてで、開始時点に存在したファイルの内容が保持されることを示します。
[公開拒否後の復旧](verification/lean/ReplicaSourceFiles.lean)では、元世代のパーツが存在することを書き込み履歴から導き、公開失敗後の読み戻しとCTL条件を証明します。
[元世代の一体保護](verification/lean/ReplicaSourceUnion.lean)では、次の公開が拒否された場合に、マニフェストとパーツを同じ復旧時の破損上限で検証します。

[旧世代の読み取り](verification/lean/ReplicaPrevious.lean)では、使用中の旧領域を後続の書き込みから保護すれば、同じ障害集合で各部品の観測を再現できることを証明しています。

[後続の公開が拒否された場合の復旧](verification/lean/ReplicaJoint.lean)では、旧世代の書き込み履歴と使用中の先頭領域の保護から、固定された復旧元の読み取りとCTL安全性を導きます。

[連続する二つの公開段階](verification/lean/ReplicaTwoCuts.lean)では、後続世代が未公開なら列挙順によらず直前の公開世代を選び、その部品を読み取れることをCTL復旧証明につなげています。

[部品の読み取り証明](verification/lean/ReplicaSlotIO.lean)では、メタデータと読み取り対象が一致する前提で、分割読み取りと欠損スロットから復旧時の行を導きます。

[複製部品のファイルハンドル](verification/lean/ReplicaHandle.lean)からサイズと内容を取得し、開いた後の名前変更や削除をモデル化しました。同じファイルへの上書きや、開く前の親ディレクトリの差し替えは対象外です。

[Unixの部品ディレクトリ固定](verification/lean/ReplicaPinnedDir.lean)により、復号中に親の名前が変更されても同じディレクトリから部品を開きます。固定前の差し替えと非Unix環境は対象外です。

[復旧時のフレーム長](verification/lean/ReplicaFrameIO.lean)を部品の書き込み履歴と目録から導出しました。usizeで表現できることとVecで確保できることは区別しています。

[同一ディレクトリからの復旧](verification/lean/ReplicaSameDir.lean)ではUnixで目録と部品を同じディレクトリから読み、サイズ投票中も最大5ファイルを保持します。内容の不変性と固定前の世代選択は別の前提です。

[ハードリンクの再利用元](verification/lean/ReplicaRelativeLink.lean)をUnixでは復号時と同じディレクトリに固定しました。共有ファイルの不変性と作業先パスの安定性は引き続き前提です。

[作業ディレクトリの固定](verification/lean/ReplicaStageHandle.lean)により、Unixの部品作成・リンク先・削除・同期を同じディレクトリで実行します。識別子の照合から名前変更までの同時差し替えは対象外です。

[Linuxの公開処理](verification/lean/ReplicaNoReplace.lean)にはrenameat2のRENAME_NOREPLACEに対応したファイルシステムが必要です。名前変更後の識別子照合に失敗すると結果不明となり、再オープンが必要です。

[公開結果が不明な場合](verification/lean/ReplicaUnknown.lean)は、識別子照合と親ディレクトリ同期の失敗を区別し、旧版・新版のどちらに復旧しても最後の確定版を下回らないことを、列挙と媒体の前提の下で証明しています。

[再起動時の列挙からの復旧](verification/lean/ReplicaUnknownScan.lean)では、結果不明の新版が残ったかを公開名から判定します。列挙の完全性・重複なし・無関係な世代の保持が前提です。

[世代名の解析](verification/lean/ReplicaParse.lean)では、ゼロ以外の世代の正規名だけを受理することをバイト列モデルで証明しました。Rustの文字列処理との対応は境界値テストで確認しています。

[ディレクトリ名の分類](verification/lean/ReplicaRawNames.lean)では、UTF-8変換失敗を拒否し、ロック名と作業用接頭辞を除外した列挙結果をCTL復旧証明に接続しました。OSによる完全で重複のない列挙が前提です。

[逐次列挙の証明](verification/lean/ReplicaStream.lean)では、一括検証と同じ世代を選び、途中まで候補が見つかっていても不正な名前があれば拒否することを示しました。

[列挙エラーの扱い](verification/lean/ReplicaScanEvents.lean)では、途中で候補が見つかっていても最初のエラーを返し、以後の項目を読まないことをモデルとRustテストで確認しました。

[抽出した世代選択ループ](verification/lean/ReplicaTryNewest.lean)をCTL復旧証明に接続しました。[入力取得回数の証明](verification/lean/ReplicaPulls.lean)では、正常なk件の直後にエラーが発生すると、ちょうどk+1回の取得で終了します。OSからの入力と分類結果の対応は前提です。

[列挙入力の生成](verification/lean/ReplicaProducer.lean)では、生の項目と確認済み世代番号の集合から、抽出した復旧ループへの入力を導きます。

[列挙順の独立性](verification/lean/ReplicaPermutation.lean)では、順序を変えても選択世代と不正な入力の拒否が変わらないことを証明しました。最初に遭遇するOSエラーや取得回数は対象外です。

[ファイル種別の遅延取得](verification/lean/ReplicaMetadata.lean)では、ロック名や作業名について種別取得を省略し、必要な取得に失敗したときは世代選択を拒否します。

[抽出した世代の分類処理](verification/lean/ReplicaDirectoryStep.lean)と[確認済み番号の集合契約](verification/lean/ReplicaSeen.lean)を復旧証明に接続しました。複製数が一致しない場合も番号は記録され、選択した複製数は保持されます。BTreeSet内部の実装とOSの応答は証明対象外です。

[順序集合での具体例](verification/lean/ReplicaSeenTree.lean)では、LeanのTreeSetで初回挿入の契約と復旧定理を証明しました。RustのBTreeSetとの対応は比較テストで確認しています。

[世代番号の数値変換](verification/lean/ReplicaDecimal.lean)をRustから抽出し、20桁のASCII数字・ゼロ拒否・桁あふれの判定を証明しました。[正規名の検査](verification/lean/ReplicaDecimalGate.lean)を経て復旧証明に接続しています。

[世代番号のバイト範囲](verification/lean/ReplicaNameOffsets.lean)では任意の入力について範囲外の拒否と取得した桁列の実長を検証しています。

[復旧時の末尾判定](verification/lean/ReplicaLayoutSlices.lean)では途中で切れた名前と全複製方式についてスライスの安全性を証明しています。

[UTF-8 の検証](verification/lean/ReplicaNameUTF8.lean)では受理する世代名が ASCII であることと、不正な符号化でディレクトリ処理がエラーになることを示します。

[世代名の生成](verification/lean/ReplicaFormat.lean)では抽出した十進桁の計算と固定幅の生成モデルを検証し、正の世代番号を復元できることを示します。

生成する名前は最大28バイトです。バッファ長を別途仮定せず、スライス検査を経て正の世代番号と複製方式を復元できます。

[世代名の文字列生成](verification/lean/ReplicaString.lean)では正の世代番号・複製数・複製単位の組が違えば名前も異なることを示します。

[桁の書き込み](verification/lean/ReplicaDigitCursor.lean)では任意の u64 を20桁で書き切り、元の世代名と一致することを証明しています。

[復旧時の列挙](verification/lean/ReplicaRenderedScan.lean)では生成済みのディレクトリ名、ロック名、UTF-8 の作業名を任意の順で分類できることを示しています。

[公開時の列挙モデル](verification/lean/ReplicaListingCut.lean)では旧版の一覧に新版が現れる場合と現れない場合を扱い、列挙順に依存せず復旧できる条件を示します。

[稼働中の世代一覧](verification/lean/ReplicaLiveListing.lean)では世代名の一意性とロック名・作業名との分離を証明しています。

[世代番号の割り当て](verification/lean/ReplicaNextGeneration.lean)では最新番号の次の値が未使用で、u64 の上限で採番を拒否することを示します。

[世代キャッシュ](verification/lean/ReplicaCache.lean)では公開・旧版削除の失敗・結果不明・再オープンを繰り返したときの採番条件を示します。

[公開処理の検証](verification/lean/ReplicaCacheBarrier.lean)では抽出した公開手順とキャッシュ更新を接続し、旧版の削除失敗も扱います。

[公開処理のエラー追跡](verification/lean/ReplicaBarrierError.lean)では失敗した操作を特定し、後処理失敗と公開結果不明を区別します。

[Unix の作業ディレクトリ削除](verification/lean/ReplicaStageCleanup.lean)では通常の戻り経路での削除条件と部分的な削除を検証します。照合後のパス差し替えやパニックは対象外です。

[作業領域の明示的な削除](verification/lean/ReplicaExplicitCleanup.lean)により、準備後のパニック時にデストラクタが別のディレクトリを削除することを防ぎます。固定失敗や中断で作業領域が残る場合があります。保存先は排他的に管理してください。

[作業領域の残存](verification/lean/ReplicaLeftovers.lean)では有効な作業名が何件残っても列挙順によらず復旧先と次の採番が変わらないことを示します。

[Linux の公開拒否時の後処理](verification/lean/ReplicaPinnedCleanup.lean)では固定したディレクトリから子要素だけを削除します。最後の空ディレクトリ削除には名前の排他的な管理が必要です。

[最後のディレクトリ削除](verification/lean/ReplicaFinalDetach.lean)では、照合後に空ディレクトリへ差し替わると、その名前やメタデータが失われ得ることも示します。

[Linux の旧世代回収](verification/lean/ReplicaRetirement.lean)では公開前に旧ディレクトリを固定し、新世代と同じ場合は削除しません。回収に失敗すると旧データが残る場合があります。

[回収後の再起動](verification/lean/ReplicaRetireScan.lean)では旧世代の削除が途中でも公開済みの新世代を選択し、分類不能な項目があればエラーになることを示します。

[復旧根拠の保存](verification/lean/ReplicaLocalEvidence.lean)では旧世代の回収で他のディレクトリが変化しても新世代の読み取り根拠が維持されることを示します。

[旧世代回収後の復旧](verification/lean/ReplicaRetireRecovery.lean)ではログ・差分複製について再起動時の選択から多数決、復号、CTL安全性まで接続しています。

[マニフェストの観測](verification/lean/ReplicaManifestRows.lean)では正常なファイルの長さと内容から多数決の入力を導き、分割読み取りと一致することを示します。

[ディスク上のマニフェスト](verification/lean/ReplicaDiskRows.lean)では安定したファイル識別を前提に、正常な読み取りの根拠をスロット書き込みから導きます。

[書き込みとコールバックの整合性](verification/lean/ReplicaDiskCallbacks.lean)では同じディスク書き込みからキャッシュ状態とエラー分類を導きます。

[公開済みディスクの復旧](verification/lean/ReplicaPublishedDiskCTL.lean)ではログ・差分複製の同一の公開成功から、キャッシュ更新・多数決の入力・回収後のCTL復旧を導きます。

[公開結果不明の判定](verification/lean/ReplicaUncertainCallbacks.lean)では、名前変更後の親ディレクトリ検証または同期失敗と、再利用を禁止する状態を導きます。

[結果不明時のディスク復旧](verification/lean/ReplicaUncertainDiskCTL.lean)ではログ・差分複製について、同一の公開処理から再起動時に新世代が残る場合と残らない場合を検証します。

[復旧先の特定](verification/lean/ReplicaRestartChoice.lean)では新世代が残ればその世代、残らなければ直前のキャッシュと同じ世代が選ばれることを示します。

[初回作成](verification/lean/ReplicaFirstCreate.lean)では走査成功かつ世代なしの場合だけ再作成を許します。Unix のプロセス終了試験で4方式・2種類の複製数を確認しています。

[初回公開の同期処理](verification/lean/ReplicaFirstBarrier.lean)では名前変更と同期の結果を再試行条件に接続し、各スロットの書き込み内容を検証します。

[初回作成中のクラッシュ](verification/lean/ReplicaFirstPrefix.lean)では部分書き込みが非公開のまま残り、公開された場合に全スロットが完全であることを示します。

[再試行時の書き込み先](verification/lean/ReplicaFreshRetry.lean)では同期失敗で残ったスロットを上書きせず、空き領域だけを使うことを示します。

[初回作成時の多数決](verification/lean/ReplicaFirstVote.lean)では処理の完了を仮定せず、公開された世代の長さ・内容の多数決と封筒の復号を証明します。

[多数決の障害上限](verification/lean/ReplicaLocalVote.lean)を対象世代のスロットに限定しました。無関係なファイルの内容が変わらないという仮定は不要です。

[遅延書き込み](verification/lean/ReplicaLateWrites.lean)では保持された旧ファイルへの書き込みが再試行で新規作成したスロットに影響しないことを示します。

[名前の再利用](verification/lean/ReplicaObjectReuse.lean)では、同じ起動中に削除したファイルへの遅延書き込みと、同名で再作成したファイルへの書き込みを区別します。

[ディレクトリの巻き戻り](verification/lean/ReplicaBindingCrash.lean)では、同期後の中間状態も復旧候補に含め、別の名前の変更が保護対象の参照先を変えないことを証明しました。

[公開前の同期](verification/lean/ReplicaStageHistory.lean)では、抽出した公開処理からステージの同期成功を導き、復旧後の初回世代の多数決につなげました。

[親とステージの復旧履歴](verification/lean/ReplicaParentHistory.lean)を一つの公開処理から導き、親の名前と各スロットを同じ復旧時点で扱います。

[ディスク公開から復旧まで](verification/lean/ReplicaDiskHistory.lean)では、初回作成の公開成功・結果不明の両方で、同じ書き込み実行から復旧段階と両ディレクトリの履歴を導きます。

[初回作成の失敗](verification/lean/ReplicaRejectedHistory.lean)では、排他的作成の競合や途中の書き込み失敗で公開されなかった場合に再試行できることを示しました。

[再試行の履歴](verification/lean/ReplicaRetryTrace.lean)から、複数回の失敗や削除を経た古いファイルへの書き込みが、再試行で作成したスロットを壊さないことを導きます。

[再試行の合間の遅延書き込み](verification/lean/ReplicaRetryTrace.lean)によって、使用中の名前や同じ入出力条件での次のスロットの成否が変わらないことを証明しました。

[公開処理の再実行](verification/lean/ReplicaRetryOutcome.lean)では、同じ入出力条件で使用中の内容だけが変わっても、公開成功・結果不明・拒否の判定が一致することを証明しました。

[初回作成後の再起動](verification/lean/ReplicaBootChoice.lean)では、再試行可能な空の公開領域と、多数決で内容を確認できる初回世代を区別します。

[初回作成を繰り返す場合](verification/lean/ReplicaBootEpoch.lean)も、公開世代が見えるのは最後の試行だけで、それ以前の再起動では公開領域が空だったことを証明しました。

[非公開ディレクトリの変更](verification/lean/ReplicaPrivateRetry.lean)では、作業用ディレクトリの増減や列挙順の変化が再試行の判定に影響しないことを示しました。

[障害を含む復旧媒体](verification/lean/ReplicaBootMedia.lean)では、3コピー中1個または5コピー中2個の故障を具体化し、正常なコピーのバイト列を容量検査から導きます。

[復旧候補の構成](verification/lean/ReplicaBootAlternatives.lean)では、同じ結果不明の実行から公開あり・なしの両方を構成し、同期成功時は公開された内容を確認します。

[公開実行の構成](verification/lean/ReplicaBootRun.lean)では、各スロットの書き込み成功と容量検査から、親の同期結果に応じた公開処理と復旧例を導きます。

[書き込みイベント](verification/lean/ReplicaBootEvents.lean)では、空の区間でイベントを消費せず、空でない各区間を一度で書いた場合の復旧を証明しました。

[短い書き込みからの復旧](verification/lean/ReplicaBootPartitions.lean)では、各コピーの名前・本文・末尾ごとに書き込みの分割や割り込み回数を変えても復旧できることを証明しました。

[書き込み失敗](verification/lean/ReplicaBootFailure.lean)では、最初のコピーの本文途中でゼロバイト書き込みやエラーが発生したとき、非公開で残るバイト列と公開拒否を証明しました。

[分割書き込みの途中失敗](verification/lean/ReplicaChunkFailure.lean)では、名前・本文・末尾の各区間で失敗したときに残るバイト列を特定しました。

[任意のコピーでの失敗](verification/lean/ReplicaAnyFailure.lean)では、最初に失敗した位置で公開処理が止まり、以降のスロットは未使用のまま再試行できることを示しました。

[スロットの同期失敗](verification/lean/ReplicaSyncFailure.lean)では、失敗位置まで全バイトを書き終えていても公開が拒否されることを証明しました。

[空きスロットへの再試行](verification/lean/ReplicaFreshStageRun.lean)では、書き込み先だけが空いていれば、ほかのデータを変更せずに公開と復旧ができることを示しました。

[残存データがある場合の再試行](verification/lean/ReplicaRetainedRetry.lean)では、コピー数が変わっても古い領域を変更せず新しい内容を復旧できることを示しました。

[公開拒否後の再走査](verification/lean/ReplicaRejectedRescan.lean)では親の参照だけで再試行を判定します。Unixテストでは各スロットの同期失敗を模擬し、後片付け前の終了後に再試行します。

[全体複製の起動時読み取り](verification/lean/ReplicaWholeBoot.lean)では、世代選択からサイズ投票、読み取り長の検査、多数決、封筒の検証までを合成し、元の本文と一致することを示しました。

[初回世代のCTL証明](verification/lean/ReplicaWholeBootCTL.lean)では、公開された全体複製から読み出した本文を復旧版と世代1のキャッシュに結び付けます。

[観測したコピーからの復旧](verification/lean/ReplicaObservedBootCTL.lean)では、初回世代が消えた場合と残った場合を区別し、同期失敗後の全体複製の再試行もCTL証明につなげました。

[第2世代の作成](verification/lean/ReplicaSecondBoot.lean)では、全体複製の初回読み取り結果から次の世代番号とコピー数を導き、選んだ複製単位に対応する名前を検証します。

[第2世代の公開後の再起動](verification/lean/ReplicaReopenCut.lean)では、結果不明のハンドルでの採番を禁止し、再走査後に第3世代へ進む場合と第2世代を再試行する場合を区別します。

[公開処理の分離](verification/lean/ReplicaPublicationFrame.lean)では、途中で拒否された場合も使用中のスロットが上書きされず、以前の世代の多数決が維持されることを示しました。

[第2世代からの復旧](verification/lean/ReplicaSecondFallback.lean)では、親ディレクトリに新しい名前が残らなかった場合に旧世代の本文を読み戻せることを示しました。

[故障箇所の変化](verification/lean/ReplicaChangingFaults.lean)では、最初に読む時と復旧時に異なるコピーが故障していても、各回に過半数が正常なら旧版を復元できることを証明しました。

[全体複製から全体複製への更新](verification/lean/ReplicaWholeSwitch.lean)では、親ディレクトリの復旧結果に応じて旧版・新版のどちらを読む場合もCTLの安全条件につなげました。

[任意の世代からの公開計画](verification/lean/ReplicaWholePlan.lean)では、現世代から次の番号と正規の名前を導き、u64の上限で採番が止まることを証明しました。

[現世代の不変条件](verification/lean/ReplicaWholeStep.lean)では、任意の世代で更新が成功しても旧版に戻っても、復旧後の世代を次の更新に使えることを示しました。

[任意世代のCTL証明](verification/lean/ReplicaWholeStepCTL.lean)では、復旧後の世代番号が変わらないか1増えることと、復旧した論理版の安全条件を別々に示しました。

[全体複製の反復証明](verification/lean/ReplicaWholeTrace.lean)では、任意回数の更新と復旧後の世代番号が、開始番号に復旧時に残った公開の回数を足した値になることを示しました。上限では新たに採番できません。

[容量検査付きの反復証明](verification/lean/ReplicaCheckedTrace.lean)では、更新後に読み取り可能な入力を実際に構成し、3コピー中1個または5コピー中2個の故障があっても本文を復元します。

[反復時のCTL復旧](verification/lean/ReplicaWholeTraceCTL.lean)では、各回の読み取りと安全条件を確認し、最終的な復旧版が開始版より前に戻らないことを示しました。

[公開時の遷移](verification/lean/ReplicaPhasePath.lean)では、固定した開始状態から公開結果ごとの確定版と再起動経路を導きます。

[復旧履歴の接続](verification/lean/ReplicaLinkedHistory.lean)では、初期状態と各回の固定操作からCTL履歴を構成します。最後の読み取りには次の固定操作を仮定しません。

[デコード結果の引き継ぎ](verification/lean/ReplicaCodecCarry.lean)では、再起動後のメタデータと復旧した本体の世代番号を証明します。

[復旧対象の選択](verification/lean/ReplicaSelectedCodec.lean)では、親ディレクトリが旧版を指す場合、新版のデコードを仮定せずに旧版の復旧を証明します。

[復旧対象の反復検証](verification/lean/ReplicaSelectedTrace.lean)では、世代番号の上限到達も含め、開始版を下回らないことと世代番号の一致を示します。

[符号化した更新履歴](verification/lean/ReplicaEncodedTrace.lean)では、アプリ側の符号化と復号が往復できるという共通契約の下で、書き込みから復旧結果を導きます。

[親ディレクトリの復旧候補](verification/lean/ReplicaParentImages.lean)では、同一の書き込みから旧版と新版の両方に復旧する場合を検証します。

[親ディレクトリの同期処理](verification/lean/ReplicaParentBarrier.lean)では、新旧両方が復旧候補になる必要十分条件を証明し、Rust側で確認・同期エラーを注入します。

[名前変更時の復旧](verification/lean/ReplicaRenameError.lean)では、名前変更のシステムコールがエラーを返した場合は SaveOutcomeUnknown とします。再試行前に開き直して世代を確認してください。変更が反映されなかった場合は非公開の作業ディレクトリが残ることがあります。

[公開エラーの状態遷移](verification/lean/ReplicaLatchedDisk.lean)をRustから抽出し、名前変更の結果が不明なときに追加の機器操作を止め、新旧両方の復旧候補をCTLで検証しました。

[全公開結果の検証](verification/lean/ReplicaReplyProjection.lean)では、拒否・結果不明・成功の各経路で、抽出したエラー処理をCTLの復旧証明に接続しました。

[公開処理の全域性](verification/lean/ReplicaTotalPublish.lean)では、計画ができれば、書き込み失敗を含む全てのモデル入力でトレーラーと公開結果が得られることを証明しました。

[計画から復旧まで](verification/lean/ReplicaPlannedRead.lean)では、全体複製の次の計画を読み取りから導き、世代番号が上限に達した場合も旧版を読み出せることを証明しました。

[ディレクトリ走査](verification/lean/ReplicaDirectoryWalk.lean)では、全件列挙後の世代選択とCTL復旧を接続し、途中でエラーが通知された場合に走査結果を採用しないことを証明しました。

[再オープンの反復](verification/lean/ReplicaRootSync.lean)では、次の更新までにディレクトリ同期や列挙が繰り返し失敗しても復旧候補が安全であることを示します。特定の親が維持される保証は同期の実効性に依存します。

[オープン時のエラー](verification/lean/ReplicaAcquireProbe.lean)では、メタデータ取得に失敗した場合に部分的な走査結果や新規作成を許さないことを示します。同期の再試行だけでは永続化を保証しません。

[Linuxでの復旧走査](verification/lean/ReplicaPinnedScan.lean)では、同期したディレクトリを基準に列挙と属性確認を行い、ルートやロックの差し替えを検出するとオープンを中止します。

[ルートの保持](verification/lean/ReplicaHeldRoot.lean)により、Linuxではオープン時に同期したディレクトリを保持し、読み取りや公開時にルートやロックの不一致を検出すると処理を中止します。

[作業ディレクトリの確保](verification/lean/ReplicaStageAt.lean)では、Linuxで保持中のディレクトリを基準に作成し、既存の名前を避けます。32回連続で衝突した場合はエラーを返します。

[作業領域の検査](verification/lean/ReplicaStageGate.lean)では、Linuxで同じデバイス上にある空のディレクトリを使い、実効ユーザーの所有と権限ビット0700を確認します。これらを表現できないファイルシステムでは公開が拒否される場合があります。

[作業領域の検査の抽出](verification/lean/ReplicaStatBridge.lean)では、Linuxで使うデバイス・inode・権限・ドット項目の判定をRustから抽出し、復旧証明に接続しました。

[作業領域の検索](verification/lean/ReplicaStageLookup.lean)では、列挙結果からマニフェストが存在しないことを導き、列挙エラー時に処理を中止することを示しました。

[同一性の検査](verification/lean/ReplicaIdentityChecks.lean)では、ルートとロックの照合をCTL復旧に接続し、許可された旧版の回収が現行ディレクトリを保つことを証明しました。

[旧版の部分回収](verification/lean/ReplicaSweepLoop.lean)では、列挙失敗、削除の反映有無、最後の名前照合をモデル化し、現行版の復旧証明に接続しました。

[作業領域の後始末](verification/lean/ReplicaFinishLoop.lean)では、公開結果から削除の可否を導出し、結果不明のときに復旧候補を維持することを証明しました。

[初回公開の拒否](verification/lean/ReplicaRejectLoop.lean)では、後始末後に非公開の作業ディレクトリが再出現しても、新規作成の判定を妨げないことを示します。

[作業ディレクトリの確保](verification/lean/ReplicaStageRetry.lean)では最大32回の試行で最初の空き名を選びます。検証失敗で残った非公開ディレクトリは復旧版の選択に影響しません。

[作業先の識別とCTL](verification/lean/ReplicaBoundPin.lean)では、確保成功から抽出済みの検証処理を経て、書き込み先が現行世代とは異なることを導き、復旧保証につなげています。

[マニフェストの検索](verification/lean/ReplicaManifestNames.lean)では、欠損や長い別名のファイルがあっても、番号付きファイルから投票用の行を順番どおりに取得できることを証明しました。

[スロット名の十進表記](verification/lean/ReplicaDecimalSlots.lean)から直接検索と復旧を接続し、3重・5重複製のどちらでも部品ファイルとの名前の衝突がないことを示しました。

[部品ファイルの名前](verification/lean/ReplicaPartKeys.lean)から任意の部品番号と0〜4のスロットを一意に識別し、順序に依存せず欠損を判別できることを証明しました。

[部品ファイルの読み取り](verification/lean/ReplicaNamedRead.lean)では、申告サイズと実際の読み取り長を独立に検査し、失敗したスロットも投票の母数に残ることを証明しました。

[部品ごとの障害上限](verification/lean/ReplicaNamedBudget.lean)と書き込み成功、正常なスロットの応答から、復元に必要な得票数を導出しました。

[複数部品の再生](verification/lean/ReplicaNamedChain.lean)では、同じディレクトリから部品を順に読み、正常なログ・差分履歴の最新バイト列に復元できることを証明しました。

[書き込みと部品の対応](verification/lean/ReplicaNamedWriter.lean)では、書き込み履歴とスロット処理の成功から復元対象の履歴と部品列を導出します。

[マニフェストからの復元](verification/lean/ReplicaNamedFull.lean)では、多数決で得た記述子から部品を名前で読み、記述子の仮スロット値に復元結果が依存しないことを示しました。

[inodeからの部品復元](verification/lean/ReplicaNamedInode.lean)では、書き込み成功と正常なinodeへの配置、部品ごとの障害上限から保持条件を導出しました。

[非公開領域への書き込み中断](verification/lean/ReplicaNamedPrefix.lean)では、選択された旧世代の部品データが途中のどの段階でも保持されることを示しました。

[公開前の再起動](verification/lean/ReplicaNamedScan.lean)では、列挙で選んだ最新の公開世代を、世代名付きのマニフェスト投票と部品復元につなげました。

[公開途中の停止とCTL](verification/lean/ReplicaNamedCut.lean)では、停止時点に応じて旧世代か新世代を選び、選択した部品の読み取りを復旧不変条件に接続しました。

[復旧フォルダの選択](verification/lean/ReplicaFolderScan.lean)では、世代の列挙とフォルダの取得を同じディレクトリ状態から導出しました。

[選択したフォルダからの復旧](verification/lean/ReplicaFolderIO.lean)では、マニフェストの投票と部品の取得に同じフォルダを使い、復元結果をCTLの保証に接続しました。

[部品の配置](verification/lean/ReplicaBlockNames.lean)では、書き込み手順から各スロットのinodeと保存済みフレーム列を導出しました。

[部品書き込みからCTLまで](verification/lean/ReplicaBlockCTL.lean)では、同じ書き込み履歴から編集の成功、配置、後続処理で保護するinode集合を導出します。

[前回保存した状態の復元](verification/lean/ReplicaNamedPrior.lean)では、同じマニフェストの投票結果から次回更新用のヘッダー、部品、現在のバイト列を復元します。

[復元後の更新](verification/lean/ReplicaNamedAdvance.lean)では、前回の復元結果から次の編集列と由来を導出し、書き込み手順が成功した場合の抽出済みループの結果を証明しました。

[複数回の更新と復元](verification/lean/ReplicaNamedRounds.lean)では、成功した各更新後に全体の読み戻しと次回更新に使う状態が一致することを帰納的に証明しました。

[公開とクラッシュの反復](verification/lean/ReplicaNamedCrash.lean)では、復旧世代が最後に確定した世代を下回らず、読み戻しと次回更新の内容が一致することを示しました。

[公開前の中断](verification/lean/ReplicaHiddenRound.lean)では、部分書き込みや非公開名の追加・削除後も、同じ公開世代を読み戻して次の更新に使えることを証明しました。

[部品障害の変化](verification/lean/ReplicaRoundMask.lean)では、公開世代の復元に使う故障位置と応答を、部品ごとの上限内で変更できることを示しました。

[更新中断と故障位置の変化](verification/lean/ReplicaHiddenMask.lean)では、再起動ごとに部品の故障位置や応答が変わっても、上限内なら復旧結果が保たれることを示しました。

[マニフェストの再投票](verification/lean/ReplicaRevote.lean)では、同じ計画への再投票と部品障害の観測をどちらの順で行っても復旧履歴が保たれることを示しました。

[共通の障害観測](verification/lean/ReplicaSharedMask.lean)では、同じinode状態と故障集合からマニフェストの再投票と部品読み取りを導出しました。

[マニフェスト領域の分離](verification/lean/ReplicaManifestFrame.lean)では、割り当て範囲内の書き込みが参照中の部品に影響しないことを証明しました。

[公開したマニフェストの書き込み](verification/lean/ReplicaPutSource.lean)では、部品の割り当て履歴と同じ公開処理から、保存済みマニフェストと復旧履歴の対応を導出しました。

[マニフェストの投票](verification/lean/ReplicaSharedMask.lean)では、更新先の投票結果を入力せず、受理された書き込みと故障数の上限から読み取り成功を導きます。

[更新先の構築](verification/lean/ReplicaBootstrap.lean)では、公開が確認できた場合の投票結果と復旧履歴を同じ書き込みから導出します。

[公開後の再起動証明](verification/lean/ReplicaBootstrap.lean)では、前版の読み取りと世代の増加を履歴から導き、確定版以降で全バイトが一致することを示します。

[更新データ生成](verification/lean/ReplicaBootstrap.lean)では、復旧した前版と新しいバイト列から更新リストの存在と一意性を証明しました。

[チェックサムの書き込み](verification/lean/ReplicaBootstrap.lean)では、公開処理と保存イメージに同じ4バイトが使われることを証明しました。

[世代ヘッダー](verification/lean/ReplicaBootstrap.lean)は、世代番号・複製方針・複製単位から導出します。

[公開時の容量検査](verification/lean/ReplicaBootstrap.lean)から、復旧対象のマニフェストが読み取り上限に収まることを導出します。

[公開結果ごとの復旧](verification/lean/ReplicaAllCuts.lean)では、拒否・結果不明・公開成功の各場合に、再起動後の読み取り結果を導きます。

[世代割り当て](verification/lean/ReplicaAllCuts.lean)では、番号の上限到達と結果不明後の再オープン要求も扱います。

[リンクされた部品の読み取り](verification/lean/ReplicaComputedLoads.lean)では、旧ファイルの内容とI/O結果から読み取り値を導出します。

[読み取りと復旧の接続](verification/lean/ReplicaComputedLoads.lean)では、固定したページ配置と開始状態から公開結果ごとの復旧を証明します。

[部品書き込みと復旧](verification/lean/ReplicaEmitGate.lean)では、公開が確認できた場合の部品書き込み手順を更新リストの出力処理から導出します。

[全体の故障数による判定](verification/lean/ReplicaGlobalCuts.lean)では、各部品内の複製先の重複がないことを証明し、共通の故障数上限から各部品の条件を導きます。

[マニフェストの組み立て](verification/lean/ReplicaEmittedPlan.lean)では、各項目の全5フィールドと、途中失敗時に記録される範囲を検証します。

[変換と復旧](verification/lean/ReplicaCodecCuts.lean)では、部品出力またはマニフェストの変換に失敗した場合に公開が拒否されることを示します。JSON変換自体の正しさは前提です。

[再起動のCTL証明](verification/lean/ReplicaReopenedCTL.lean)では、復旧した版とバイト列の整合性を再起動ごとに検証します。

[公開処理とCTL](verification/lean/ReplicaCodecCTL.lean)では、各実行結果から復旧先への遷移を導き、任意回数の有限な復旧経路を合成します。

[更新要求の結果](verification/lean/ReplicaDriver.lean)では、世代番号の枯渇も含め、観測できる結果が一意に定まることを証明します。

[有限の更新要求列](verification/lean/ReplicaProgram.lean)から復旧履歴を構成し、途中の各復旧時点から後続の全時点までの安全性を示します。

[保存後のディスク像](verification/lean/ReplicaBootstrap.lean)には新しいマニフェストを含め、割り当て開始位置より前の内容が変わらないことを証明します。

[更新間のディスク引き継ぎ](verification/lean/ReplicaCarry.lean)では、旧版の削除前に同じ保存領域上で旧版と新版の両方が成立することを示します。

[公開処理と保存領域](verification/lean/ReplicaPhysicalStep.lean)では、同じ更新から復旧先のディスク像とCTL経路を導きます。

[ディスク引き継ぎの反復](verification/lean/ReplicaDiskProgram.lean)では、直前のディスク像から各要求を構成し、保護範囲の内容とCTL安全性を引き継ぎます。

[保護対象の列挙](verification/lean/ReplicaCarry.lean)では、参照中の部品とマニフェストの保存先だけを保護すれば読み取り結果が保たれることを示します。

[保存領域の再利用モデル](verification/lean/ReplicaRecycle.lean)では、保持中の全版が参照する保存先を保護し、変更途中でも各版の復旧条件が保たれることを示します。

[保護解除の条件](verification/lean/ReplicaRelease.lean)では、実際に削除されたディレクトリの識別子と復旧後の世代一覧を確認します。

[旧版の削除と再利用](verification/lean/ReplicaPinCut.lean)では、保護解除後も他の版が共有する保存先を再利用せず、変更途中の復旧条件を保ちます。

[保持中の版の管理](verification/lean/ReplicaInventory.lean)では、公開や再利用のたびに各版の保存内容との一致を引き継ぎます。

[更新・削除・再利用の反復](verification/lean/ReplicaBatch.lean)では、削除処理でエラーが発生した場合も旧版を保護し、任意の有限回の操作で復旧条件を維持します。

[保護解除の再判定](verification/lean/ReplicaLedger.lean)では、削除待ちの版と外部の読み手を区別し、条件を満たした削除待ちの項目だけを解除します。

[保護解除の反復](verification/lean/ReplicaLedgerRun.lean)では、更新・削除の再判定・再利用を繰り返しても、登録済みの読み手が参照する内容を保ちます。

[公開結果の管理](verification/lean/ReplicaCacheLatch.lean)では、結果不明の場合に既存ハンドルで次の世代割り当てが禁止されることを示します。

[結果不明後の復旧](verification/lean/ReplicaLatchRead.lean)では、既存ハンドルでの読み書きの制限と、再オープン後に読み取れる内容を区別します。

[公開処理の内部状態](verification/lean/ReplicaExactLatch.lean)では、名前変更の応答消失、親ディレクトリ同期失敗、旧版削除失敗を区別します。

[公開処理の戻り値と復旧](verification/lean/ReplicaRawCTL.lean)では、旧版の削除に失敗しても公開済みの新版を利用できることを検証します。

[全観測履歴の安全性](verification/lean/ReplicaUniversal.lean)では、モデルの条件を満たす任意の有限履歴について、復旧版と確定版の下限が後退しないことを証明します。

[全実行履歴の検証](verification/lean/ReplicaAllLedger.lean)では、途中の各時点で読み手の参照内容とCTL安全性を確認し、削除待ち件数の増加に上限を示します。

[公開エラーの発生箇所](verification/lean/ReplicaTaggedLatch.lean)では、名前変更の応答消失と親ディレクトリの同期失敗を区別します。

[エラー履歴](verification/lean/ReplicaTaggedTrace.lean)では、各更新で失敗した操作と復旧条件を照合し、世代番号の枯渇も区別します。

[複製ハンドルの検証](verification/lean/ReplicaHandleAdapter.lean)では、応答の分類、公開結果が不明な場合の再利用禁止、復旧後の読み取りを証明しました。結果不明を表すエラーが直接識別できることは前提です。

[ハンドルの反復検証](verification/lean/ReplicaHandleTrace.lean)では、再オープンを伴う任意の有限実行で各公開の再利用判定と読み取りの安全性を証明し、世代番号の上限到達を区別しました。

[再試行の検証](verification/lean/ReplicaBlockedRetry.lean)では、エラー内部の直接識別への依存を解消しました。公開結果が不明な場合、再オープンまでは読み取り・書き込み・修復を拒否します。

[型付きエラーの検証](verification/lean/ReplicaDecodedFailure.lean)では、Rustから抽出した判定処理がエラーの内容を保持し、その内容に依存せず公開結果を分類することを証明しました。

[公開時の各処理の検証](verification/lean/ReplicaBarrierAdapter.lean)では、準備から旧世代の削除まで、各段階で抽出済みのエラー判定を使っても復旧履歴と再利用判定が一致することを示しました。

[障害箇所の検証](verification/lean/ReplicaFailureSite.lean)では、名前変更前の拒否と、名前変更・親ディレクトリの検証・同期時の結果不明を区別します。旧世代の削除失敗でも新版の確定は維持されます。

[公開経路の検証](verification/lean/ReplicaCallPath.lean)では、事前確認の失敗時と名前変更の応答喪失時に、親ディレクトリの同期処理へ進まないことを証明しました。

[障害経路と復旧内容](verification/lean/ReplicaPathImage.lean)では、名前変更が成立しなかった場合と成立後の応答喪失を区別し、領域再利用後の復旧先から読み出せる内容を証明しました。

[二つの復旧結果の検証](verification/lean/ReplicaPairedImages.lean)では、同じ更新要求に同じ結果不明の応答が返った場合でも、名前変更の永続化状況に応じて旧版と新版の両方が復旧候補になることを示しました。

[復旧時の世代選択](verification/lean/ReplicaImageGeneration.lean)では、更新前後の内容が同一でも、完全なディレクトリ列挙から旧世代と次世代を区別できることを証明しました。

[復旧先の列挙](verification/lean/ReplicaImageListing.lean)では、モデルの復旧先からメタデータを構成し、すべての列挙順で同じ世代が選ばれることを証明しました。

[列挙エラーの検証](verification/lean/ReplicaListingError.lean)では、走査中にエラーが報告された場合に途中の候補を採用せず、再試行時には最後の完全な列挙から世代を選ぶことを示しました。

[エラーのない列挙中断](verification/lean/ReplicaSilentEOF.lean)では、最新世代を見落として旧版を選ぶ場合があります。報告されたエラーとは違い、列挙結果だけでは欠落を検知できません。

### 古い世代への復帰を拒否する

同じストアについて独立に保存した正の世代番号を `ReplicatedBytes::open_at_least(path, minimum)?` に渡します。選ばれた世代が下限未満なら、データを読む前に `StaleGeneration` を原因とする `InvalidData` を返します。候補がない場合も失敗します。通常の `open` の下限は1です。下限自体が古い場合、その下限以上への巻き戻りは検出できません。[証明と制約](verification/lean/ReplicaGenerationFloor.lean)

[過去の観測値の検証](verification/lean/ReplicaExecutionFloor.lean)では、同じ実行履歴の任意の2時点で、先に観測した世代番号を下限にしても後の完全な列挙が最新世代を返すことを証明しました。

[再オープンの判定](verification/lean/ReplicaOpenDecision.lean)では、候補なし・下限未満・受理の分岐をRustから抽出し、受理した世代の複製方式と配置情報が保持されることを証明しました。

[再オープンと読み取り](verification/lean/ReplicaOpenRead.lean)では、完全な列挙から復旧データの読み取りまでを接続し、モデル上で読み取り失敗時に旧世代へ切り替えないことを証明しました。

[物理配置からの再オープン](verification/lean/ReplicaPhysicalReopen.lean)では、最後のディスクモデルからマニフェストの多数決をやり直し、一部のコピーが破損していても選択した世代を読み出せることを証明しました。

[障害箇所の統合](verification/lean/ReplicaSplicedMask.lean)では、既存のデータ部分の観測と新たなマニフェスト障害を同じディスク上の障害一覧にまとめても、復旧内容が変わらないことを証明しました。

[復旧時の新たな障害](verification/lean/ReplicaRenewable.lean)では、更新後の実行モデルでデータ部分とマニフェストの双方に新たな障害が起きても、各複製群で過半数が健全なら読み出せることを示しました。

[障害箇所が変化する反復読み取り](verification/lean/ReplicaReobserve.lean)では、同じ保存データを読み直すたびに障害箇所が変わっても、各回の障害が少数なら同じ世代と内容を維持できることを示しました。上限を超える累積破損は対象外です。

[更新と障害観測の混在](verification/lean/ReplicaInterleaved.lean)では、公開・領域再利用・障害箇所の変化を任意の有限順序で繰り返しても、読み取り中の版が保護されることを証明しました。

[読み取り障害の累積](verification/lean/ReplicaCumulative.lean)では、同じ保存データ上で障害箇所が増え続ける場合、最後まで各複製群の過半数が健全なら、途中のどの時点でも復旧できることを証明しました。

[保存済みデータの破損](verification/lean/ReplicaDamagedBytes.lean)では、各複製群で変更対象が少数なら、内容の置換や消失の途中でも読み出せることを証明しました。Rustでも破損・切り詰め・削除のたびに再オープンを確認しました。

[共有ディスクの破損](verification/lean/ReplicaPinnedDamage.lean)では、同じ破損後のバイト列から現行版と保護中の版を読み出せることを、各版の障害数の上限と再観測可能性を条件に証明しました。

[破損したファイル数の上限](verification/lean/ReplicaDistinctBudget.lean)では、同じinodeへの反復破損を1件と数え、複数世代がそのinodeを共有する場合も各複製群の障害数を導出しました。

[混在実行中の破損](verification/lean/ReplicaMixedDamage.lean)では、初期版を保護し、更新と再観測を組み合わせた各実行段階で同じ破損後のディスクから初期版と現行版を読み出せる条件を証明しました。

[破損後の更新](verification/lean/ReplicaVisibleDisk.lean)では、破損後のバイト列を再利用判定に使い、新版が公開された場合の復旧を証明しました。Rustでも破損した再利用候補が置き換わることを確認しました。

[破損後の更新結果](verification/lean/ReplicaDamagedStep.lean)では、公開失敗・結果不明・世代番号の上限到達を含め、保護対象の版が後退せず、正しい内容を読み出せることを示しました。

[破損と公開の反復](verification/lean/ReplicaDamageTrace.lean)では、許容範囲内の破損と公開を任意の有限回繰り返しても、各段階で復旧保証が保たれることを証明しています。

[バイト変更の再生](verification/lean/ReplicaDamageFrame.lean)では、初期の割り当て上限未満の最終内容が、破損履歴を順に適用した結果と一致することを示します。旧版の可読性には別途累積破損の上限が必要です。

[保持した旧版の復旧](verification/lean/ReplicaLifetimePin.lean)では、初期破損とその後の破損の累積が旧版の許容範囲内なら、最終時点のディスクモデルから旧版を読めることを証明しています。

[破損途中の旧版読み取り](verification/lean/ReplicaPinPrefixes.lean)では、生涯の破損上限から各段階と破損バッチ途中の読み取り保証を導出します。

[マニフェスト消失の限界](verification/lean/ReplicaPinThreshold.lean)では、3個中先頭2個、または5個中先頭3個を消失させると、保持した版の多数決読み取りが成立しないことを示します。

[保証できる破損数の厳密な上限](verification/lean/ReplicaPinMinimum.lean)は、独立スロットを持つ正常な保護領域で3複製なら1か所、5複製なら2か所です。同じ場所への繰り返し変更は1か所と数えます。

[途中で保持した版](verification/lean/ReplicaHeldSuffix.lean)についても、保持時点までの破損を含む累積上限から、その後の読み取りと最終状態のCTL保証を導出しました。

[破損範囲の限定](verification/lean/ReplicaRowScope.lean)により、読み取り対象のデータ行とマニフェスト行に属さない場所の破損を集計から除外できます。

[修復後の読み取り](verification/lean/ReplicaEndpointRepair.lean)では、保持した版が参照する領域のうち、観測時点で元の内容と異なる場所だけで復旧条件を判定できます。

[修復中断の証明](verification/lean/ReplicaRepairCuts.lean)では、正常な内容を供給できる場合の修復を扱います。行ごとの許容範囲内で、破損済みの場所への書き込みが途中で途切れても読み取りが維持されます。

[修復元の選択](verification/lean/ReplicaRepairSource.lean)では、元の内容が同じ複製行で過半数が正常なら、抽出した多数決処理が指す実データが元のバイト列と一致することを証明しました。

[修復時の再公開](verification/lean/ReplicaRepairPublish.lean)では、読み取った内容を再公開する際のデータ一致を証明しました。Rustは新世代を公開します。既存スロットへの修復書き込みは別の数学モデルです。

[履歴参照の判定](verification/lean/ReplicaPriorGate.lean)をRustから抽出し、修復時は旧履歴を参照せず、ログ・差分方式では全内容を一つの部品として出力するモデルを検証しました。

[修復時のステージング](verification/lean/ReplicaFreshStage.lean)では、ログ・差分の全内容出力と新世代のマニフェスト生成がステージ判定にどう反映されるかを証明しました。

[修復後の新世代](verification/lean/ReplicaFreshReady.lean)では、旧履歴の読み出しを前提とせず、全内容の出力と部品の配置から読み取り可能な状態を導出しました。

[修復後の再起動](verification/lean/ReplicaFreshCTL.lean)では、公開された新世代が読み取れる場合と、公開されず旧版に戻る場合を区別し、修復前の版を下回らないCTL条件を証明しました。

[修復時の多数決](verification/lean/ReplicaFreshVote.lean)では、配置済みの部品とマニフェストの書き込み結果から、復号結果と読み取り可能な版を導出します。

[物理配置からの復旧](verification/lean/ReplicaFreshRecovery.lean)では、公開された版の読み取り可能性を前提から外し、部品の配置・多数決・再起動をCTL条件に接続しました。

[破損状態からの修復](verification/lean/ReplicaDamagedRepair.lean)では、読み取った内容を新世代の入力として使い、世代番号の上限に達した場合も旧版の読み取りとCTL保証を維持します。

[修復バッファの長さ](verification/lean/ReplicaDamagedRepair.lean)は書き込み履歴から導出できるため、修復時に別途仮定する必要がなくなりました。

[修復の確定記録](verification/lean/ReplicaRepairLedger.lean)では、結果不明の公開後に新しい版が見えても、利用者に成功を返した最後の版だけを確定記録に残すことを証明しました。

[修復結果の一意性](verification/lean/ReplicaRepairUnique.lean)では、同じ障害条件での応答・世代一覧・選択世代の一致と、成功応答の履歴だけで確定記録が決まることを証明しました。

[修復の反復](verification/lean/ReplicaRepairSchedule.lean)では、復旧状態と応答履歴を参照する任意の有限な方針列に対し、各回で元の内容を読めてCTL保証を保つ実行が存在することを証明しました。

[修復後のディスクイメージ](verification/lean/ReplicaFreshVote.lean)は部品とマニフェストの書き込み結果に一致し、新規割り当て開始位置より前のバイト列を保持します。

[公開後の修復イメージ](verification/lean/ReplicaFreshRecovery.lean)から、後続の破損や再起動を検証できる状態を再構成しました。

[ディスク状態を引き継ぐ反復修復](verification/lean/ReplicaRepairCarry.lean)では、修復を任意回繰り返しても旧版の保護領域と読み取り、確定記録の上限、CTL保証が維持されます。

[修復間の追加破損](verification/lean/ReplicaRepairFaults.lean)を組み込み、任意の有限回の破損と修復について、復旧内容・確定記録・CTL保証を検証しました。

[途中時点の復旧](verification/lean/ReplicaRepairResolved.lean)では、各操作後と破損バッチ途中について、その時点で残っている破損から旧版の読み取り条件を導出します。

[更新と修復の共通記録](verification/lean/ReplicaUpdateReceipt.lean)では、結果不明の更新が復旧時に見える場合も、読み取れる内容と成功応答を区別します。

[統合復旧証明](verification/lean/ReplicaUnifiedTrace.lean)では、通常更新・修復・破損を任意の順序で繰り返した場合の読み取り内容と、成功応答を返した版の下限を検証します。

[混合操作後の再オープン](verification/lean/ReplicaUnifiedOpen.lean)では、成功応答に基づく下限を使って最新の内容を読み取り、下限未満の世代を読み取り前に拒否できることを証明しました。

[観測済みの版を下限とする再起動](verification/lean/ReplicaUnifiedPrefix.lean)では、成功応答の記録より新しい版を途中で観測した場合にも、その後に同じ版番号で異なる内容が返らないことを証明しました。

[再試行時の世代番号](verification/lean/ReplicaGenerationReuse.lean)では、結果不明の更新・修復が復旧後に見えなかった場合に限り、直後の再試行で同じ番号が候補になることを証明しました。

[一時ディレクトリの変化](verification/lean/ReplicaPrivateOpen.lean)があっても、混合操作後の再起動で選択する世代と古い版の拒否判定が変わらないことを証明しました。

[メタデータ取得失敗](verification/lean/ReplicaProbeFailure.lean)があると読み取りを開始せず、公開世代名の対象がディレクトリでない場合にも拒否することを証明しました。

[メタデータ取得エラーの優先順位](verification/lean/ReplicaProbeCodes.lean)では、列挙順で最初のエラーが返され、読み取りを開始しないことを検証しました。

[遅延メタデータ走査](verification/lean/ReplicaLazyProbe.lean)では、最初に失敗した項目を取得した時点で走査が終了することを、抽出したループの反復数から証明しました。

[ディレクトリ列挙](verification/lean/ReplicaRawDirectory.lean)では、ナビゲーション項目を除外し、列挙エラーを検出した時点で走査が停止することを証明しました。

[ディレクトリ名の検証と復旧](verification/lean/ReplicaStrictDirectory.lean)では、正常な一覧の UTF-8 妥当性と、不正な名前で走査が停止することを証明しています。

[列挙エラーと不正な名前](verification/lean/ReplicaStrictDirectory.lean)がある場合、一覧が不完全でもモデル上は復元用データを読みません。

[復旧と古い世代の拒否](verification/lean/ReplicaRawSafety.lean)では、列挙や名前検証、必要なメタデータ取得に失敗した場合、一覧の完全性を仮定せずデータの読み取りを防げることを証明しています。

[復旧時の失敗条件](verification/lean/ReplicaRawSafety.lean)を名前のバイト列と列挙・メタデータ取得の結果から導出しました。

[列挙途中の無通知終了](verification/lean/ReplicaStrictPrefix.lean)でも、完全な列挙で選ばれる世代以上の下限があれば、それより古い世代を読みません。

[無通知終了と統合復旧](verification/lean/ReplicaStrictPrefix.lean)では、保存済み下限が復旧先の最新世代と一致し、正常な列挙部分を正しい一覧へ補完できれば、期待したバイト列を取得するかデータを一切読まないことを証明しました。

[最新世代の列挙条件](verification/lean/ReplicaHeadCoverage.lean)では、正しい一覧に補完できる正常な列挙部分について、保存済み下限が古くても最新世代の読み取りに成功する必要十分条件を示しました。

[最新世代の検出](verification/lean/ReplicaHeadCoverage.lean)を、実際の名前のバイト列とディレクトリ判定まで掘り下げました。重複やポリシー違反を許さない判定も証明に含めています。

[途中までの列挙](verification/lean/ReplicaPartialWalk.lean)から、未列挙の項目を数学モデル上で補い、将来の OS 応答を仮定せずに完全な一覧の選択結果を導きました。

[途中までの列挙と統合復旧](verification/lean/ReplicaPartialWalk.lean)では、将来の列挙成功を仮定せず、実際に取得した範囲でのエラーの有無と最新世代の観測から、正しい復旧の必要十分条件を導きました。

[列挙途中の安全条件](verification/lean/ReplicaWalkGap.lean)では、最新世代を観測した場合や、保存済み下限以上かつ最新世代未満の候補がない場合に、下限が古くても誤った世代を読まないことを証明しました。

[古い世代を選ぶ必要十分条件](verification/lean/ReplicaWalkGap.lean)は、列挙などのエラーがなく、最新世代を見落とし、かつ下限を満たす古い候補があることです。選択後にデータを読めるかは別に扱います。

[世代差の上限](verification/lean/ReplicaFloorSlack.lean)を、初期の上限とモデル内の順序付きイベントから導出しました。親ディレクトリ同期の結果不明を数え、更新成功の確認で上限をリセットします。

[確認履歴による世代差の上限](verification/lean/ReplicaFloorSlack.lean)は、内部の失敗種別を使わず、順序を保った成功確認の有無から計算できます。保存済み下限と確認履歴が同じ操作列に対応する必要があります。

[世代範囲の追跡](verification/lean/ReplicaReceiptWindow.lean)では、Rust の検証用カーネルを抽出し、順序どおりの確認情報から実際の世代を含む区間を維持することを証明しました。確認履歴の自動保存は含みません。

[世代範囲を使う復旧](verification/lean/ReplicaReceiptWindow.lean)では、最終的な上限を読み取りの下限に指定すると、途中までの列挙でも最新の内容を読むか読み取りを拒否することを示しました。上限が大きすぎると正常なデータも読めません。既定の動作は変えていません。

### 確認履歴を使った再オープン

`ReplicatedBytes::open_with_receipts(path, 7, &[Some(8), None])` は世代9だけを受け入れます。このストアで別途確認した正確な世代から開始し、修復や方式変更を含む公開試行ごとに、事前に `None` を永続化して成功時に確定世代で置き換えます。履歴の管理と再オープンは全書き込みと直列化してください。試行の記録漏れや開始世代の誤りがあると保証できません。最後の試行が世代を進めずに失敗した場合は世代8も拒否するため、履歴を確認してください。履歴の保存は呼び出し側で行います。

[確認情報の消失](verification/lean/ReplicaTrustedOpen.lean)で予約した項目が None のまま残っても、世代範囲は実際の世代を含みます。予約を削除せず、再試行には毎回新しい項目を用意してください。

[未使用の予約](verification/lean/ReplicaReservations.lean)は公開開始前のクラッシュでも None のまま残してください。末尾の未使用予約によって再オープンを拒否する場合があります。

[予約手順](verification/lean/ReplicaReservations.lean)では予約・公開・確認・クラッシュを繰り返しても、各時点で復旧に必要な予約関係を保てることを示しました。

[公開処理と予約履歴の統合モデル](verification/lean/ReplicaJointRun.lean)では、両履歴の対応を状態遷移から導出し、既存のすべてのディスク実行に対応する予約手順が存在することも証明しました。

[確認履歴ファイルの置換](verification/lean/ReplicaReservationFile.lean)では、短い書き込みや同期失敗を含め、モデル上で旧版か完全な新版だけが残ることを証明しました。

[予約・確認の保存失敗](verification/lean/ReplicaReservationFile.lean)を統合モデルに接続しました。予約保存の成功を確認できない場合は公開を開始できません。

[バイナリ確認履歴](verification/lean/ReplicaReceiptCodec.lean)は `receipt_codec::encode(&slots)` と `receipt_codec::decode(&bytes, max_slots)` で変換できます。ストアの識別、開始世代の保存、任意の破損に対する保護は別途必要です。

[確認履歴の形式検証](verification/lean/ReplicaReceiptCodec.lean)では、末尾が欠けたファイルを必ず拒否することを証明しました。別の正しい形式に変わる破損は検出できません。

[確認履歴の復旧](verification/lean/ReplicaWireRun.lean)では、バイナリ形式の予約・確認保存が繰り返し中断されても、各時点で復旧モデルに対応する履歴を読み戻せることを示しました。

`ReplicatedBytes::open_with_receipt_bytes(path, initial, &bytes, max_slots)` はストアへのアクセス前に[確認履歴の形式と件数上限](verification/lean/ReplicaWireRun.lean)を検査します。信頼できる履歴が必要な点は同じです。

[確認履歴の基本処理](verification/lean/ReplicaWireScalar.lean)では、Rust のタグ判定とバイト分解・結合を抽出し、件数制限と桁あふれ時の拒否を検証しました。

[確認履歴の変換と復旧](verification/lean/ReplicaWireLoop.lean)では、抽出した基本処理を組み合わせたモデルが、件数制限や途中切断を含め仕様と一致することを示しました。Rust の外側のループ自体は未抽出です。

[確認履歴のデコードループ](verification/lean/ReplicaWireCursor.lean)を Rust から抽出し、停止性と仕様との一致、出力追加に失敗した場合の中断をモデル化したカーソルの下で証明しました。

[デコード後の復旧判定](verification/lean/ReplicaCursorRecovery.lean)では、途中切断・出力確保失敗・件数上限超過のいずれでも、モデル上で復旧処理を呼び出さないことを証明しました。

[確認履歴の入力処理](verification/lean/ReplicaWireInput.lean)では、ヘッダー・タグ・8バイト整数の読み取りを抽出し、読み取った値と残りのバイト列が正しいことを証明しました。

[入力スライスから復旧までの証明](verification/lean/ReplicaSliceRecovery.lean)では、ループ継続時に残りバイト数と件数上限がともに減ること、失敗時の途中結果も含めてモデルと一致することを確認しました。

[確認履歴の出力検証](verification/lean/ReplicaVecOutput.lean)では、Aeneas の Vec.push モデルを使い、追加順序と件数上限がデコーダーの仕様に一致することを確認しました。メモリ確保の成否は外部入力です。

[Vector decoding and recovery](verification/lean/ReplicaVecRecovery.lean) separates receipt rejection from a completed scan without a payload read.

[Vec 出力から復旧までの証明](verification/lean/ReplicaVecRecovery.lean)では、メモリ確保の失敗・確認履歴の拒否・走査後の読み取り拒否・最新世代の取得を区別しました。

[復旧時のベクタ復号](verification/lean/ReplicaVecRecovery.lean)では、正常な履歴の末尾が確定済みなら、世代上限の一致を仮定せずに導出します。十分な予算、確保成功、最新世代を含むエラーのない列挙が必要です。

復号中のスロット追加と結果の返却をRustから抽出しました。復号失敗時に途中までのベクタを返さないことを証明しています。

復号時の `try_reserve` の戻り値をそのまま受け取る処理を抽出しました。失敗時はスロットを追加せず、元のエラーを呼び出し元へ返します。メモリ確保の内部動作は証明対象外です。

正当なファイル履歴では、確保失敗に対応するスロットが実際の入力に含まれ、位置が予算未満であることも証明しました。

確保失敗時は、それ以前の全スロットで確保に成功したことも証明しました。復旧成功の証明では、実際の入力に沿った確保成功だけを要求します。

[履歴のエンコード](verification/lean/ReplicaWireEncoder.lean)では、Rustのスロット走査、リトルエンディアン変換、ヘッダーと終端を検証しました。往復の証明には表現可能な出力長、十分な復号予算、メモリ確保の成功が必要です。

encodedOpenCTL では、復旧履歴から生成したバイト列を再オープン処理に直接渡し、CTLの復旧保証につなげました。

履歴ファイルの末尾が欠けると、復号はスロットを返さず、再オープンは本体の読み取り前に停止します。世代番号に終端と同じ値のバイトが含まれていても成立します。

[履歴の書き込み](verification/lean/ReplicaWireTransfer.lean)では、部分書き込みを復号拒否の証明に接続しました。全バイト転送後でもフラッシュに失敗すれば旧ファイルが残ります。

単一バッファでの保存が、既存の履歴モデルと同じ確定応答・復旧バイト列を返すことを証明しました。確定応答前の名前変更がクラッシュ後に残る場合も含みます。

履歴の予約・完了の応答を、書き込みイベントとクラッシュ時点から導出しました。予約の確定応答がなければ、本体と更新ログは変わりません。

[履歴コマンド](verification/lean/ReplicaReceiptCommand.lean)では予約後の更新・修復処理を導出し、障害時にも履歴との整合性が保たれることを証明しました。

空の履歴から始めた任意の有限コマンド列について、モデル上の実行が存在し、各実行のどのコマンド境界でも再オープンの保証が成立することを証明しました。

`receipt_codec::encode_bounded(&slots, max_bytes)` は出力用メモリを確保する前にサイズを検査します。指定予算と `isize::MAX` の小さい方を上限とし、ヘッダーと終端に3バイト、未確定枠に1バイト、確定枠に9バイトを数えます。上限超過時は `None` を返します。メモリ不足による確保失敗は対象外です。

[履歴のサイズ制限](verification/lean/ReplicaBudgetCommand.lean)では予約と完了に独立した予算を指定できます。完了時に上限を超えると、予約済みの未確定枠が残ります。

各コマンド境界の復旧証明では元の予算を保持しています。予約時のサイズ超過では本体も履歴ファイルも変更されません。

[履歴の再生](verification/lean/ReplicaReceiptReplayLoop.lean)では `open_with_receipts` が使う検証ループを証明しました。開始世代がゼロの場合や履歴の世代に矛盾がある場合は、ストアにアクセスする前に拒否します。開始世代と履歴自体の信頼性は引き続き前提です。
