# 順序写像のデータ構造

この文書は、`persist-collections` に実装した順序写像の意味、表現、不変条件、
性能上の狙い、参考文献との差を記録する。論文名に似た型名から、論文の完全な
アルゴリズムや性能保証まで実装済みだと誤解しないための設計資料でもある。

## 共通の数学的モデル

すべての型は、全順序集合 `K` から任意の集合 `V` への有限部分関数

\[
f: K \rightharpoonup V
\]

を表す。`K` に必要なのは全順序であり、`V` に順序制約はない。同じキーの追加は
値の置換、削除は定義域からの除去、反復はキーの昇順となる。

共通契約は [`FiniteOrderedMap`](../src/ordered_map.rs) で定義する。更新は入力を
書き換えず新しい版を返す。各版は内部節と値を `Arc` で共有し、どの版からも
参照されなくなった部分はRustの参照カウントにより解放される。この「永続」は
過去版を参照できるデータ構造上の性質であり、電源断後も残るという意味ではない。

## 実装一覧

| 公開型 | 中核表現 | 平衡・配置 | 主な用途 |
| --- | --- | --- | --- |
| `PersistentRedBlackTree` | 1要素1節の二分探索木 | 左傾赤黒木 | 決定的な基準実装 |
| `PersistentPaCTree` | 二分木と配列葉 | 重み比と葉ブロック | 少ない割り当てと版共有 |
| `PersistentZipZipTree` | 順位付き二分探索木 | キーから決める擬似乱択順位 | 挿入順に依存しない軽量な形 |
| `PersistentBPlusTree` | 多分岐内部節と配列葉 | ページ分割 | 範囲走査とページ指向の保存 |
| `PersistentBufferedTree` | 赤黒木バッファとB+木 | 閾値で一括反映 | 更新バッファの効果測定 |
| `PersistentPackedMemoryMap` | 隙間付き整列配列 | 密度に応じた局所再配置 | 連続走査と一括更新 |

## 永続B+木

実装: [`persistent_bplus_tree.rs`](../src/persistent_bplus_tree.rs)

- 分岐数は現在16。
- 内部節は各子の先頭キーを持ち、値は葉だけに置く。
- 追加は対象の葉から根までを複製し、あふれたページを分割する。
- 削除後の疎なページは許容し、`compacted` で保持版を密に再構築する。
- `restrict` と `Between` による範囲選択は、範囲より前の葉をすべて走査せず、該当部分木へ降りる。

検索・追加・削除の目標計算量は木の高さに対して対数時間である。値は共有されるため
`V: Clone` は不要だが、経路を作り直すためキーには `Clone` が必要となる。

B木の基礎はBayerとMcCreightの1972年の論文に由来する。現在の実装はメモリ上の
論理構造であり、STOC 2023の完全永続外部記憶木が扱う版識別子、外部ページI/O、
任意の過去版からの分岐更新までは含まない。

## 永続赤黒木

実装: [`persistent_red_black_tree.rs`](../src/persistent_red_black_tree.rs)

- 左へ傾く赤リンクで2-3木を表現する左傾赤黒木。
- 根から更新位置までを経路複製し、回転と色反転で平衡を回復する。
- 検索・追加・削除は最悪 `O(log n)`。
- 1要素ごとに節、左右リンク、色を持つため、配列葉を使う構造より割り当てが多い。

GuibasとSedgewickの赤黒木、およびSedgewickの左傾赤黒木を基礎とする。論文の
破壊的更新をそのまま使わず、各変更節を新しく作る純粋関数型表現にしている。

## PaC-tree中核

実装: [`persistent_pac_tree.rs`](../src/persistent_pac_tree.rs)

- 内部節は二分木、葉は現在16～32要素を目安にした整列配列。
- 左右の要素数が4倍を超える場合、部分木を再構築する。
- 小さい更新では経路だけを複製し、値は版間で共有する。
- `compacted` は全要素を密な葉へ詰め直す。

PLDI 2022のPaC-treeが示した「純粋関数型の二分木、ブロック化した葉、圧縮、
並列集合演算」という構成のうち、現在は木とブロック葉を実装している。論文の
差分符号化、汎用augmentation、joinベースの並列和・積・差、並列実行器は未実装。
そのため、論文に記載された容量比や並列性能をこの型へ直接適用してはならない。

## 永続Zip-zip木

実装: [`persistent_zip_zip_tree.rs`](../src/persistent_zip_zip_tree.rs)

- キーの安定ハッシュから2成分の順位を作り、その順位で木を平衡化する。
- 同じキー集合なら、追加順に関係なく同じ高さと形になる。
- ハッシュが十分分散する場合、検索・追加・削除は期待 `O(log n)`。
- `K` は `Ord` に加えて `Hash` を必要とする。

使用している安定ハッシュは形を再現するためのもので、暗号学的ハッシュではない。
論文の順位表現、強い履歴独立性、fat nodeによる部分永続化をそのまま再現したもの
ではない。現在は不変節の経路共有によって全ての保持版を読めるようにしている。

## バッファ付きB+木

実装: [`persistent_buffered_tree.rs`](../src/persistent_buffered_tree.rs)

- 更新を永続赤黒木へ一時的に保持し、既定64件でB+木へ一括反映する。
- 検索はバッファを先に確認し、なければB+木を検索する。
- `flushed` で任意の時点にバッファを空にした版を作れる。
- 反復と範囲走査は、基底と更新をマージした一時的な参照列を作る。

これはBε木へ進む前に一括反映の効果を測る**2層の比較実装**である。完全なBε木の
ように各内部節へ更新メッセージを持たせて段階的に子へ流す構造ではなく、同じI/O
計算量を保証しない。ESA 2025のバッファ付き部分永続外部記憶木も参考対象だが、
その幾何学的な版表現や外部記憶アルゴリズムはまだ実装していない。

## 永続Packed Memory Array

実装: [`persistent_packed_map.rs`](../src/persistent_packed_map.rs)

- 要素を隙間のある整列配列へ置く。
- 単件追加は、挿入位置を含む最小の十分疎な区間を選んで再配置する。
- 順位ディレクトリを使ってキーを二分探索する。
- `apply` に渡す `AssociateBatch` と `RemoveBatch` は最後に一度だけ全体を再配置する。

現在の永続版は更新ごとにスロット配列を複製する。値は共有するが、単件更新の
計算量と書き込み量は大きい。PPoPP 2024のCPMAは圧縮された可変配列に対する
並列一括処理であり、現在の型はその完全実装ではない。単件更新と一括更新の差を
測り、永続写像の主表現にPMAが適するかを判断する比較対象である。

## 保存層との境界

これらの型だけでは、電源断耐性、複数操作の原子的確定、プロセス間排他、ページの
再利用、チェックポイント、WALは提供しない。`DurableBPlusTree` は
追記式ページ、書き手ロック、二面Root Anchorによる安全な公開を提供し、
圧縮時は到達可能な木を別領域へ密に構築し、両Anchorの切り替え後に旧領域を
回収する。既定の `DurableDatabaseSystem` は同じ公開領域にSystem、Database、
名前付きCollectionのRootを別々に保存する。`DatabaseChange::ApplyToCollection` は
Collection固有の単件 `MapChange` を直接運ぶため、小規模更新では全件走査をせず、
対象Collectionの経路と、それを含む二つのRoot経路だけをコピーする。
`ApplyBatch` は単件変更を論理的に有限回合成し、変更された経路を一度のRoot更新で
公開する。途中の要素が失敗した場合は一つも公開しない。従来の
`WholeValueDurableDatabaseSystem` も同じ論理変更を受け取り、比較用に全体値を
保存する。データ構造は
「ある版の論理値」を表し、保存方式はその値またはrootをどのように確定するかを
担当する。この境界を崩さず、外部記憶版を追加する場合も別型または別バックエンドに
する。

### 異なる型のCollection

`HeterogeneousDatabaseSystem<T, N, C, P>` は、キー型・値型が異なるCollectionを
同じDatabaseに格納する。`C` は各Collection型をvariantとして持つ直和型であり、
`C::Change` も各型に許された変更の直和になる。`CollectionFamily` はvariantごとに
安定した `CollectionSchema { identity, version }`、閉じた変更、個別制約を定義する。
保存中のschemaと変更先schemaが一致しない変更は適用前に拒否し、適用後もschema不変性と
個別制約を再検査する。
Databaseの各要素は`CollectionInstance<C>`としてschemaの証拠を値と一緒に保存し、
読込時に証拠と復号後のvariantが一致しなければ拒否する。

`DatabaseConstraint<N, C>` はDatabase全体の制約を別に表す。名前とschemaの対応、
Collection間参照、主Collectionと索引の一致などはこちらに置く。一括変更では各変更後に
個別制約を検査し、最終候補に対して全体制約を検査する。このため、主データと索引を一括で
更新する途中順序は自由だが、全体制約を破る状態をROOTには公開できない。

数学的には異種Databaseを有限部分関数
`N -> Σ(s ∈ S). C_s` とする。各要素はschemaの証拠 `s` と、そのschemaが定める集合
`C_s` の値を組にして持つ。Rustのenumはこの直和をタグ付きで表すため、型名推測、JSONへの
退避、未検査のdowncastを必要としない。

永続層の`DurableHeterogeneousDatabaseSystem`は、各要素をschema、型付きROOT、要素数として
保存する。`DurableCollectionFamily`が変更variantを対応するキー・値型へ振り分けるため、
対象CollectionのB+木経路だけを更新できる。変更後は個別制約、論理`apply_change`との
観測同値、最終Database全体制約を順に検査し、すべて通った場合だけRoot Anchorを公開する。
圧縮時も到達可能な各型付きROOTを正しい型で再構築する。

`MigrateCollection`はschemaのidentityを維持してversionを前進させる明示的な変更である。
対象Collectionを新しい不変の型付きB+木として構築し、候補状態の検査が終わるまで採用済みROOTは
旧木を指し続ける。commitで新schemaへ一度に切り替わるため、部分移行状態は公開されない。
到達不能になった旧型付きページは後続のcompactで回収できる。

Database全体制約は`CompleteIncrementalConstraint`として有限個の規則の論理積に分解できる。
各規則には宣言したCollectionの射影だけを渡し、変更名集合`Δ`と依存集合が交差する規則だけを
差分検査する。残りの規則の入力は有効な変更前Databaseから変化しないため、差分検査の受理と
全規則検査の受理は同値になる。永続層は選択規則が依存するCollectionの和集合だけを復元し、
`All`依存は意図的にDatabase全体を復元する。

## 比較と検証

- 共通法則: [`tests/ordered_maps.rs`](../tests/ordered_maps.rs)
- 手元比較: [`examples/compare_ordered_maps.rs`](../examples/compare_ordered_maps.rs)
- 実行: `cargo run --release --example compare_ordered_maps`

比較プログラムは傾向を見るための決定的な小規模処理で、正式なベンチマークではない。
既定構造を決めるときは、実データに近いキー長、値長、追加・検索・削除・範囲走査の
比率、保持版数、保存ページサイズを使って測定する。

## 参考文献

1. R. Bayer, E. McCreight, “Organization and Maintenance of Large Ordered Indexes,” 1972. [DOI](https://doi.org/10.1007/BF00288683)
2. L. J. Guibas, R. Sedgewick, “A Dichromatic Framework for Balanced Trees,” 1978. [PDF](https://sedgewick.io/wp-content/themes/sedgewick/papers/1978Dichromatic.pdf)
3. R. Sedgewick, “Left-Leaning Red-Black Trees,” 2008. [PDF](https://sedgewick.io/wp-content/themes/sedgewick/papers/2008LLRB.pdf)
4. L. Dhulipala, G. E. Blelloch, Y. Gu, Y. Sun, “PaC-trees: Supporting Parallel and Compressed Purely-Functional Collections,” PLDI 2022. [DOI](https://doi.org/10.1145/3519939.3523733) · [PDF](https://www.cs.ucr.edu/~ygu/papers/PLDI22/PacTree.pdf)
5. O. Gila, M. T. Goodrich, R. E. Tarjan, “Zip-zip Trees: Making Zip Trees More Balanced, Biased, Compact, or Persistent,” Algorithmica, 2026. [DOI](https://doi.org/10.1007/s00453-025-01364-2)
6. G. S. Brodal, C. M. Rysgaard, R. Svenning, “External Memory Fully Persistent Search Trees,” STOC 2023. [DOI](https://doi.org/10.1145/3564246.3585140) · [PDF](https://cs.au.dk/~gerth/papers/stoc23.pdf)
7. M. A. Bender et al., “An Introduction to Bε-trees and Write-Optimization,” 2015. [PDF](https://people.csail.mit.edu/bradley/papers/BenderFaJa15.pdf)
8. G. S. Brodal, C. M. Rysgaard, R. Svenning, “Buffered Partially-Persistent External-Memory Search Trees,” ESA 2025. [論文ページ](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/html/LIPIcs.ESA.2025.82/LIPIcs.ESA.2025.82.html)
9. B. Wheatman, R. Burns, A. Buluç, H. Xu, “CPMA: An Efficient Batch-Parallel Compressed Set Without Pointers,” PPoPP 2024. [DOI](https://doi.org/10.1145/3627535.3638492) · [PDF](https://itshelenxu.github.io/files/papers/cpma-ppopp-24.pdf)

## 更新時の規則

データ構造を変更するときは、次を同じ変更に含める。

1. 不変条件または計算量が変わる場合、この文書を更新する。
2. 論文の構造へ近づけた場合と独自に簡略化した場合を区別して記す。
3. `FiniteOrderedMap` の共通法則を全実装へ通す。
4. ベンチマーク値は環境と処理内容を伴わず固定的な性能保証として記載しない。
5. データ構造上の永続性と、保存媒体上の耐久性を混同しない。
