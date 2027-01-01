# Value representation

Choose placement independently of the codec. The same generic function works
with records, strings, numbers and binary values. Keep the result of `store`
in the parent collection and pass it to `resolve` after reopening the store.

| Strategy | Stored in the parent | Backing data |
| --- | --- | --- |
| Direct | Original value | None required, resolution clones the value |
| Internal | Tree key, schema and digest | Dedicated durable B+ tree subject to its page limits |
| External | Random 128-bit ID, schema and digest | One immutable file per successful store |
| ContentAddressed | Schema and SHA-256 digest | One file per distinct encoding, with byte comparison on reuse |

```rust
use persist_collections::{ContentAddressed, Direct, External, Internal, Postcard, ValueRepresentation};
use std::io;

type Row = (String, Vec<i32>);
fn check<R: ValueRepresentation<Row>>(mut repr: R) -> io::Result<()> {
    let row = ("Tokyo".to_owned(), vec![1, 2]);
    let stored = repr.store(row.clone())?;
    assert_eq!(repr.resolve(&stored)?, row);
    Ok(())
}

fn main() -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    check(Direct)?;
    check(Internal::<Row, Postcard>::open(root.join("tree"), 1)?)?;
    check(External::<Row, Postcard>::open(root.join("files"), 1)?)?;
    check(ContentAddressed::<Row, Postcard>::open(root.join("content"), 1)?)
}
```

Use a trusted private directory per store. Pick a unique schema number for
each type and codec revision. Reopen with the same strategy, directory and
schema. A stale internal writer can refresh on `WouldBlock`. Missing files
return `NotFound`. Schema and digest mismatches return `InvalidData`.
References must be trusted. A digest alone does not authenticate them.

Back up the parent and backing data together. Store the value first. The
parent commit is separate and can leave orphans. There is no automatic GC.
Files are synced before publication and the store directory is synced on Unix.
Provision the directory durably before use. Deduplication compares encoded
bytes and requires deterministic encoding to reliably share equal values.

[Lean](../lean/ValueRepresentation.lean) proves round trips and preservation
through arbitrary successful writes in a single schema, assuming a lossless
codec and immutable published data. Hash injectivity is unnecessary. The model
does not verify Rust execution, OS durability, concurrent visibility or deletion.

## 日本語

上の例は同じレコードを4方式で保存・復元します。`Direct` は値をそのまま保持し、
読み出し時に複製します。`Internal` は専用の永続B+木に保存し、ページサイズの制限を受けます。
`External` は保存ごとに別ファイルを作り、`ContentAddressed` は保存バイト列の
SHA-256でファイルを探し、全バイトが一致した場合だけ再利用します。
同じ値でもエンコード結果が異なれば別のファイルになります。

参照方式では型とコーデックの版ごとに固有のスキーマ番号を付け、専用ディレクトリを使います。
親のコレクションに `store` の戻り値を保存し、同じ方式・ディレクトリ・番号で再び開いて
`resolve` に渡します。内部参照で他の書き手が先に確定した場合は `WouldBlock` を確認して
`refresh` します。ファイルの消失は `NotFound`、スキーマやダイジェストの不一致は
`InvalidData` になります。参照と保存先は信頼できるものを使ってください。

値を先に保存してから親を確定します。両者は別のコミットなので、親の確定に失敗すると
未参照の値が残る場合があります。自動回収はありません。バックアップには両方を含めてください。
Leanの証明は、元の値を復元できるコーデックと公開後に変更されない保存先を仮定した数学モデルが対象です。
