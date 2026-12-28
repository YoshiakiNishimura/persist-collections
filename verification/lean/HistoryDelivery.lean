import HistoryWire

namespace PersistCollectionsProofKernel.HistoryDelivery
open PersistCollections.BPlusTree.Cow.Sessions (Values run)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryPublication (published Directory allBlocks select)
open HistoryCheckedStream (rows Checked)
open HistoryPhysical (encoded Disk)
open HistoryBuckets (Batch build)
open HistoryBlocks (blocks)
open HistoryBuffers (pending emit payloads)
open HistoryRows (Codec write)
open HistoryTable (crc)
open HistoryLinks (Node)
open HistoryHeader (Header)

theorem paired (c : Codec) (s : Values) (zs : List Segment) :
    (payloads c s zs).zip zs = (published s zs).map (fun p => (write c p.2,p.1)) := by
  induction zs generalizing s with
  | nil => rfl
  | cons z zs ih =>
    simp only [payloads,published,List.map_cons,List.zip_cons_cons]
    rw [← payloads,ih]

theorem selection (c : Codec) (s : Values) (b : Batch) (d : Directory)
    (one : allBlocks [d] = published s (blocks (build b))) (keep : Segment → Bool) :
    let data := emit (pending c s b) (build b).keys
    (((data.zip (blocks (build b))).filter (fun p => keep p.2)).map Prod.fst) =
      encoded c (select keep d) := by
  intro data
  have same : data = payloads c s (blocks (build b)) :=
    HistoryBuffers.physical _ _ _ _ _ (build b).asc (HistoryBuffers.ready c s b)
  rw [same,paired,← one]
  simp only [allBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,encoded,select]
  generalize d.blocks = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : keep x.entry <;> simp only [List.map_cons,List.filter_cons,h] <;> simp_all

theorem localRead (a b : HistoryFiles.Source) (g : Nat) (keep : Segment → Bool)
    (lookup : a.lookup g = b.lookup g) (decode : a.decode = b.decode)
    (bridge : a.bridge g = b.bridge g) :
    HistoryFiles.blocks a keep g = HistoryFiles.blocks b keep g := by
  unfold HistoryFiles.blocks
  rw [lookup,decode,bridge]

def buffers (c : Codec) (s : Values) (b : Batch) :=
  emit (pending c s b) (build b).keys

def index (wire : HistoryWire.Codec) (c : Codec) (s : Values) (b : Batch) :=
  HistoryWire.trailer wire b.base
    ((HistorySidecar.directory crc 0 (buffers c s b)).zip (blocks (build b)))

structure Stored (disk : Disk) (wire : HistoryWire.Codec) (c : Codec)
    (s : Values) (b : Batch) (x : Node) (h : Header) : Prop where
  base : h.prev.generation.val = b.base
  origin : ∀ k ∈ b.keys, ∃ e ∈ b.edits, e.1 = k
  fit : (buffers c s b).flatten.length < 2^64
  empty : h.prev.arena ≠ x.arena → b.keys = []
  data : disk.delta b.base = some ((buffers c s b).flatten ++ index wire c s b)
  len : h.indexLen.val = (index wire c s b).length
  checksum : h.indexCRC = crc (index wire c s b)

theorem delivered {disk wire c s b x h} (stored : Stored disk wire c s b x h)
    (decode : disk.decode = HistoryWire.decode wire)
    (d : Directory) (one : allBlocks [d] = published s (blocks (build b)))
    (test : Nat → Nat → Bool) :
    HistoryFiles.blocks (HistoryPhysical.source disk x h) (fun z => test z.lo z.hi)
      h.prev.generation.val = some (encoded c (select (fun z => test z.lo z.hi) d)) := by
  let bridge := decide (h.prev.arena ≠ x.arena)
  have read := HistoryWire.generated wire c s b stored.origin stored.fit test bridge
    (fun yes => stored.empty (of_decide_eq_true yes))
  dsimp only at read
  rw [stored.base,← selection c s b d one,← read]
  refine localRead _ _ _ _ ?_ ?_ ?_
  case refine_2 => exact decode
  case refine_3 => rfl
  simp only [HistoryPhysical.source,HistoryWire.source,stored.data,stored.len,stored.checksum,
    Option.map_some,ite_true]
  rfl

end PersistCollectionsProofKernel.HistoryDelivery
