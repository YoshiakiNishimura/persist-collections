import HistoryDelivery

namespace PersistCollectionsProofKernel.HistoryAppend
open PersistCollections.BPlusTree.Cow.Sessions (Values run)
open HistoryDelivery (buffers index Chain Stored)
open HistoryFooter (Bytes)
open HistoryHeader (Header)
open HistoryLinks (Node ValidLink)
open HistoryPhysical (Disk header)
open HistoryTable (crc)
open HistorySweep (K)
open HistoryBuckets (Batch build)
open HistoryBlocks (blocks)
open HistoryPublication (Directory allBlocks published)
open HistoryRows (Codec)

def metadata (prev : Node) (idx : Bytes) : Header :=
  ⟨prev,⟨BitVec.ofNat 64 idx.length⟩,crc idx⟩

def footer (prev : Node) (idx : Bytes) :=
  HistoryFooter.encode (HistoryWords.format crc)
    (HistoryHeader.pack HistoryWords.fields (metadata prev idx))

def append (disk : Disk) (wire : HistoryWire.Codec) (c : Codec) (s : Values)
    (b : Batch) (prev x : Node) (pages : Bytes) : Disk where
  arena n := if n = x.arena.val then
    disk.arena n ++ pages ++ footer prev (index wire c s b) else disk.arena n
  delta n := if n = b.base then some ((buffers c s b).flatten ++ index wire c s b)
    else disk.delta n
  decode := disk.decode

inductive Writes (wire : HistoryWire.Codec) (c : Codec) (stop : K) :
    Disk → Values → Node → List Batch → List Directory → Disk → Node → Prop where
  | nil (disk s x) : Writes wire c stop disk s x [] [] disk x
  | cons {disk s prev b endDisk root bs ds} (x : Node) (pages : Bytes) (d : Directory)
      (link : ValidLink stop x prev) (base : prev.generation.val = b.base)
      (pos : x.address.val = (disk.arena x.arena.val ++ pages).length + 52)
      (origin : ∀ k ∈ b.keys, ∃ e ∈ b.edits, e.1 = k)
      (fit : (buffers c s b).flatten.length < 2^64)
      (size : (index wire c s b).length < 2^64)
      (empty : prev.arena ≠ x.arena → b.keys = [])
      (one : allBlocks [d] = published s (blocks (build b)))
      (tail : Writes wire c stop (append disk wire c s b prev x pages)
        (run s b.edits) x bs ds endDisk root) :
      Writes wire c stop disk s prev (b::bs) (d::ds) endDisk root

theorem preserved {wire c stop disk s prev bs ds final root}
    (w : Writes wire c stop disk s prev bs ds final root) :
    final.decode = disk.decode ∧
    (∀ n, ∃ suffix : Bytes, final.arena n = disk.arena n ++ suffix) ∧
    (∀ n, n < prev.generation.val → final.delta n = disk.delta n) := by
  induction w with
  | nil => exact ⟨rfl,fun _ => ⟨[],by simp⟩,fun _ _ => rfl⟩
  | cons x pages d link base pos origin fit size empty one tail ih =>
    refine ⟨ih.1,?_,?_⟩
    · intro n
      obtain ⟨more,h⟩ := ih.2.1 n
      rw [h,append]
      dsimp only
      split
      · simp only [List.append_assoc]; exact ⟨_,rfl⟩
      · exact ⟨more,rfl⟩
    · intro n lt
      rw [ih.2.2 n (Nat.lt_trans lt link.2.2.1)]
      simp [append,Nat.ne_of_lt (lt.trans_eq base)]

theorem chain {wire c stop disk s prev bs ds final root}
    (w : Writes wire c stop disk s prev bs ds final root) :
    Chain final wire c stop s prev root bs ds := by
  induction w with
  | nil => exact .nil _ _
  | @cons disk s prev b final root bs ds x pages d link base pos origin fit size empty one tail ih =>
    have safe := preserved tail
    obtain ⟨suffix,arena⟩ := safe.2.1 x.arena.val
    have got : header final x = some (metadata prev (index wire c s b)) := by
      rw [header,arena,pos]
      simp only [append,ite_true,footer]
      exact HistoryWords.parse_header _ _ _ _
    have stored : Stored final wire c s b x (metadata prev (index wire c s b)) := by
      refine ⟨base,origin,fit,empty,?_,?_,rfl⟩
      · rw [safe.2.2 b.base (base ▸ link.2.2.1)]
        simp [append]
      · change (BitVec.ofNat 64 (index wire c s b).length).toNat = _
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt size]
    exact .cons d got link stored one ih

open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryGenerations (recent)
open HistoryPhysical (Visit encoded)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection
open HistoryBlocks (journal)
open HistoryHolders (Probes Covered live survivor)
open HistoryRequests (Track plan extend)
open HistoryIntervals (search)
open HistoryPublication (pick select)
open HistoryRows (Fits)
open HistoryStream (Blocks)
open HistoryCheckedStream (decoded rows)

theorem conflict {floor retained} (bs : List Batch)
    (path : HistoryRounds.Timeline floor retained (journal (bs.map build)))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {disk final : Disk} {wire} (decode : disk.decode = HistoryWire.decode wire)
    {pin root : Node} (held : live d pin.generation) (s : Values) (t : Trace)
    {ranges points} (tr : Track t.reads ranges points)
    {c limit} (ds : List Directory)
    (writes : Writes wire c pin.generation disk s pin (recent pin.generation.val bs) ds final root)
    (fit : ∀ dir ∈ ds, ∀ b ∈ dir.blocks, Fits c limit (rows b)) :
    let ns := ((recent pin.generation.val bs).map Batch.base).reverse
    let gs := ds.map (select (pick (t := t) tr))
    Visit final (pick (t := t) tr) pin.generation root pin ns (gs.reverse.map (encoded c)) ∧
    ∃ outputs, List.Forall₂ Blocks (gs.map decoded) outputs ∧
    (HistoryVisit.accepted (fun k => search (plan tr) (extend points t.edits) k k)
      pin.generation.val ns outputs ↔
      Valid s (run s ((recent pin.generation.val bs).flatMap Batch.edits)) t) := by
  exact HistoryDelivery.conflict bs path scan ps covered eq ((preserved writes).1.trans decode)
    held s t tr ds (chain writes) fit

end PersistCollectionsProofKernel.HistoryAppend
