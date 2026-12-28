import HistoryAppend

namespace PersistCollectionsProofKernel.HistoryRetry
open HistoryPhysical (Disk header)
open HistoryLinks (Node)
open HistoryDelivery (Chain Stored)
open HistoryFooter (Bytes slice)
open HistorySweep (K)
open HistoryBuckets (Batch)

theorem stable {disk x h} (got : header disk x = some h) (after : Disk)
    (more : ∃ tail, after.arena x.arena.val = disk.arena x.arena.val ++ tail) :
    header after x = some h := by
  obtain ⟨tail,eq⟩ := more
  unfold header HistoryWords.parse at got ⊢
  dsimp only at got ⊢
  split at got
  next ok =>
    have len := ok.2.1
    simp only [slice,List.length_take,List.length_drop] at len
    have same : slice (after.arena x.arena.val) (x.address.val - 52) 52 =
        slice (disk.arena x.arena.val) (x.address.val - 52) 52 := by
      rw [eq,slice,List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      rfl
    rw [same,ite_eq_left ok]
    exact got
  next => contradiction

-- Relative to committed extents, not to the preceding attempt's tail.
structure Protected (disk after : Disk) (low high : Nat) : Prop where
  decode : after.decode = disk.decode
  prefixBytes : ∀ n, ∃ tail, after.arena n = disk.arena n ++ tail
  files : ∀ n, low ≤ n → n < high → after.delta n = disk.delta n

theorem transfer {disk wire c stop s x root bs ds}
    (ch : Chain disk wire c stop s x root bs ds)
    {after} (safe : Protected disk after stop.val root.generation.val) :
    x.generation.val ≤ root.generation.val ∧ Chain after wire c stop s x root bs ds := by
  induction ch with
  | nil => exact ⟨Nat.le_refl _,.nil _ _⟩
  | @cons s b x h root bs ds d got link stored one tail ih =>
    obtain ⟨le,rest⟩ := ih safe
    have lt := Nat.lt_of_lt_of_le link.2.2.1 le
    have same := safe.files _ link.2.1 lt
    rw [stored.base] at same
    have kept : Stored after wire c s b x h := { stored with data := same.trans stored.data }
    exact ⟨lt.le,.cons d (stable got after (safe.prefixBytes _)) link kept one rest⟩

inductive Attempts (base : Disk) (pin root : K) : Disk → Prop where
  | start : Attempts base pin root base
  | torn {disk} (prior : Attempts base pin root disk)
      (arena : Nat) (tail : Bytes) (side : Option Bytes) :
      Attempts base pin root
        { disk with
          arena := fun n => if n = arena then base.arena n ++ tail else disk.arena n
          delta := fun n => if n = root.val then side else disk.delta n }
  | sweep {disk} (prior : Attempts base pin root disk)
      (floor : K) (low : floor.val ≤ pin.val) (remove : Nat → Bool) :
      Attempts base pin root (HistoryAppend.collect disk floor remove)

theorem protectedRange {base pin root disk} (tries : Attempts base pin root disk) :
    Protected base disk pin.val root.val := by
  induction tries with
  | start => exact ⟨rfl,fun _ => ⟨[],by simp⟩,fun _ _ _ => rfl⟩
  | torn prior arena tail side ih =>
    refine ⟨ih.decode,?_,?_⟩
    · intro n
      by_cases eq : n = arena
      · exact ⟨tail,by simp [eq]⟩
      · simpa [eq] using ih.prefixBytes n
    · intro n lo hi
      simp [Nat.ne_of_lt hi,ih.files n lo hi]
  | sweep prior floor low remove ih =>
    refine ⟨ih.decode,ih.prefixBytes,?_⟩
    intro n lo hi
    simp [HistoryAppend.collect,Nat.not_lt.mpr (low.trans lo),ih.files n lo hi]

open PersistCollections.BPlusTree.Cow.Sessions (Values run)
open HistoryBuckets (build)
open HistoryBlocks (journal)
open HistoryPublication (Directory)
open HistoryAppend (Writes)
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

theorem conflict {after : Disk} {floor retained} (bs : List Batch)
    (path : HistoryRounds.Timeline floor retained (journal (bs.map build)))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {disk final : Disk} {wire} (decode : disk.decode = HistoryWire.decode wire)
    {pin root : Node} (held : live d pin.generation) (s : Values) (t : Trace)
    {ranges points} (tr : Track t.reads ranges points)
    {c limit} (ds : List Directory)
    (writes : Writes wire c pin.generation disk s pin (recent pin.generation.val bs) ds final root)
    (tries : Attempts final pin.generation root.generation after)
    (fit : ∀ dir ∈ ds, ∀ b ∈ dir.blocks, Fits c limit (rows b)) :
    let ns := ((recent pin.generation.val bs).map Batch.base).reverse
    let gs := ds.map (select (pick (t := t) tr))
    Visit after (pick (t := t) tr) pin.generation root pin ns (gs.reverse.map (encoded c)) ∧
    ∃ outputs, List.Forall₂ Blocks (gs.map decoded) outputs ∧
    (HistoryVisit.accepted (fun k => search (plan tr) (extend points t.edits) k k)
      pin.generation.val ns outputs ↔
      Valid s (run s ((recent pin.generation.val bs).flatMap Batch.edits)) t) := by
  have safe := protectedRange tries
  have ch := (transfer (HistoryAppend.chain writes) safe).2
  exact HistoryDelivery.conflict bs path scan ps covered eq
    (safe.decode.trans ((HistoryAppend.preserved writes).1.trans decode)) held s t tr ds ch fit

open HistoryAppend (append metadata)
open HistoryLinks (ValidLink)
open HistoryDelivery (buffers index)
open HistoryPublication (allBlocks published)
open HistoryBlocks (blocks)
open HistoryRows (Codec)

-- Logical committed extents after discarding failed tails.
def reset (base dirty : Disk) : Disk :=
  { dirty with arena := fun n => (dirty.arena n).take (base.arena n).length }

inductive Run (wire : HistoryWire.Codec) (c : Codec) (pin : K) :
    Disk → Values → Node → List Batch → List Directory → Disk → Node → Prop where
  | done {disk dirty} (s x) (tries : Attempts disk pin x.generation dirty) :
      Run wire c pin disk s x [] [] dirty x
  | step {disk dirty s prev b final root bs ds} (x : Node) (pages : Bytes) (d : Directory)
      (tries : Attempts disk pin prev.generation dirty)
      (link : ValidLink pin x prev) (base : prev.generation.val = b.base)
      (pos : x.address.val = (disk.arena x.arena.val ++ pages).length + 52)
      (origin : ∀ k ∈ b.keys, ∃ e ∈ b.edits, e.1 = k)
      (fit : (buffers c s b).flatten.length < 2^64)
      (size : (index wire c s b).length < 2^64)
      (empty : prev.arena ≠ x.arena → b.keys = [])
      (one : allBlocks [d] = published s (blocks (build b)))
      (tail : Run wire c pin (append (reset disk dirty) wire c s b prev x pages)
        (run s b.edits) x bs ds final root) :
      Run wire c pin disk s prev (b::bs) (d::ds) final root

theorem interleaved {wire c pin disk s prev bs ds final root}
    (steps : Run wire c pin disk s prev bs ds final root) :
    Protected disk final pin.val prev.generation.val ∧ Chain final wire c pin s prev root bs ds := by
  induction steps with
  | done s x tries => exact ⟨protectedRange tries,.nil _ _⟩
  | @step disk dirty s prev b final root bs ds x pages d tries link base pos origin fit size empty one tail ih =>
    have old := protectedRange tries
    have trimmed (n : Nat) : (reset disk dirty).arena n = disk.arena n := by
      obtain ⟨suffix,h⟩ := old.prefixBytes n
      simp [reset,h]
    obtain ⟨safe,rest⟩ := ih
    constructor
    · refine ⟨safe.decode.trans old.decode,?_,?_⟩
      · intro n
        obtain ⟨more,h⟩ := safe.prefixBytes n
        rw [h,append]
        simp only [trimmed]
        split
        · simp only [List.append_assoc]; exact ⟨_,rfl⟩
        · exact ⟨more,rfl⟩
      · intro n lo hi
        rw [safe.files n lo (Nat.lt_trans hi link.2.2.1)]
        simp [append,reset,Nat.ne_of_lt (hi.trans_eq base),old.files n lo hi]
    · have got : header final x = some (metadata prev (index wire c s b)) := by
        apply stable _ _ (safe.prefixBytes _)
        rw [header,pos]
        simp only [append,ite_true,HistoryAppend.footer,trimmed]
        simpa using HistoryWords.parse_header HistoryTable.crc (disk.arena x.arena.val ++ pages) [] (metadata prev (index wire c s b))
      have stored : Stored final wire c s b x (metadata prev (index wire c s b)) := by
        refine ⟨base,origin,fit,empty,?_,?_,rfl⟩
        · have same := safe.files _ link.2.1 link.2.2.1
          rw [base] at same
          rw [same]
          simp [append]
        · change (BitVec.ofNat 64 (index wire c s b).length).toNat = _
          rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt size]
      exact .cons d got link stored one rest

theorem interleavedConflict {floor retained} (bs : List Batch)
    (path : HistoryRounds.Timeline floor retained (journal (bs.map build)))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {disk final : Disk} {wire} (decode : disk.decode = HistoryWire.decode wire)
    {pin root : Node} (held : live d pin.generation) (s : Values) (t : Trace)
    {ranges points} (tr : Track t.reads ranges points)
    {c limit} (ds : List Directory)
    (steps : Run wire c pin.generation disk s pin (recent pin.generation.val bs) ds final root)
    (fit : ∀ dir ∈ ds, ∀ b ∈ dir.blocks, Fits c limit (rows b)) :
    let ns := ((recent pin.generation.val bs).map Batch.base).reverse
    let gs := ds.map (select (pick (t := t) tr))
    Visit final (pick (t := t) tr) pin.generation root pin ns (gs.reverse.map (encoded c)) ∧
    ∃ outputs, List.Forall₂ Blocks (gs.map decoded) outputs ∧
    (HistoryVisit.accepted (fun k => search (plan tr) (extend points t.edits) k k)
      pin.generation.val ns outputs ↔
      Valid s (run s ((recent pin.generation.val bs).flatMap Batch.edits)) t) := by
  obtain ⟨safe,ch⟩ := interleaved steps
  exact HistoryDelivery.conflict bs path scan ps covered eq
    (safe.decode.trans decode) held s t tr ds ch fit

end PersistCollectionsProofKernel.HistoryRetry
