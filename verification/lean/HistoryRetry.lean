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

end PersistCollectionsProofKernel.HistoryRetry
