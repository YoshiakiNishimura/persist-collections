import HistoryPublication

namespace PersistCollectionsProofKernel.HistoryGenerations
open PersistCollections.BPlusTree.Cow.Sessions (Values run)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection
open HistoryBuckets (Batch build)
open HistoryBlocks (blocks journal)
open HistoryPublication (Directory allBlocks published pick select)
open HistoryHolders (Probes Covered live survivor)
open HistoryRequests (Track plan extend)
open HistoryPhysical (Visit encoded)
open HistoryIntervals (search)
open HistoryCheckedStream (rows decoded)
open HistoryRows (Fits)
open HistoryStream (Blocks)

open PersistCollections.BPlusTree.Cow.Sessions (Change put)
open HistoryRows (Row capture Codec write)
open HistoryBuckets (atKey)

def atRow (k : Nat) (xs : List Row) := xs.filter (fun r => decide (k = r.key))

theorem captureKey (s a : Values) (es : List Change) (k : Nat) (eq : s k = a k) :
    atRow k (capture s es) = capture a (atKey k es) := by
  induction es generalizing s a with
  | nil => rfl
  | cons e es ih =>
    by_cases h : k = e.1
    · subst k
      have next := ih (put s e) (put a e) (by simp [put])
      simpa [atRow,capture,atKey,eq] using next
    · have next := ih (put s e) a (by simp [put,h,eq])
      simpa [atRow,capture,atKey,h] using next

def record (c : Codec) (m : Nat → HistoryFooter.Bytes) (r : Row) :=
  fun k => if k = r.key then m k ++ write c [r] else m k

theorem appendFrames (c : Codec) (m : Nat → HistoryFooter.Bytes) (rs : List Row) (k : Nat) :
    rs.foldl (record c) m k = m k ++ write c (atRow k rs) := by
  induction rs generalizing m with
  | nil => simp [atRow,write,HistoryFrames.pack]
  | cons r rs ih =>
    rw [List.foldl_cons,ih]
    by_cases h : k = r.key <;> simp [record,h,atRow,write,HistoryFrames.pack]

theorem groupedFrames (c : Codec) (s : Values) (b : Batch) (k : Nat) :
    (capture s b.edits).foldl (record c) (fun _ => []) k =
      write c (atRow k (capture s ((blocks (build b)).flatMap Segment.rows))) := by
  rw [appendFrames,List.nil_append,captureKey s s _ _ rfl,blocks,
      (HistoryBlocks.layout _ _ _).1,captureKey s s _ _ rfl,HistoryBuckets.stable]

def recent (low : Nat) (bs : List Batch) := bs.filter (fun b => decide (low ≤ b.base))

theorem window (low : Nat) (bs : List Batch) :
    needed low (journal (bs.map build)) = journal ((recent low bs).map build) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have part := HistoryBlocks.layout (build b).base (build b).keys (build b).asc
    have single : needed low (blocks (build b)) =
        if low ≤ b.base then blocks (build b) else [] := by
      unfold needed
      split
      next h =>
        exact List.filter_eq_self.mpr fun z hz => decide_eq_true (by
          rw [(part.2.1 z hz).1]; exact h)
      next h =>
        apply List.filter_eq_nil_iff.mpr
        intro z hz
        rw [(part.2.1 z hz).1]
        simp [build,h]
    have split : needed low (journal ((b::bs).map build)) =
        needed low (blocks (build b)) ++ needed low (journal (bs.map build)) := by
      simp [needed,journal]
    rw [split,single,ih]
    by_cases h : low ≤ b.base <;> simp [recent,h,journal]

inductive Written : Values → List Batch → List Directory → Prop where
  | nil (s) : Written s [] []
  | cons {s bs ds} (b : Batch) (dir : Directory)
      (one : allBlocks [dir] = published s (blocks (build b)))
      (tail : Written (run s b.edits) bs ds) :
      Written s (b::bs) (dir::ds)

theorem flatten {s bs ds} (w : Written s bs ds) :
    allBlocks ds = published s (journal (bs.map build)) ∧ ds.length = bs.length := by
  have app (a : Values) (xs ys : List Segment) :
      published a (xs ++ ys) = published a xs ++ published (run a (xs.flatMap Segment.rows)) ys := by
    induction xs generalizing a with
    | nil => rfl
    | cons z zs ih => simp [published,ih,run,List.foldl_append]
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | @cons s bs ds b dir one tail ih =>
    have state : run s ((blocks (build b)).flatMap Segment.rows) = run s b.edits := by
      rw [blocks,(HistoryBlocks.layout _ _ _).1,HistoryBuckets.batch_run]
    refine ⟨?_,by simp [ih.2]⟩
    change allBlocks (dir::ds) = published s (blocks (build b) ++ journal (bs.map build))
    rw [app,state,← one,← ih.1]
    simp [allBlocks]

theorem conflict {floor retained} (bs : List Batch)
    (path : HistoryRounds.Timeline floor retained (journal (bs.map build)))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {disk : HistoryPhysical.Disk} {pin root}
    (placed : HistoryFooter.Placed (HistoryHeader.layout HistoryWords.fields
      (HistoryWords.format HistoryTable.crc) disk.arena) pin root bs)
    (held : live d pin.generation) (s : Values) (t : Trace)
    {ranges points} (tr : Track t.reads ranges points)
    {c limit} (ds : List Directory)
    (written : Written s (recent pin.generation.val bs) ds)
    (fit : ∀ dir ∈ ds, ∀ b ∈ dir.blocks, Fits c limit (rows b))
    {last ns} (v : Visit disk (pick (t := t) tr) pin.generation root last ns
        ((ds.map (select (pick (t := t) tr))).reverse.map (encoded c))) :
    last = pin ∧ ns.reverse = (recent pin.generation.val bs).map Batch.base ∧
    ds.length = ns.length ∧
    ∃ outputs, List.Forall₂ Blocks ((ds.map (select (pick (t := t) tr))).map decoded) outputs ∧
    (HistoryVisit.accepted (fun k => search (plan tr) (extend points t.edits) k k)
      pin.generation.val ns outputs ↔
      Valid s (run s ((recent pin.generation.val bs).flatMap Batch.edits)) t) := by
  obtain ⟨stop,ids,_⟩ := HistoryPhysical.exactPath placed v
  have names : ns.reverse = (recent pin.generation.val bs).map Batch.base := by
    rw [ids,List.reverse_reverse,HistoryChain.bases,List.filter_map]
    rfl
  obtain ⟨layout,count⟩ := flatten written
  have low : floor.val ≤ pin.generation.val := by
    rw [eq,HistoryPins.low scan]
    exact watermark_le _ _ _ ((HistoryPins.membership scan _).mpr (survivor ps covered held))
  rw [← window,← HistoryRounds.later _ _ low,← HistoryRounds.replay path,
    HistoryRounds.later _ _ low] at layout
  refine ⟨stop,names,?_,HistoryPublication.conflict bs path scan ps covered eq held s t tr ds layout fit v⟩
  simpa [count] using congrArg List.length names.symm

end PersistCollectionsProofKernel.HistoryGenerations
