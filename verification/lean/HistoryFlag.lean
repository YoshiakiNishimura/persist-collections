import HistoryDirect

namespace PersistCollectionsProofKernel.HistoryFlag
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryRows (Row project)
open HistoryDirect (accepts visit direct)
open HistoryStream (stream)

abbrev Map := Nat → Delta
abbrev State := Bool × Map

def update (s : State) (r : Row) : State :=
  let result := visit (s.1,s.2 r.key) (some (r.old,r.new))
  (result.1,fun k => if k = r.key then result.2 else s.2 k)

def clear (s : State) := s.1 = false ∧ ∀ k, unchanged (s.2 k)

theorem sticky (rows : List Delta) (bad : Bool) (prior : Delta) :
    accepts (rows.foldl visit (bad,prior)) ↔
      bad = false ∧ accepts (rows.foldl visit (false,prior)) := by
  cases bad with
  | false => simp
  | true =>
    have h : (rows.foldl visit (true,prior)).1 = true := by
      induction rows generalizing prior with
      | nil => rfl
      | cons x xs ih =>
        rw [List.foldl_cons]
        cases prior <;> cases x <;> simp [visit,ih]
    simp [accepts,h]

theorem shared (rs : List Row) (s : State) :
    clear (rs.foldl update s) ↔ s.1 = false ∧
      ∀ k, accepts ((project k rs).foldl visit (false,s.2 k)) := by
  induction rs generalizing s with
  | nil => simp [clear,project,accepts]
  | cons r rs ih =>
    rw [List.foldl_cons,ih]
    let v := visit (false,s.2 r.key) (some (r.old,r.new))
    have flag : (update s r).1 = false ↔ s.1 = false ∧ v.1 = false := by
      unfold update v
      cases s.2 r.key <;> simp [visit]
    have head : project r.key (r::rs) = some (r.old,r.new) :: project r.key rs := by simp [project]
    have other (k) (ne : k ≠ r.key) : project k (r::rs) = project k rs := by simp [project,ne]
    rw [flag]
    constructor
    · rintro ⟨⟨ok,h⟩,all⟩
      refine ⟨ok,fun k => ?_⟩
      by_cases e : k = r.key
      · subst k
        rw [head,List.foldl_cons]
        exact (sticky _ v.1 v.2).mpr ⟨h,by simpa [update,v,ok] using all r.key⟩
      · rw [other k e]; simpa [update,e] using all k
    · rintro ⟨ok,all⟩
      have a := all r.key
      rw [head,List.foldl_cons] at a
      have both := (sticky _ v.1 v.2).mp a
      refine ⟨⟨ok,both.1⟩,fun k => ?_⟩
      by_cases e : k = r.key
      · subst k; simpa [update,v,ok] using both.2
      · simpa [other k e,update,e] using all k

def validate (want : Nat → Bool) : List (List Row) → Prop
  | [] => True
  | oldest::newer =>
    let prior := fun k => if want k then stream k newer else none
    clear ((oldest.filter (fun r => want r.key)).foldl update (false,prior))

theorem projected (want : Nat → Bool) (k : Nat) (rs : List Row) :
    project k (rs.filter (fun r => want r.key)) =
      if want k then project k rs else [] := by
  induction rs with
  | nil => simp [project]
  | cons r rs ih =>
    by_cases e : k = r.key
    · subst k
      cases h : want r.key <;> simp [project,h] at ih ⊢ <;> exact ih
    · cases h : want r.key <;> simp [project,h,e] at ih ⊢ <;> exact ih

theorem equivalent (want : Nat → Bool) (groups : List (List Row)) :
    validate want groups ↔ ∀ k, want k = true → direct k groups := by
  cases groups with
  | nil => simp [validate,direct]
  | cons oldest newer =>
    simp only [validate,shared,true_and]
    apply forall_congr'
    intro k
    rw [projected]
    cases h : want k <;> simp [direct,accepts,unchanged]

open HistoryStream (Blocks)
open PersistCollections.BPlusTree.Cow.Sessions (Values run)
open HistorySweep (K)
open HistoryHolders (Probes Covered live)
open HistoryBuckets (Batch build)
open HistoryBlocks (journal)
open HistoryRequests (Track plan extend)
open HistoryIntervals (search)

theorem conflict {floor retained} (bs : List Batch)
    (path : HistoryRounds.Timeline floor retained (journal (bs.map build)))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {g : K} (held : live d g) (s : Values) (t : Trace)
    {ranges points} (tr : Track t.reads ranges points)
    {c limit files} (stored : HistoryRows.Stored t c limit s
      (((needed g.val retained).filter (fun z =>
        search (plan tr) (extend points t.edits) z.lo z.hi)).map Segment.rows).flatten files)
    {inputs outputs} (decoded : HistoryRows.load c limit files = some inputs)
    (ok : List.Forall₂ Blocks inputs outputs) :
    validate (fun k => search (plan tr) (extend points t.edits) k k) outputs ↔
      Valid s (run s ((bs.filter (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t := by
  rw [equivalent]
  exact HistoryDirect.conflict bs path scan ps covered eq held s t tr stored decoded ok

end PersistCollectionsProofKernel.HistoryFlag
