import HistoryNet

namespace PersistCollectionsProofKernel.HistoryRequests
open PersistCollections.BPlusTree.Cow.Sessions (Values Change run)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryIntervals (Range Plan requests hit valid)

abbrev Read := Nat × Nat × Values
inductive Track : List Read → List Range → List Nat → Prop where
  | empty : Track [] [] []
  | get {rs ranges points} (tail : Track rs ranges points) (k : Nat) (answer : Values) :
      Track ((k,k,answer)::rs) ranges (k::points)
  | range {rs ranges points} (tail : Track rs ranges points) (lo hi : Nat) (answer : Values) :
      Track ((lo,hi,answer)::rs) (if lo ≤ hi then (lo,hi)::ranges else ranges) points

theorem existsCons {α : Type} {x : α} {xs : List α} {p : α → Prop} :
    (∃ y ∈ x::xs, p y) ↔ p x ∨ ∃ y ∈ xs, p y := by simp

theorem tracked {rs ranges points} (trace : Track rs ranges points) (k : Nat) :
    (hit ranges k k ∨ k ∈ points) ↔ ∃ r ∈ rs, r.1 ≤ k ∧ k ≤ r.2.1 := by
  induction trace with
  | empty => simp [hit]
  | get tail n answer ih =>
    rw [existsCons,← ih,List.mem_cons]
    grind
  | range tail lo hi answer ih =>
    by_cases ok : lo ≤ hi
    · simp only [ite_eq_left ok,existsCons,← ih]
      unfold hit; rw [existsCons]; grind
    · simp only [ite_eq_right ok,existsCons,← ih]
      grind

theorem member (ranges : List Range) (points : List Nat) (k : Nat) :
    hit (requests ranges points) k k ↔ hit ranges k k ∨ k ∈ points := by
  constructor
  · rintro ⟨r,mem,l,h⟩
    rcases List.mem_append.mp mem with hr | hp
    · exact .inl ⟨r,hr,l,h⟩
    · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hp
      exact .inr ((Nat.le_antisymm l h) ▸ hn)
  · rintro (⟨r,hr,l,h⟩ | hp)
    · exact ⟨r,List.mem_append_left _ hr,l,h⟩
    · exact ⟨(k,k),List.mem_append_right _ (List.mem_map_of_mem hp),le_rfl,le_rfl⟩

def plan {rs ranges points} (tr : Track rs ranges points) : Plan ranges where
  sorted := ranges.mergeSort (fun a b => decide (a.1 ≤ b.1))
  perm := List.mergeSort_perm _ _
  asc := by
    let : Std.Total (fun a b : Range => a.1 ≤ b.1) := ⟨fun a b => Nat.le_total _ _⟩
    let : IsTrans Range (fun a b => a.1 ≤ b.1) := ⟨fun _ _ _ => Nat.le_trans⟩
    exact List.pairwise_mergeSort' (fun a b : Range => a.1 ≤ b.1) ranges
  good := by
    induction tr with
    | empty => simp
    | get _ _ _ ih => exact ih
    | range _ lo hi _ ih =>
      by_cases h : lo ≤ hi
      · rw [ite_eq_left h]; simpa [valid] using And.intro h ih
      · rw [ite_eq_right h]; exact ih

def extend (points : List Nat) (edits : List Change) :=
  (points ++ edits.map Prod.fst).eraseDups

theorem exact_keys {t : Trace} {ranges points} (tr : Track t.reads ranges points)
    (k : Nat) : hit (requests ranges (extend points t.edits)) k k ↔ touches t k := by
  rw [member,touches,← tracked tr]
  simp [extend,or_assoc]

open HistorySweep (K)
open HistoryHolders (Probes Covered live)
open HistoryBuckets (Batch build)
open HistoryBlocks (journal)
open HistoryNet (Check compact records)
open HistoryIntervals (search)

theorem conflict {floor retained} (bs : List Batch)
    (path : HistoryRounds.Timeline floor retained (journal (bs.map build)))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {g : K} (held : live d g) (s : Values) (t : Trace)
    {ranges points} (tr : Track t.reads ranges points)
    (disk : Nat → List (List Delta))
    (faithful : ∀ k, touches t k → (disk k).flatten = compact (records s k
      (((needed g.val retained).filter (fun z =>
        search (plan tr) (extend points t.edits) z.lo z.hi)).map Segment.rows).flatten)) :
    Check (plan tr) (extend points t.edits) disk ↔
      Valid s (run s ((bs.filter (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t :=
  HistoryNet.conflict bs path scan ps covered eq held s t (plan tr) _
    (exact_keys tr) disk faithful

end PersistCollectionsProofKernel.HistoryRequests
