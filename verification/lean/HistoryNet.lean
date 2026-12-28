import HistoryBuckets

namespace PersistCollectionsProofKernel.HistoryNet
open PersistCollections.BPlusTree.Cow.Sessions (Change Values put run)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC

-- One lookup in the batch and net maps. Outer none is no entry.
def forward : Delta → Delta → Delta
  | a, none => a
  | none, some (old,new) => some (old,new)
  | some (first,_), some (_,new) => some (first,new)

def backward : Delta → Delta → Delta
  | newer, none => newer
  | none, some (old,new) => some (old,new)
  | some (_,last), some (old,_) => some (old,last)

theorem assoc (a b c : Delta) : combine (combine a b) c = combine a (combine b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem batch (xs : List Delta) (a : Delta) :
    xs.foldl forward a = combine a (xs.foldr combine none) := by
  induction xs generalizing a with
  | nil => cases a <;> rfl
  | cons x xs ih =>
    have step : forward a x = combine a x := by cases a <;> cases x <;> rfl
    rw [List.foldl_cons,ih,step,assoc,List.foldr_cons]

def net (groups : List (List Delta)) :=
  groups.reverse.foldl (fun acc rows => backward acc (rows.foldl forward none)) none

theorem chronological (groups : List (List Delta)) :
    net groups = groups.flatten.foldr combine none := by
  induction groups with
  | nil => rfl
  | cons xs rest ih =>
    have step (a b : Delta) : backward a b = combine b a := by cases a <;> cases b <;> rfl
    simp only [net,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,
      step,batch, List.flatten_cons,List.foldr_append]
    simp only [net,step,batch] at ih
    rw [ih]
    generalize rest.flatten.foldr combine none = z
    clear ih
    induction xs with
    | nil => rfl
    | cons x xs ih => change combine (combine x (xs.foldr combine none)) z = combine x (xs.foldr combine z); rw [assoc]; exact congrArg (combine x) ih

def records (s : Values) (k : Nat) : List Change → List Delta
  | [] => []
  | e::xs => (if k = e.1 then some (s k,e.2) else none) :: records (put s e) k xs

theorem recorded (s : Values) (k : Nat) (xs : List Change) :
    (records s k xs).foldr combine none = record s k xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih => rw [records,List.foldr_cons,ih,record]

theorem fold_tail (xs : List Delta) (z : Delta) :
    xs.foldr combine z = combine (xs.foldr combine none) z := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,ih,List.foldr_cons,assoc]

theorem split_records (s : Values) (k : Nat) (xs ys : List Change) :
    records s k (xs ++ ys) = records s k xs ++ records (run s xs) k ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih => simp [records,ih,run]

theorem flattened (s : Values) (k : Nat) (vs : List (List Change)) :
    (records s k vs.flatten).foldr combine none = history s k vs := by
  induction vs generalizing s with
  | nil => rfl
  | cons xs vs ih =>
    rw [List.flatten_cons,split_records,List.foldr_append,ih,fold_tail,recorded,history]

open HistoryIntervals (Plan requests search hit)

def Check {ranges} (p : Plan ranges) (points : List Nat) (disk : Nat → List (List Delta)) :=
  ∀ k, unchanged (if search p points k k then net (disk k) else none)

def compact (xs : List Delta) := xs.filter Option.isSome

theorem compact_eq (xs : List Delta) :
    (compact xs).foldr combine none = xs.foldr combine none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [compact] at * <;> rw [ih]; rfl

theorem validation {ranges} (p : Plan ranges) (points : List Nat)
    (s : Values) (vs : List (List Change)) (t : Trace)
    (exactKeys : ∀ k, hit (requests ranges points) k k ↔ touches t k)
    (disk : Nat → List (List Delta))
    (faithful : ∀ k, touches t k → (disk k).flatten = compact (records s k vs.flatten)) :
    Check p points disk ↔ HistoryValid s vs t := by
  unfold Check HistoryValid
  apply forall_congr'
  intro k
  have eq := (HistoryIntervals.search_spec p points (Nat.le_refl k)).trans (exactKeys k)
  by_cases h : touches t k
  · rw [ite_eq_left (eq.mpr h),chronological,faithful k h,compact_eq,flattened]
    simp [h]
  · simp [show search p points k k = false from Bool.eq_false_iff.mpr (mt eq.mp h),h,unchanged]

open HistorySweep (K)
open HistoryHolders (Probes Covered live)
open HistoryBuckets (Batch build)
open HistoryBlocks (journal)

theorem conflict {floor retained} (bs : List Batch)
    (path : HistoryRounds.Timeline floor retained (journal (bs.map build)))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {g : K} (held : live d g) (s : Values) (t : Trace)
    {ranges} (p : Plan ranges) (points : List Nat)
    (exactKeys : ∀ k, hit (requests ranges points) k k ↔ touches t k)
    (disk : Nat → List (List Delta))
    (faithful : ∀ k, touches t k → (disk k).flatten = compact (records s k
      (((needed g.val retained).filter (fun z => search p points z.lo z.hi)).map Segment.rows).flatten)) :
    Check p points disk ↔ Valid s (run s ((bs.filter
      (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t := by
  let q : Query t := ⟨requests ranges points, fun k hk => (exactKeys k).mpr hk⟩
  exact (validation p points s _ t exactKeys disk faithful).trans
    (HistoryBuckets.conflict bs path scan ps covered eq held s t q p points rfl)

end PersistCollectionsProofKernel.HistoryNet
