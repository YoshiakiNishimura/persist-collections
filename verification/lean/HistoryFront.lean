import HistoryOrder

namespace PersistCollectionsProofKernel.HistoryFront
open Aeneas Aeneas.Std Result
open HistorySweep (K Context)
open HistoryOrder (Walk accepts candidatesOf Candidate)

def lt (a b : K) := a.val < b.val
def le (a b : K) := a.val ≤ b.val

-- The tail is never sorted at runtime. Sorting a copy in the specification
-- gives a witness that the selected prefix agrees with the full ordering.
theorem partition {full front tail : List K} (sorted : full.Pairwise lt)
    (permutation : (front ++ tail).Perm full)
    (ordered : front.Pairwise lt) (separated : ∀ a ∈ front, ∀ b ∈ tail, lt a b)
    (budget : Nat) (count : front.length = min budget full.length) :
    front = full.take budget := by
  let suffix := tail.mergeSort (fun a b => decide (a.val ≤ b.val))
  have perm : suffix.Perm tail := List.mergeSort_perm _ _
  have asc : suffix.Pairwise le := by
    let : _root_.Std.Total (fun a b : K => a.val ≤ b.val) := ⟨fun a b => Nat.le_total _ _⟩
    let : IsTrans K (fun a b => a.val ≤ b.val) := ⟨fun _ _ _ => Nat.le_trans⟩
    exact List.pairwise_mergeSort' (fun a b : K => a.val ≤ b.val) tail
  have weaker : ∀ {a b : K}, lt a b → le a b := fun {_ _} h => Nat.le_of_lt h
  have joined : (front ++ suffix).Pairwise le := by
    rw [List.pairwise_append]
    exact ⟨ordered.imp weaker,asc,fun a ha b hb => weaker (separated a ha b (perm.mem_iff.mp hb))⟩
  have eq : front ++ suffix = full :=
    List.Perm.eq_of_pairwise
      (fun _ _ _ _ x y => UScalar.eq_of_val_eq (Nat.le_antisymm x y))
      joined (sorted.imp weaker) ((perm.append_left front).trans permutation)
  rw [← eq] at count ⊢
  simp only [List.length_append] at count
  rw [List.take_append,List.take_of_length_le (by omega : front.length ≤ budget)]
  by_cases h : budget = front.length
  · simp [h]
  · have nil : suffix = [] := List.length_eq_zero_iff.mp (by omega)
    simp [nil]

def eligible (ctx : Context) (k : K) := accepts ctx (some k)

theorem filtered (ctx : Context) (xs : List K) (n : Nat) :
    (candidatesOf xs n).filter (accepts ctx) =
      candidatesOf (xs.filter (eligible ctx)) n := by
  unfold candidatesOf
  rw [List.filter_append,List.filter_map]
  rw [List.filter_eq_self.mpr (show ∀ k ∈ List.replicate n (none : Candidate), accepts ctx k = true from
    fun k hk => by rw [(List.mem_replicate.mp hk).2]; rfl)]
  rfl

theorem keep_stages (xs : List K) (n budget : Nat) :
    (candidatesOf (xs.take budget) n).take budget = (candidatesOf xs n).take budget := by
  by_cases h : xs.length ≤ budget
  · rw [List.take_of_length_le h]
  · unfold candidatesOf
    rw [List.take_append_of_le_length (by simp;omega),
      List.take_append_of_le_length (by simp;omega),List.map_take,List.take_take,min_self]

theorem equivalent (ctx : Context) (ds front tail : List K) (n : Nat)
    (sorted : ds.Pairwise lt)
    (perm : (front ++ tail).Perm (ds.filter (eligible ctx)))
    (ordered : front.Pairwise lt) (sep : ∀ a ∈ front, ∀ b ∈ tail, lt a b)
    (count : front.length = min ctx.budget.val (ds.filter (eligible ctx)).length) :
    ((candidatesOf front n).filter (accepts ctx)).take ctx.budget.val =
      ((candidatesOf ds n).filter (accepts ctx)).take ctx.budget.val := by
  have eq := partition (sorted.filter _) perm ordered sep _ count
  have all : front.filter (eligible ctx) = front := by
    apply List.filter_eq_self.mpr
    intro a ha
    exact (List.mem_filter.mp (perm.mem_iff.mp (List.mem_append_left _ ha))).2
  rw [filtered,filtered,all,eq,keep_stages]

theorem pivot_separates {front rest : List K} {pivot : K}
    (left : ∀ a ∈ front, lt a pivot) (right : ∀ b ∈ rest, lt pivot b) :
    ∀ a ∈ front, ∀ b ∈ pivot::rest, lt a b := by
  intro a ha b hb
  rcases List.mem_cons.mp hb with rfl | mem
  · exact left _ ha
  · exact Nat.lt_trans (left _ ha) (right _ mem)

-- Both the full sort and the partition work on the same input directory.
-- The permutation obligations refer to the underlying Vec primitives.
theorem matches_full {ctx : Context} {input ds front tail : List K} {n : Nat}
    (sorted : ds.Pairwise lt) (full : input.Perm ds)
    (perm : (front ++ tail).Perm (input.filter (eligible ctx)))
    (checked : front.IsChain lt) (sep : ∀ a ∈ front, ∀ b ∈ tail, lt a b)
    (count : front.length = min ctx.budget.val (input.filter (eligible ctx)).length)
    {events final} (run : Walk ctx (0#u64,0#u64) (candidatesOf front n) events final) :
    events.length ≤ ctx.budget.val ∧
    events.map Prod.fst <+: ((candidatesOf ds n).filter (accepts ctx)).take ctx.budget.val ∧
    (events.map Prod.fst).Pairwise HistoryOrder.before := by
  let : Trans lt lt lt := ⟨fun a b => Nat.lt_trans a b⟩
  have same := full.filter (eligible ctx)
  rw [same.length_eq] at count
  have eq := equivalent ctx ds front tail n sorted (perm.trans same) checked.pairwise sep count
  have result := HistoryOrder.incremental checked run
  exact ⟨result.1,by rw [← eq]; exact HistoryOrder.bounded_front run,result.2.2⟩

-- A full heap can reject a later generation before evaluating
-- eligibility. Even if eligible, it stays behind the selected prefix.
theorem heapReject {front tail : List K} {top g : K}
    (upper : ∀ x ∈ front, x.val ≤ top.val) (later : lt top g)
    (sep : ∀ a ∈ front, ∀ b ∈ tail, lt a b) :
    ∀ a ∈ front, ∀ b ∈ g :: tail, lt a b := by
  intro a ha b hb
  rcases List.mem_cons.mp hb with rfl | h
  · exact Nat.lt_of_le_of_lt (upper _ ha) later
  · exact sep a ha b h

theorem heapReplace {rest tail : List K} {top g : K}
    (upper : ∀ x ∈ rest, lt x top) (earlier : lt g top)
    (sep : ∀ a ∈ top :: rest, ∀ b ∈ tail, lt a b) :
    ∀ a ∈ g :: rest, ∀ b ∈ top :: tail, lt a b := by
  intro a ha b hb
  have below : lt a top := by
    rcases List.mem_cons.mp ha with rfl | h
    · exact earlier
    · exact upper _ h
  rcases List.mem_cons.mp hb with rfl | h
  · exact below
  · exact Nat.lt_trans below (sep top (by simp) b h)

end PersistCollectionsProofKernel.HistoryFront
