import JoinOptimizer

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.JoinOrdering

variable {A B C K : Type}

theorem distribute (ys : List B) (f g : B → List C) :
    (ys.flatMap fun y => f y ++ g y).Perm (ys.flatMap f ++ ys.flatMap g) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    apply List.Perm.append_left
    refine (ih.append_left _).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem exchange (xs : List A) (ys : List B) (f : A → B → List C) :
    (xs.flatMap fun x => ys.flatMap (f x)).Perm
      (ys.flatMap fun y => xs.flatMap fun x => f x y) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (ih.append_left _).trans (distribute ys (f x) _).symm

variable [DecidableEq K] (rows : Nat → List (K × Nat)) (cols : List Nat)

/-- Each occurrence carries its original position. The first choice binds
    the shared key. Later choices filter against it before extending the tuple. -/
def enumerate : List Nat → Option K → (Nat → Nat) → List (List Nat)
  | [], _, ids => [cols.map ids]
  | t :: ts, key, ids =>
    (rows t).flatMap fun row =>
      if key = none ∨ key = some row.1 then
        enumerate ts (some row.1) (Function.update ids t row.2)
      else []

theorem invariant {p q : List Nat} (perm : p.Perm q) (nd : p.Nodup)
    (key : Option K) (ids : Nat → Nat) :
    (enumerate rows cols p key ids).Perm (enumerate rows cols q key ids) := by
  induction perm generalizing key ids with
  | nil => exact .refl _
  | cons t _ ih =>
    simp only [enumerate]
    apply List.Perm.flatMap_left
    intro a _
    split
    · exact ih (List.nodup_cons.mp nd).2 _ _
    · exact .refl _
  | trans p _ ih jh => exact (ih nd key ids).trans (jh (p.nodup nd) key ids)
  | swap x y ts =>
    have ne : y ≠ x := by simp at nd; exact nd.1
    simp only [enumerate]
    simp_rw [show ∀ (b : Prop) [Decidable b] (l : List (K × Nat))
        (f : K × Nat → List (List Nat)),
        (if b then l.flatMap f else []) = l.flatMap (fun z => if b then f z else []) from
        fun b _ l f => by by_cases hb : b <;> simp [hb]]
    refine (exchange _ _ _).trans ?_
    apply List.Perm.flatMap_left
    intro a _
    apply List.Perm.flatMap_left
    intro b _
    rw [Function.update_comm ne]
    by_cases e : a.1 = b.1
    · simp [e]
    · simp [e,Ne.symm e]

def canonical (tuples : List (List Nat)) :=
  tuples.mergeSort (fun a b => decide (a ≤ b))

theorem canonical_sorted (ts : List (List Nat)) :
    (canonical ts).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : List Nat => decide (a ≤ b))
    (by simp; exact fun _ _ _ => le_trans)
    (by simp; exact le_total) ts
  simpa [canonical] using h

/-- Both orders are permutations of the same declaration. Sorting the
    position vectors restores left-major order without removing duplicates. -/
theorem same_result {p q : List Nat} (nd : cols.Nodup)
    (hp : cols.Perm p) (hq : cols.Perm q) :
    canonical (enumerate rows cols p none (fun _ => 0)) =
    canonical (enumerate rows cols q none (fun _ => 0)) := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (canonical_sorted _) (canonical_sorted _)
  exact (List.mergeSort_perm _ _).trans
    ((invariant rows cols (hp.symm.trans hq) (hp.nodup nd) _ _).trans
      (List.mergeSort_perm _ _).symm)


theorem filter_bind {α β : Type} (xs : List α) (p : α → Bool) (f : α → List β) :
    (xs.filter p).flatMap f = xs.flatMap (fun x => if p x then f x else []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

open Aeneas Aeneas.Std Result

/-- Materialized intermediate rows remember the shared key and the slots
    already chosen. Completing one row at a time is the recursive model. -/
abbrev PartialRow (K : Type) := K × (Nat → Nat)

def finish (ts : List Nat) (prefixRows : List (PartialRow K)) :=
  prefixRows.flatMap fun p => enumerate rows cols ts (some p.1) p.2

def extend (t : Nat) (pair : PartialRow K × (K × Nat)) : PartialRow K :=
  (pair.1.1, Function.update pair.1.2 t pair.2.2)

/-- A costed binary join followed by the remaining joins is equivalent to
    enumerating the next dimension directly for every intermediate row. -/
theorem binary_step [LinearOrder K] (t : Nat) (ts : List Nat)
    (ps : List (PartialRow K)) (hash : K → Nat) (h o i : Bool)
    (ord : o → JoinPlanning.sorted Prod.fst ps ∧ JoinPlanning.sorted Prod.fst (rows t))
    (scores : JoinPlanning.Scores) :
    ∃ pairs, JoinPlanning.runJoin Prod.fst Prod.fst ps (rows t) hash h o i scores = ok pairs ∧
      finish rows cols ts (pairs.map (extend t)) = finish rows cols (t :: ts) ps := by
  refine ⟨_,JoinPlanning.correct _ _ _ _ hash h o i ord scores,?_⟩
  simp [finish, Joining.pairs, Joining.cross, List.filter_flatMap, List.filter_map,
    List.flatMap_assoc, List.flatMap_map, filter_bind, extend, enumerate,
    Function.comp_def]
  apply List.flatMap_congr
  intro x _
  apply List.flatMap_congr
  intro y _
  by_cases e : x.1 = y.1 <;> simp [e]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.JoinOrdering
