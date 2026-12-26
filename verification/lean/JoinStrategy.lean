import Joining

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.JoinPlanning
open Aeneas Aeneas.Std Result Joining
open joining (JoinStrategy)

def allowed (e h o i : Bool) : JoinStrategy → Prop
  | .NestedLoop => True
  | .Hash => e ∧ h
  | .Merge => e ∧ o
  | .Index => e ∧ i
  | .Auto => False

def policy (q : JoinStrategy) (e h o i : Bool) : Option JoinStrategy :=
  match q with
  | .Auto => some (if e && i then .Index else if e && o then .Merge else
                     if e && h then .Hash else .NestedLoop)
  | .NestedLoop => some q
  | .Hash => if e && h then some q else none
  | .Merge => if e && o then some q else none
  | .Index => if e && i then some q else none

theorem selection (q : JoinStrategy) (e h o i : Bool) :
    joining.choose q e h o i = ok (policy q e h o i) := by
  cases q <;> cases e <;> cases h <;> cases o <;> cases i <;> rfl

theorem compatible {q s : JoinStrategy} {e h o i : Bool}
    (a : joining.choose q e h o i = ok (some s)) : allowed e h o i s := by
  rw [selection, Result.ok.injEq] at a
  cases q <;> cases e <;> cases h <;> cases o <;> cases i <;>
    simp [policy] at a <;> subst s <;> simp [allowed]

variable {K L R : Type} [LinearOrder K]
def hits (r : R → K) (k : K) (ys : List R) := ys.filter fun y => decide (k = r y)
def probe (l : L → K) (xs : List L) (lookup : K → List R) :=
  xs.flatMap fun x => (lookup (l x)).map (Prod.mk x)

theorem reference (l : L → K) (r : R → K) (xs : List L) (ys : List R) :
    pairs xs ys (fun x y => decide (l x = r y)) =
      probe l xs (fun k => hits r k ys) := by
  simp [pairs, cross, List.filter_flatMap, List.filter_map, hits, probe, Function.comp_def]

def post (r : R → K) (d : K → List R) (y : R) (k : K) :=
  if k = r y then d k ++ [y] else d k

theorem postings (r : R → K) (ys : List R) (d : K → List R) (k : K) :
    ys.foldl (post r) d k = d k ++ hits r k ys := by
  induction ys generalizing d with
  | nil => simp [hits]
  | cons y ys ih =>
    rw [List.foldl_cons, ih]
    by_cases a : k = r y <;> simp [hits, post, a]

def build (r : R → K) (ys : List R) := ys.foldl (post r) (fun _ => [])

theorem built (r : R → K) (ys : List R) :
    build r ys = fun k => hits r k ys := by
  funext k
  simp [build, postings]

/-- Even coarse buckets are safe when candidates are checked by key. -/
def hashLookup (hash : K → Nat) (r : R → K) (ys : List R) (k : K) :=
  hits r k (build (hash ∘ r) ys (hash k))

theorem hash_correct (hash : K → Nat) (r : R → K) (ys : List R) :
    hashLookup hash r ys = fun k => hits r k ys := by
  funext k
  simp only [hashLookup, built, hits, List.filter_filter]
  apply List.filter_congr
  intro y _
  by_cases a : k = r y <;> simp [a]

def sorted (r : R → K) (ys : List R) := ys.Pairwise fun a b => r a ≤ r b

/-- Equal run and the remaining suffix starting at that run. Keeping the
    run available lets repeated left keys replay every right occurrence. -/
def advance (r : R → K) (k : K) : List R → List R × List R
  | [] => ([], [])
  | y :: ys =>
    if r y < k then advance r k ys
    else if r y = k then (y :: (advance r k ys).1, y :: ys)
    else ([], y :: ys)

theorem cursor (r : R → K) (k : K) (ys : List R) (s : sorted r ys) :
    (advance r k ys).1 = hits r k ys ∧ sorted r (advance r k ys).2 ∧
    ∀ j, k ≤ j → hits r j (advance r k ys).2 = hits r j ys := by
  induction ys with
  | nil => simp [advance, sorted, hits]
  | cons y ys ih =>
    obtain ⟨bound, tail⟩ := List.pairwise_cons.mp s
    obtain ⟨a,b,c⟩ := ih tail
    rcases lt_trichotomy (r y) k with d|d|d
    · rw [advance, ite_eq_left d]
      refine ⟨?_, b, ?_⟩
      · simp [a, hits, d.ne']
      · intro j hj
        rw [c j hj]
        simp [hits, (lt_of_lt_of_le d hj).ne']
    · rw [advance, ite_eq_right (not_lt_of_ge d.ge), ite_eq_left d]
      exact ⟨by simp [a, hits, d], s, fun _ _ => rfl⟩
    · rw [advance, ite_eq_right d.not_gt, ite_eq_right d.ne']
      refine ⟨?_, s, fun _ _ => rfl⟩
      symm
      apply List.filter_eq_nil_iff.mpr
      intro z hz
      have lt : k < r z := by
        rcases List.mem_cons.mp hz with h|h
        · exact h ▸ d
        · exact lt_of_lt_of_le d (bound z h)
      simp [lt.ne]

def merge (l : L → K) (r : R → K) : List L → List R → List (L × R)
  | [], _ => []
  | x :: xs, ys =>
    let p := advance r (l x) ys
    p.1.map (Prod.mk x) ++ merge l r xs p.2

theorem merge_correct (l : L → K) (r : R → K) (xs : List L) (ys : List R)
    (sx : sorted l xs) (sy : sorted r ys) :
    merge l r xs ys = probe l xs (fun k => hits r k ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨bound, tail⟩ := List.pairwise_cons.mp sx
    obtain ⟨a,b,c⟩ := cursor r (l x) ys sy
    simp only [merge, a, ih _ tail b, probe, List.flatMap_cons]
    congr 1
    apply List.flatMap_congr
    intro z hz
    rw [c _ (bound z hz)]

variable (l : L → K) (r : R → K) (xs : List L) (ys : List R)
  (rel : L → R → Bool) (hash : K → Nat)

def execute : JoinStrategy → List (L × R)
  | .Auto => [] -- excluded by compatible
  | .NestedLoop => pairs xs ys rel
  | .Hash => probe l xs (hashLookup hash r ys)
  | .Merge => merge l r xs ys
  | .Index => probe l xs (build r ys)

variable {q s : JoinStrategy} {e h o i : Bool}
  (chosen : joining.choose q e h o i = ok (some s))
  (keys : e → rel = fun x y => decide (l x = r y))
  (order : o → sorted l xs ∧ sorted r ys)

include chosen keys order in
theorem equivalent :
    execute l r xs ys rel hash s = pairs xs ys rel := by
  have a := compatible chosen
  cases s with
  | Auto => exact False.elim a
  | NestedLoop => rfl
  | Hash => simp only [execute, hash_correct, keys a.1, reference]
  | Index => simp only [execute, built, keys a.1, reference]
  | Merge =>
    obtain ⟨sx,sy⟩ := order a.2
    rw [execute, merge_correct l r xs ys sx sy, keys a.1, reference]

include chosen keys order in
theorem count_pairs [DecidableEq L] [DecidableEq R] (x : L) (y : R) :
    (execute l r xs ys rel hash s).count (x,y) =
      if rel x y then xs.count x * ys.count y else 0 := by
  rw [equivalent l r xs ys rel hash chosen keys order, Joining.multiplicity]

include chosen keys order in
theorem pipeline {A B : Type} (f : L × R → B) (step : A → B → A) (init : A) :
    ((execute l r xs ys rel hash s).map f).foldl step init =
      ((pairs xs ys rel).map f).foldl step init := by
  rw [equivalent l r xs ys rel hash chosen keys order]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.JoinPlanning
