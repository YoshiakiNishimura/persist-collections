import Adaptive
import Mapping

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.Optimization
open Planner Aeneas Aeneas.Std Result
open scoped Classical

variable {P : Type} (eligible : P → Bool) (beats : P → P → Bool)

/-- Previous filter tested whether any feasible path strictly dominated p. -/
def original (xs : List P) (p : P) :=
  eligible p && !(xs.any (fun q => eligible q && beats q p))

def keep (xs : List P) (p : P) :=
  eligible p && (xs.filter (fun q => eligible q && beats q p)).isEmpty

theorem same_filter (xs : List P) :
    keep eligible beats xs = original eligible beats xs := by
  funext p
  unfold keep original
  congr 1
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : eligible a && beats a p <;> simp [List.filter,h,ih]

variable (score : P → Nat) (old : Option P)

noncomputable def mark (p : P) : Bool := decide (some p = old)

/-- The old loop retained the first minimum, preferring the incumbent on ties. -/
noncomputable def legacy (a : Option P) (p : P) : Option P :=
  match a with
  | none => some p
  | some q => if score p < score q ∨
      (score p = score q ∧ some p = old ∧ some q ≠ old) then some p else some q

abbrev Key := Nat × Nat
noncomputable def project (p : P) : Key × P :=
  ((score p, if some p = old then 0 else 1), p)

def earlier (x y : Key) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

noncomputable def reduce (a : Option (Key × P) × Bool) (x : Key × P) :=
  let winner := match a.1 with
    | none => x
    | some prev => if earlier x.1 prev.1 then x else prev
  (some winner, a.2 || mark old x.2)

theorem one (a : Option P) (seen : Bool) (p : P) :
    reduce old (a.map (project score old), seen) (project score old p) =
      ((legacy score old a p).map (project score old), seen || mark old p) := by
  cases a with
  | none => rfl
  | some q =>
    simp only [reduce,Option.map_some, legacy,project,earlier]
    split_ifs <;> simp only [Option.map_some,project] <;> grind

theorem loop (xs : List P) (a : Option P) (seen : Bool) :
    (xs.map (project score old)).foldl (reduce old) (a.map (project score old),seen) =
      ((xs.foldl (legacy score old) a).map (project score old), seen || xs.any (mark old)) := by
  induction xs generalizing a seen with
  | nil => simp
  | cons p xs ih => simp only [List.map,List.foldl_cons,one,ih,List.any_cons,Bool.or_assoc]

theorem composed (xs : List P) :
    Mapping.pipeline Folding.source xs (keep eligible beats xs) (project score old)
      (none,false) (reduce old) =
    let ys := xs.filter (original eligible beats xs)
    ok ((ys.foldl (legacy score old) none).map (project score old),ys.any (mark old)) := by
  rw [Mapping.pipeline_spec (Mapping.source_list xs),same_filter]
  simpa using congrArg Result.ok (loop score old (xs.filter (original eligible beats xs)) none false)

theorem legacy_prefer (incumbent a : P) (xs : List P) :
    (a::xs).foldl (legacy score (some incumbent)) none =
      some (xs.foldl (prefer score incumbent) a) := by
  have aux (p q : P) : legacy score (some incumbent) (some p) q =
      some (prefer score incumbent p q) := by
    simp only [legacy,prefer,Option.some.injEq]
    split_ifs <;> grind
  simp only [List.foldl_cons,legacy]
  induction xs generalizing a with
  | nil => rfl
  | cons p xs ih => simp only [List.foldl_cons,aux,ih]

def paths (d : Decision P Y) := d.request.best :: d.alternatives.map Subtype.val

theorem mem_feasible (d : Decision P Y) (b : Budget) (p : P) :
    feasible d b p ↔ p ∈ paths d ∧ b (d.estimate p) := by
  have valid (h : p ∈ paths d) : d.request.valid p := by
    simp only [paths,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨q,_,rfl⟩
    · exact d.request.eligible
    · exact q.property
  unfold feasible
  rw [← List.mem_cons]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,valid h.1,h.2⟩⟩

theorem frontier_iff (d : Decision P Y) (b : Budget) (p : P) :
    p ∈ (paths d).filter (keep (fun x => decide (b (d.estimate x)))
      (fun x y => decide (Dominates (d.estimate x) (d.estimate y))) (paths d)) ↔
    frontier d b p := by
  rw [same_filter]
  simp [frontier,original,mem_feasible]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.Optimization
