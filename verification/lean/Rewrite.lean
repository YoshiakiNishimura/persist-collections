import Optimization

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.Rewrite
open Planner Aeneas Aeneas.Std Result Optimization

variable {T U A : Type}

/-- The order hint affects work only. Both tests are total pure functions. -/
def combine (swap : Bool) (p q : T → Bool) (x : T) :=
  if swap then q x && p x else p x && q x

theorem reorder (swap : Bool) (p q : T → Bool) :
    combine swap p q = fun x => p x && q x := by
  funext x
  cases swap <;> simp [combine,Bool.and_comm]

theorem restrict_pair (xs : List T) (swap : Bool) (p q : T → Bool) :
    (xs.filter p).filter q = xs.filter (combine swap p q) := by
  simp only [reorder,List.filter_filter,Bool.and_comm]

theorem restrictions (xs : List T) (ps : List (T → Bool)) :
    ps.foldl (fun ys p => ys.filter p) xs = xs.filter (fun x => ps.all (fun p => p x)) := by
  induction ps generalizing xs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons,ih,List.all_cons,List.filter_filter,Bool.and_comm]

/-- Two restrictions followed by a map and an ordered fold, versus one
    restriction and a fold with the projection inside the reducer. -/
theorem pipeline (xs : List T) (p q : T → Bool) (swap : Bool)
    (f : T → U) (init : A) (step : A → U → A) :
    Mapping.pipeline (Mapping.selected Folding.source) ⟨xs,p⟩ q f init step =
    folding.fold (Mapping.selected Folding.source) Folding.reducer
      ⟨xs,combine swap p q⟩ init (fun a x => step a (f x)) := by
  rw [Mapping.pipeline_spec ((Mapping.source_list xs).restrict p),
      ((Mapping.source_list xs).restrict (combine swap p q)).fold,
      restrict_pair xs swap p q,List.foldl_map]

/-- The optimizer may swap the disk and latency tests. Other bounds
    (CPU, memory, sync) are unchanged. -/
theorem optimizer (xs : List T) (prefixOk disk latency sync : T → Bool)
    (swap : Bool) (beats : T → T → Bool) (score : T → Nat) (old : Option T) :
    let before := fun x => prefixOk x && (disk x && latency x) && sync x
    let after := fun x => prefixOk x && combine swap disk latency x && sync x
    folding.fold (Mapping.selected Folding.source) Folding.reducer
      ⟨xs,keep after beats xs⟩ (none,false)
      (fun a x => reduce old a (project score old x)) =
    Mapping.pipeline Folding.source xs (keep before beats xs)
      (project score old) (none,false) (reduce old) := by
  rw [reorder]
  dsimp only
  exact (Mapping.fusion ((Mapping.source_list xs).restrict _) _ _ _).symm

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.Rewrite
