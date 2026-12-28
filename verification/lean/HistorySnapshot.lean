import HistoryAnchor

namespace PersistCollectionsProofKernel.HistorySnapshot
open Aeneas Aeneas.Std Result
open HistoryAnchor (Current Transitions recover selected)
open HistoryLinks (Node)
open HistorySweep (K)

def guard (x y : Node) (oldEnd newEnd : K) :=
  same_snapshot x.generation x.arena oldEnd y.generation y.arena newEnd

theorem exactGuard (x y : Node) (oldEnd newEnd : K) :
    guard x y oldEnd newEnd = ok true ↔
      x.generation = y.generation ∧ x.arena = y.arena ∧ oldEnd = newEnd := by
  unfold guard same_snapshot
  split <;> simp_all
  split <;> simp_all

-- A failed slot write can leave the generation unchanged, but cannot
-- install another manifest under the old generation.
theorem identity {s x t y} (ok : Current s x) (steps : Transitions s x t y)
    (same : x.generation = y.generation) : x = y := by
  induction steps with
  | start => rfl
  | step prior succ out ih =>
    cases out with
    | rejected | unchanged => exact ih same
    | installed =>
      have le := (HistoryAnchor.monotone ok prior).2
      simp only [selected] at same
      rw [same] at le
      omega

theorem accepted {s x t y} (ok : Current s x) (steps : Transitions s x t y)
    (oldEnd newEnd : K) :
    recover t = some y ∧
      (guard x y oldEnd newEnd = Result.ok true ↔ x = y ∧ oldEnd = newEnd) := by
  refine ⟨HistoryAnchor.reads (HistoryAnchor.monotone ok steps).1,?_⟩
  rw [exactGuard]
  constructor
  · rintro ⟨gen,_,extent⟩
    exact ⟨identity ok steps gen,extent⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

theorem recycled {x y : Node} (lt : x.generation.val < y.generation.val)
    (oldEnd newEnd : K) : guard x y oldEnd newEnd = ok false := by
  have ne : x.generation ≠ y.generation := by
    intro eq
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  simp [guard,same_snapshot,ne]

end PersistCollectionsProofKernel.HistorySnapshot
