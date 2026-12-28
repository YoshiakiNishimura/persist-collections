import HistoryMarked
import HistoryMarkWindow

namespace PersistCollectionsProofKernel.HistoryAvailability
open Aeneas Aeneas.Std Result HistoryLinks HistoryCounts

-- A failed growth never exposes the partially populated vector.
def gather (ready : List Nat → Nat → Bool) : List Nat → List Nat → Option (List Nat)
  | [], acc => some acc
  | id::ids, acc =>
    if ready acc id then gather ready ids (acc ++ [id]) else none

theorem gathered (ready : List Nat → Nat → Bool) (ids acc : List Nat) :
    gather ready ids acc = none ∨ gather ready ids acc = some (acc ++ ids) := by
  induction ids generalizing acc with
  | nil => simp [gather]
  | cons id ids ih =>
    rw [gather]
    split
    · simpa using ih (acc ++ [id])
    · exact Or.inl rfl

-- sort_unstable supplies an ordered permutation. Deduplication preserves
-- its membership and order, regardless of the original directory order.
structure Packed (ids : List Nat) (p : Slice K) : Prop where
  exactKeys : ∃ sorted : List Nat, sorted.Perm ids ∧
    sorted.Pairwise (· ≤ ·) ∧ roots p = sorted.dedup
  room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits

theorem probe {ids : List Nat} {p : Slice K} (pack : Packed ids p) (g : K) :
    history_gc.marked p g = ok (decide (g.val ∈ ids)) := by
  obtain ⟨sorted,perm,order,eq⟩ := pack.exactKeys
  have asc : (roots p).Pairwise (· ≤ ·) := by
    rw [eq]
    exact order.sublist (List.dedup_sublist sorted)
  rw [HistoryMarked.exactMembership p g asc pack.room]
  simp [eq,perm.mem_iff]

theorem gatheredProbe {ids out : List Nat} {p : Slice K}
    {ready : List Nat → Nat → Bool} (done : gather ready ids [] = some out)
    (pack : Packed out p) (g : K) :
    history_gc.marked p g = ok (decide (g.val ∈ ids)) := by
  rcases gathered ready ids [] with failure | success
  · rw [failure] at done; contradiction
  rw [success] at done
  cases done
  exact probe pack g

def checkedRead (read : Node → Option Node) (has : K → Bool) (x : Node) :=
  (read x).filter fun y => has y.generation

theorem implements {ids out : List Nat} {p : Slice K}
    {ready : List Nat → Nat → Bool} (done : gather ready ids [] = some out)
    (pack : Packed out p) (has : K → Bool)
    (exec : ∀ g, history_gc.marked p g = ok (has g)) :
    has = fun g => ids.contains g.val := by
  funext g
  have step := exec g
  rw [gatheredProbe done pack] at step
  simp at step
  simp [← step]

open HistoryMarkWindow

theorem packedWalk {ids out : List Nat} {p : Slice K}
    {ready : List Nat → Nat → Bool} (read : Node → Option Node) (stop : K) (x : Node)
    (done : gather ready (window stop.val x.generation.val ids) [] = some out)
    (pack : Packed out p) (has : K → Bool)
    (exec : ∀ g, history_gc.marked p g = ok (has g)) :
    walk (checkedRead read has) stop x = walk (available read ids) stop x := by
  rw [implements done pack has exec]
  exact sameWalk read ids stop _ x (le_refl _)

end PersistCollectionsProofKernel.HistoryAvailability
