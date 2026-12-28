import HistoryCounts

namespace PersistCollectionsProofKernel.HistoryMarked
open Aeneas Aeneas.Std Result HistoryPins HistoryCounts
open Maintenance.Allocator.Mutation.Recursive.Routing
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

theorem lastAtMost (xs : List Nat) (g j : Nat) (sorted : xs.Pairwise (· ≤ ·))
    (hj : j < xs.length) (endEq : references xs g = j + 1) :
    xs[j] = g ↔ g ∈ xs := by
  constructor
  · intro eq
    rw [← eq]
    exact List.getElem_mem hj
  · intro mem
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem mem
    have le := (cutAt xs g sorted i hi).mp eq.le
    have lower : xs[i] ≤ xs[j] :=
      sorted.rel_get_of_le (a := ⟨i,hi⟩) (b := ⟨j,hj⟩) (show i ≤ j by omega)
    have upper := (cutAt xs g sorted j hj).mpr (by omega)
    omega

theorem exactMembership (p : Slice K) (g : K) (sorted : (roots p).Pairwise (· ≤ ·))
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits) :
    history_gc.marked p g = ok (decide (g.val ∈ roots p)) := by
  obtain ⟨n,run,count,bound⟩ := counted p g sorted room
  rw [history_gc.marked,run,bind_ok]
  by_cases zero : n = 0#usize
  · subst n
    have absent : g.val ∉ roots p := by
      intro mem
      obtain ⟨i,hi,eq⟩ := List.getElem_of_mem mem
      have le := (cutAt _ _ sorted i hi).mp eq.le
      rw [← count] at le
      simp at le
    simp [absent]
  · have pos : 0 < n.val := Nat.pos_of_ne_zero (fun h => zero (UScalar.eq_of_val_eq h))
    obtain ⟨j,sub,val⟩ := minus n 1#usize pos
    change j.val = n.val - 1 at val
    have hj : j.val < p.val.length := by omega
    have iff := lastAtMost (roots p) g.val j.val sorted (by simpa [roots] using hj) (by omega)
    simp only [roots,List.getElem_map] at iff
    have same : p.val[j.val] = g ↔ g.val ∈ roots p :=
      ⟨fun eq => iff.mp (by rw [eq]),fun h => UScalar.eq_of_val_eq (iff.mpr h)⟩
    simp [zero,sub,Slice.index_usize,List.getElem?_eq_getElem hj,same]

open HistoryLinks (Node walk walk_spec)

theorem fromWalk {read : Node → Option Node} {stop : K} {x last : Node} {gs : List Nat}
    (done : walk read stop x = some (last,gs)) (p : Slice K) (g : K)
    (packed : roots p = gs.reverse)
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits) :
    history_gc.marked p g = ok (decide (g.val ∈ gs)) := by
  have sorted : (roots p).Pairwise (· ≤ ·) := by
    rw [packed,List.pairwise_reverse]
    exact (walk_spec read stop x last gs done).2.1.imp (fun h => Nat.le_of_lt h)
  rw [exactMembership p g sorted room,packed]
  simp

theorem sameRemoval {read : Node → Option Node} {stop : K} {x last : Node} {gs : List Nat}
    (done : walk read stop x = some (last,gs)) (p : Slice K) (g cut now : K)
    (packed : roots p = gs.reverse)
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits) (empty : Bool) :
    (history_gc.marked p g >>= fun live => history_gc.removable (some g) live cut now empty) =
      history_gc.removable (some g) (decide (g.val ∈ gs)) cut now empty := by
  simp [fromWalk done p g packed room]

end PersistCollectionsProofKernel.HistoryMarked
