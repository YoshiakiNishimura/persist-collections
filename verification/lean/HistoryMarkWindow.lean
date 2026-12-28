import HistoryPinOrder

namespace PersistCollectionsProofKernel.HistoryMarkWindow
open HistoryLinks

def window (lo hi : Nat) (ids : List Nat) :=
  if lo < hi then ids.filter (HistoryWindow.inside lo hi) else []

theorem member (lo hi g : Nat) (ids : List Nat) :
    g ∈ window lo hi ids ↔ g ∈ ids ∧ lo ≤ g ∧ g < hi := by
  unfold window
  split
  · simp [HistoryWindow.inside]
  · simp; omega

-- Visitor membership is checked on the predecessor, not the source node.
-- Missing files and invalid links both reject the walk.
def available (read : Node → Option Node) (ids : List Nat) (x : Node) :=
  (read x).filter fun y => ids.contains y.generation.val

theorem sameWalk (read : Node → Option Node) (ids : List Nat) (stop : K)
    (hi : Nat) (x : Node) (bound : x.generation.val ≤ hi) :
    walk (available read (window stop.val hi ids)) stop x =
      walk (available read ids) stop x := by
  conv => lhs; rw [walk]
  conv => rhs; rw [walk]
  split
  · rfl
  split
  · rfl
  unfold available
  cases read x with
  | none => rfl
  | some y =>
    by_cases valid : ValidLink stop x y
    · have lo := valid.2.1
      have lt := Nat.lt_of_lt_of_le valid.2.2.1 bound
      by_cases present : y.generation.val ∈ ids
      · have inside := (member _ _ _ _).mpr ⟨present,lo,lt⟩
        have ih := sameWalk read ids stop hi y lt.le
        unfold available at ih
        simp [Option.filter,inside,present,valid] at ih ⊢
        rw [ih]
      · have missing : y.generation.val ∉ window stop.val hi ids := by simp [member,present]
        simp [Option.filter,present,missing]
    · by_cases present : y.generation.val ∈ ids <;>
        by_cases inside : y.generation.val ∈ window stop.val hi ids <;>
          simp [Option.filter,inside,present,valid]
termination_by x.generation.val - stop.val
decreasing_by
  have := valid.2.1
  have := valid.2.2.1
  omega

open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

theorem windowConflict {ctx : HistorySweep.Context} {c final : HistorySweep.Counts}
    {events} (run : HistorySweep.Prefix ctx c events final)
    (pins chain ids : List Nat) (read : Node → Option Node) (stop : K) (x last : Node)
    (done : walk (available read (window stop.val x.generation.val ids)) stop x = some (last,chain))
    (bound : ctx.live = protect .markSweep ctx.current.val pins chain)
    (b : Nat) (live : b ∈ pins) (log : List Segment)
    (complete : ∀ z ∈ log, b ≤ z.base → z.base ∈ chain)
    (s : Values) (t : Trace) (q : Query t) :
    HistoryValid s (((needed b (HistorySweep.remaining events log)).filter
      (intersects q)).map Segment.rows) t ↔
      Valid s (current s ((needed b log).map Segment.rows)) t := by
  rw [sameWalk read ids stop _ x (le_refl _)] at done
  exact traced_equivalent run pins chain (available read ids) stop x last done bound
    b live log complete s t q

end PersistCollectionsProofKernel.HistoryMarkWindow
