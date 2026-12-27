import ReplicaUnifiedOpen
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)
open Replication (chosen bundle)
open ReplicaName ReplicaNamespace ReplicaAdapter ReplicaPipeline

open ReplicaDecimal
namespace HeldRoot

namespace Reopened
variable {diff : Bool}
theorem unifiedCut {s v : Damaged diff} {ps rs bs} (run : UnifiedRun s ps rs bs v)
    (n : Nat) :
    ∃ u rs₁ rs₂ bs₁ bs₂, rs = rs₁ ++ rs₂ ∧ bs = bs₁ ++ bs₂ ∧
      UnifiedRun s (ps.take n) rs₁ bs₁ u ∧ UnifiedRun u (ps.drop n) rs₂ bs₂ v := by
  induction run generalizing n with
  | nil => exact ⟨_,[],[],[],[],rfl,rfl,by simp; exact .nil,by simp; exact .nil⟩
  | repair cmd step tail ih =>
    cases n with
    | zero => exact ⟨_,[],_,[],_,rfl,rfl,.nil,.repair cmd step tail⟩
    | succ n =>
      obtain ⟨u,a,b,c,d,rfl,rfl,left,right⟩ := ih n
      exact ⟨u,_::a,b,c,d,rfl,rfl,.repair cmd step left,right⟩
  | fault cmd tail ih =>
    cases n with
    | zero => exact ⟨_,[],_,[],_,rfl,rfl,.nil,.fault cmd tail⟩
    | succ n =>
      obtain ⟨u,a,b,c,d,rfl,rfl,left,right⟩ := ih n
      exact ⟨u,a,b,_::c,d,rfl,rfl,.fault cmd left,right⟩

  | write cmd step tail ih =>
    cases n with
    | zero => exact ⟨_,[],_,[],_,rfl,rfl,.nil,.write cmd step tail⟩
    | succ n =>
      obtain ⟨u,a,b,c,d,rfl,rfl,left,right⟩ := ih n
      exact ⟨u,_::a,b,c,d,rfl,rfl,.write cmd step left,right⟩

theorem suffixOpen {s t : Damaged diff} {ps log bs} (run : UnifiedRun s ps log bs t)
    (minimum : Word) (pos : 0 < minimum.val)
    (prior : minimum.val ≤ s.recovered.round.head.val) :
    ∀ tails rows, rows.Perm (dirents t.recovered.generations tails) →
      ∀ slots other, readSelected minimum
        (earlyScan (imageEvents rows) (imageEvents rows).length)
        (atHead t.recovered slots other) =
          ok ([roundGen diff t.recovered.round],
            some (raw (log.foldl advanceRead (readState s)).2.val)) := by
  intro tails rows perm slots other
  obtain ⟨_,_,fold,_,_,mon⟩ := unifiedInvariant run
  rw [fold]
  apply readCurrent
  exact (fullOpenIff minimum _ tails rows perm).mpr ⟨pos,le_trans prior mon.2.1⟩

theorem observedPrefix {s t : Damaged diff} {ps log bs} (run : UnifiedRun s ps log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val)
    (n : Nat) :
    ∃ u front back early late,
      log = front ++ back ∧ bs = early ++ late ∧
      UnifiedRun s (ps.take n) front early u ∧ UnifiedRun u (ps.drop n) back late t ∧
      savedFloor start front ≤ u.recovered.round.head.val ∧
      savedFloor start front ≤ savedFloor start log ∧
      u.recovered.round.head.val ≤ t.recovered.round.head.val ∧
      (u.recovered.round.head.val = t.recovered.round.head.val →
        u.recovered.round.bytes = t.recovered.round.bytes) ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version u.recovered)) ∧
      ∀ tails rows, rows.Perm (dirents t.recovered.generations tails) →
        ∀ slots other, readSelected u.recovered.round.head
          (earlyScan (imageEvents rows) (imageEvents rows).length)
          (atHead t.recovered slots other) =
            ok ([roundGen diff t.recovered.round],
              some (raw (log.foldl advanceRead (readState s)).2.val)) := by
  obtain ⟨u,a,b,c,d,eq,batches,left,right⟩ := unifiedCut run n
  obtain ⟨lower,bound,_⟩ := unifiedCTL left start.val prior
  obtain ⟨_,rs,fold,_,_,mon⟩ := unifiedInvariant right
  have high := (ledgerBounds rs _ bound).1
  have positive := lt_of_lt_of_le (lt_of_lt_of_le pos lower) bound
  refine ⟨u,a,b,c,d,eq,batches,left,right,bound,?_,mon.2.1,?_,mon.ctl,?_⟩
  · simp only [eq,savedFloor,List.map_append,List.foldl_append]
    exact high
  · intro same
    have bytes : raw t.recovered.round.bytes.val = raw u.recovered.round.bytes.val := mon.2.2 same
    apply Slice.ext
    exact ((rawInj _ _).mp bytes).symm
  · rw [eq,List.foldl_append,(unifiedInvariant left).2.2.1]
    exact suffixOpen right _ positive le_rfl

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
