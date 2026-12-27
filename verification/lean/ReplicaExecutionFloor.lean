import ReplicaGenerationFloor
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

def floorRead (old now : World diff) : Prop :=
  readsImage now now.round.bytes ∧
  (old.round.head.val = now.round.head.val → raw now.round.bytes.val = raw old.round.bytes.val) ∧
  ∀ tails rows, rows.Perm (dirents now.generations tails) →
    checkedScan old.round.head (imageEvents rows) (imageEvents rows).length =
      ok (some (roundGen diff now.round)) ∧
    ∀ k g, checkedScan old.round.head (imageEvents rows) k = ok (some g) →
      old.round.head.val ≤ g.1.val ∧ g.1.val ≤ now.round.head.val ∧
      (g.1.val = now.round.head.val → g = roundGen diff now.round)

theorem fromPrior {s v : Ledger diff} (safe : ReaderSafe s v) :
    floorRead s.now.world v.now.world := by
  have pos := livePositive (cacheInvariant (crashInvariant s.now.world.history).2.1).1
  have above := safe.1.2
  refine ⟨imageOf _,above.2,?_⟩
  intro tails rows perm
  have win := eventsWinner v.now.world tails rows perm
  constructor
  · apply (checkedIff _ _ _ _).mpr
    refine ⟨?_,pos,above.1⟩
    rw [earlyScan,replica.try_newest,tryLoop,List.take_length,win]
    rfl
  · intro k g opened
    obtain ⟨scan,_,lower⟩ := (checkedIff _ _ _ _).mp opened
    have top (ge : v.now.world.round.head.val ≤ g.1.val) : g = roundGen diff v.now.world.round := by
      apply tightFloor v.now.world tails rows perm k g
      exact (checkedIff _ _ _ _).mpr ⟨scan,
        livePositive (cacheInvariant (crashInvariant v.now.world.history).2.1).1,ge⟩
    refine ⟨lower,?_,fun h => top h.ge⟩
    by_cases h : v.now.world.round.head.val ≤ g.1.val
    · rw [top h]; exact le_rfl
    · omega

theorem executionFloor {s v : Ledger diff} {actions log}
    (run : Execution s actions log v) :
    ReaderSafe s v ∧ floorRead s.now.world v.now.world ∧
    ∀ e u, (e,u) ∈ log → floorRead s.now.world u.now.world ∧ floorRead u.now.world v.now.world := by
  obtain ⟨safe,_,_,_,all⟩ := allExecutions run
  refine ⟨safe,fromPrior safe,?_⟩
  intro e u mem
  obtain ⟨before,after⟩ := all e u mem
  exact ⟨fromPrior before,fromPrior after⟩

theorem betweenObservations {s v : Ledger diff} {actions front e u rest}
    (run : Execution s actions (front ++ (e,u)::rest) v) :
    ∀ f t, (f,t) ∈ rest → floorRead u.now.world t.now.world := by
  have chain := (allExecutions run).2.2.2.1
  clear run
  induction front generalizing s with
  | nil => exact fun f t mem => fromPrior (chain.2.1 f t mem)
  | cons x xs ih =>
    obtain ⟨_,w⟩ := x
    exact ih (s := w) chain.2.2

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
