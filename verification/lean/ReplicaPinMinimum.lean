import ReplicaPinThreshold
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

def damageCost (xs : List ByteFault) := (xs.map Prod.fst).dedup.length

def lossLimit (s : Backed diff) := (width s.world.round.store.five).val / 2

theorem oddWidthD (five : Bool) : (width five).val = 2 * ((width five).val / 2) + 1 := by
  cases five
  · change 3 = 2 * (3/2) + 1; rfl
  · change 5 = 2 * (5/2) + 1; rfl

theorem survivesLimit {s : Backed diff} (ready : robust s) {disk}
    (agree : Agrees s.image disk) {xs : List ByteFault} (small : damageCost xs ≤ lossLimit s) :
    pinRead s (overwrite disk xs) := by
  apply damagedPin ready.1 agree xs
  apply distinctEnough ready.2
  unfold distinctBudget
  unfold damageCost lossLimit at small
  have odd := oddWidthD s.world.round.store.five
  omega

theorem leastFailure {s : Backed diff} (ready : robust s) {disk}
    (agree : Agrees s.image disk) :
    IsLeast {n : Nat | ∃ xs : List ByteFault, damageCost xs = n ∧
      ¬ pinRead s (overwrite disk xs)} (lossLimit s + 1) := by
  constructor
  · refine ⟨_,?_,eraseDefeatsPin s disk⟩
    obtain ⟨len,nd⟩ := eraseCost s.image.src.first s.world.round.store.five
    unfold damageCost
    rw [List.dedup_eq_self.mpr nd,List.length_map]
    exact len
  · intro n hn
    obtain ⟨xs,rfl,failed⟩ := hn
    exact Nat.succ_le_of_lt (lt_of_not_ge (fun h => failed (survivesLimit ready agree h)))

theorem universalTolerance {s : Backed diff} (ready : robust s) {disk}
    (agree : Agrees s.image disk) (n : Nat) :
    (∀ xs : List ByteFault, damageCost xs ≤ n → pinRead s (overwrite disk xs)) ↔
      n ≤ lossLimit s := by
  constructor
  · intro safe
    obtain ⟨xs,cost,failed⟩ := (leastFailure ready agree).1
    by_contra h
    exact failed (safe xs (by omega))
  · exact fun bound _ small => survivesLimit ready agree (le_trans small bound)

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
