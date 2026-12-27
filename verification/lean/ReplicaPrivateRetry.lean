import ReplicaBootEpoch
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
open MigrationCTL.Phase

-- Add or remove only classified private directory entries. Each listing may
-- arrive in an independent enumeration order.
inductive PrivateChanges : List RawEntry → List RawEntry → Prop where
  | same (es) : PrivateChanges es es
  | add {es mid after} (prior : PrivateChanges es mid) (names : List String)
      (order : after.Perm (names.map stagedDir ++ mid)) : PrivateChanges es after
  | drop {es mid after} (prior : PrivateChanges es mid) (names : List String)
      (order : mid.Perm (names.map stagedDir ++ after)) : PrivateChanges es after

theorem privateScan {es after} (changes : PrivateChanges es after) :
    replica.try_newest decimalProducer ⟨after,none,∅⟩ =
      replica.try_newest decimalProducer ⟨es,none,∅⟩ := by
  induction changes with
  | same => rfl
  | add _ names order ih => exact (orphanScan names _ _ order).trans ih
  | drop _ names order ih => exact (orphanScan names _ _ order).symm.trans ih

theorem privateGuard {es after} (changes : PrivateChanges es after) :
    createPermitted after = createPermitted es := by
  unfold createPermitted
  rw [privateScan changes]

inductive RescannedChain : List BootEvent → BootEvent → Prop where
  | first {e} (step : BootEpoch e) : RescannedChain [] e
  | retry {past prev e es} (prior : RescannedChain past prev)
      (changes : PrivateChanges prev.listing es) (guard : createPermitted es = ok true)
      (step : BootEpoch e) : RescannedChain (prev::past) e

theorem erasePrivate {past e} (chain : RescannedChain past e) : BootChain past e := by
  induction chain with
  | first step => exact .first step
  | retry _ changes guard step ih =>
    exact .retry ih ((privateGuard changes).symm.trans guard) step

theorem rescannedRecovery {past e} (chain : RescannedChain past e)
    {es} (changes : PrivateChanges e.listing es) :
    (∀ old ∈ past, old.outcome ≠ .Published ∧ BootAbsent old.listing) ∧
    ((e.outcome ≠ .Published ∧ createPermitted es = ok true ∧
      replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok none)) ∨
     (e.outcome ≠ .Rejected ∧ BootPresent es e.generation ∧ e.verified ∧
       CacheHistory 1 [e.generation] e.generation false)) := by
  obtain ⟨prior,absent | present⟩ := repeatedRollback (erasePrivate chain)
  · exact ⟨prior,.inl ⟨absent.1,(privateGuard changes).trans absent.2.2.1,
      (privateScan changes).trans absent.2.2.2⟩⟩
  · exact ⟨prior,.inr ⟨present.1,⟨(privateGuard changes).trans present.2.1.1,
      (privateScan changes).trans present.2.1.2⟩,present.2.2⟩⟩

theorem rescanEnabled {past e} (chain : RescannedChain past e)
    {es} (changes : PrivateChanges e.listing es) :
    createPermitted es = ok true ↔ BootAbsent e.listing := by
  rw [privateGuard changes]
  refine ⟨fun allow => ?_,fun absent => absent.2.1⟩
  rcases (repeatedRollback (erasePrivate chain)).2 with absent | present
  · exact absent.2
  · have eq := allow.symm.trans present.2.1.1
    simp at eq

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
