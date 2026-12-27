import ReplicaStageHandle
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

def publishGates (fd : DirKey) (s : StageFS) (destination after : Option DirKey)
    (syncStage renamed syncParent : Bool) : replica.Barrier → Bool
  | .SyncStage => syncStage
  | .Rename => decide (s.named = some fd) && decide (destination = none) && renamed
  | .SyncParent => decide (after = some fd) && syncParent
  | _ => true

theorem gateFacts {other good five result}
    (run : replica.publish (barriers other good) () five = ok (result,()))
    (visible : result ≠ .Rejected) :
    other .SyncStage = true ∧ other .Rename = true ∧
    (result = .Published ↔ other .SyncParent = true) := by
  cases five <;> simp [replica.publish,barriers] at run
  all_goals split_ifs at run <;> simp_all
  all_goals subst result; simp

theorem noReplace {live fd start s destination after syncStage renamed syncParent good five result}
    (steps : AtStage live fd start s)
    (run : replica.publish (barriers
      (publishGates fd s destination after syncStage renamed syncParent) good) () five =
      ok (result,())) (accepted : result ≠ .Rejected) :
    destination = none ∧ renamed = true ∧ syncStage = true ∧ s.named = some fd ∧
    (result = .Published ↔ after = some fd ∧ syncParent = true) ∧
    ∀ id, live id → s.bytes id = start.bytes id := by
  have facts := gateFacts run accepted
  simp [publishGates] at facts
  obtain ⟨sync,same,empty,done,post⟩ := facts
  have safe := syncedStage (stage := s.view fd) (synced := syncStage) steps
    (by simp [checkedStageSync,sync,same])
  exact ⟨empty,done,sync,same,post,safe.2.2.2⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
