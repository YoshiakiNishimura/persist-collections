import ReplicaPublishedDiskCTL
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

theorem checkedStageEq {header body limit : Std.Usize} {five result}
    (other : replica.Barrier → Bool) (good : Nat → Bool)
    (run : replica.publish (barriers (checkedStage header body limit other) good)
      () five = ok (result,())) (accepted : result ≠ .Rejected) :
    checkedStage header body limit other = other := by
  have fit : replica.fits_envelope header body limit = ok true := by
    by_contra bad
    simp [replica.publish,barriers,checkedStage,bad] at run
    exact accepted run.symm
  funext op
  cases op <;> simp [checkedStage,fit]

theorem uncertainCallbacks {pre body trailer attempt base other start five finish limit}
    (run : replica.publish (diskPublisher pre body trailer attempt base
        (checkedStage pre.len body.len limit other)) start five = ok (.Uncertain,finish))
    (g x : Gen) :
    replica.publish (fileCallbacks x other (fun i => completed (attempt i) pre body trailer))
        ((g,false),none) five = ok (.Uncertain,(g,true),some .SyncParent) ∧
    other .Rename = true ∧ other .SyncParent = false := by
  have plain := (publishSequence run (by simp)).2
  have same := checkedStageEq other _ plain (by simp)
  obtain ⟨tag,cb,_,err⟩ := diskCallbacks run (by simp) g x
  have sync : tag = some .SyncParent := err.mpr rfl
  rw [same,sync] at cb
  rw [same] at plain
  obtain ⟨_,renamed,parent⟩ := gateFacts plain (by simp)
  exact ⟨cb,renamed,by simpa using parent⟩

theorem uncertainGates {pre body trailer attempt base start five finish limit
    fd stageFS destination after syncStage renamed syncParent}
    (run : replica.publish (diskPublisher pre body trailer attempt base
      (checkedStage pre.len body.len limit
        (publishGates fd stageFS destination after syncStage renamed syncParent)))
      start five = ok (.Uncertain,finish)) (g x : Gen) :
    stageFS.named = some fd ∧ destination = none ∧ renamed = true ∧
    syncStage = true ∧ (after ≠ some fd ∨ syncParent = false) ∧
    replica.publish (fileCallbacks x
      (publishGates fd stageFS destination after syncStage renamed syncParent)
      (fun i => completed (attempt i) pre body trailer))
      ((g,false),none) five = ok (.Uncertain,(g,true),some .SyncParent) := by
  obtain ⟨cb,move,parent⟩ := uncertainCallbacks run g x
  have sync := (gateFacts (barrierCacheRun (callbackSpec cb).1).1 (by simp)).1
  simp [publishGates] at move parent sync
  exact ⟨move.1,move.2.1,move.2.2,sync,by grind,cb⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
