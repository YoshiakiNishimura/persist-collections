import ReplicaParentBarrier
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

inductive RenameReply where
  | preflight
  | lost
  | acknowledged

-- A lost reply latches an error before the next barrier. No parent sync
-- is issued in this case, regardless of the underlying sync response.
def renameAdapter (other : replica.Barrier → Bool) (reply : RenameReply) :
    replica.Barrier → Bool
  | .Rename => match reply with
    | .preflight => false
    | _ => true
  | .SyncParent => match reply with
    | .acknowledged => other .SyncParent
    | _ => false
  | op => other op

theorem lostReplyIff {pre body trailer attempt base other start five final} :
    replica.publish (diskPublisher pre body trailer attempt base (renameAdapter other .lost))
      start five = ok (.Uncertain,final) ↔
    DiskSequence pre body trailer attempt base start (width five).val final ∧
      other .Stage = true ∧ other .SyncStage = true := by
  rw [uncertainIff]
  simp [ParentFailure,renameAdapter]

theorem preflightRejected {pre body trailer attempt base other start five final r}
    (run : replica.publish (diskPublisher pre body trailer attempt base
      (renameAdapter other .preflight)) start five = ok (r,final)) : r = .Rejected := by
  by_contra accepted
  obtain ⟨_,bar⟩ := publishSequence run accepted
  cases five <;> simp [replica.publish,barriers,renameAdapter] at bar
  all_goals exact accepted bar.symm

theorem lostReplyImages {s} (a : WholeRound s) {other}
    (adapter : a.other = renameAdapter other .lost)
    (seq : DiskSequence a.pre a.body (Array.to_slice a.trailer) a.attempt a.base s.disk
      (width a.dest.2.1).val a.disk)
    (stage : other .Stage = true) (synced : other .SyncStage = true) :
    none ∈ parentChoices a.newId a.outcome ∧ some a.newId ∈ parentChoices a.newId a.outcome := by
  rw [a.bothIffFailure,adapter]
  exact ⟨seq,stage,synced,rfl,rfl⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
