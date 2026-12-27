import ReplicaParentImages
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

def ParentFailure (other : replica.Barrier → Bool) :=
  other .Stage = true ∧ other .SyncStage = true ∧ other .Rename = true ∧
    other .SyncParent = false

theorem uncertainIff {pre body trailer attempt base other start five final} :
    replica.publish (diskPublisher pre body trailer attempt base other) start five =
        ok (.Uncertain,final) ↔
      DiskSequence pre body trailer attempt base start (width five).val final ∧
      ParentFailure other := by
  constructor
  · intro run
    obtain ⟨seq,bar⟩ := publishSequence run (by simp)
    refine ⟨seq,?_⟩
    cases five <;> simp [replica.publish,barriers] at bar
    all_goals split_ifs at bar <;> simp_all [ParentFailure]
  · rintro ⟨seq,stage,sync,rename,failed⟩
    cases five
    · change DiskSequence _ _ _ _ _ _ 3 _ at seq
      cases seq with | write h e2 =>
       cases h with | write h e1 =>
        cases h with | write h e0 =>
         cases h
         rw [Nat.add_zero] at e0
         simp [replica.publish,diskPublisher,e0,e1,e2,stage,sync,rename,failed]
    · change DiskSequence _ _ _ _ _ _ 5 _ at seq
      cases seq with | write h e4 =>
       cases h with | write h e3 =>
        cases h with | write h e2 =>
         cases h with | write h e1 =>
          cases h with | write h e0 =>
           cases h
           rw [Nat.add_zero] at e0
           simp [replica.publish,diskPublisher,e0,e1,e2,e3,e4,stage,sync,rename,failed]

theorem WholeRound.syncFailureIff {s} (a : WholeRound s) :
    a.outcome = .Uncertain ↔
      DiskSequence a.pre a.body (Array.to_slice a.trailer) a.attempt a.base s.disk
        (width a.dest.2.1).val a.disk ∧ ParentFailure a.other := by
  rw [← uncertainIff,a.run]
  simp

theorem WholeRound.bothIffFailure {s} (a : WholeRound s) :
    (none ∈ parentChoices a.newId a.outcome ∧
      some a.newId ∈ parentChoices a.newId a.outcome) ↔
      DiskSequence a.pre a.body (Array.to_slice a.trailer) a.attempt a.base s.disk
        (width a.dest.2.1).val a.disk ∧ ParentFailure a.other :=
  a.bothIffUncertain.trans a.syncFailureIff

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
