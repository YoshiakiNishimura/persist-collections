import ReplicaRetainedRetry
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

-- Parent-only projection: recovery never needs to open rejected private files.
theorem rejectedRescan {pre body trailer attempt base other start five final}
    (run : replica.publish (diskPublisher pre body trailer attempt base other) start five =
      ok (.Rejected,final)) (t : Lifetimes) (new : Nat) (kind : UnitKind) :
    ∃ good saved, replica.publish (jointRecorder other good t new) (none,[none]) five =
      ok (.Rejected,saved,[none]) ∧
      ∀ (ops : List LaterEdit) (parent : Option Nat),
        parent ∈ jointHistory (saved,[none]) ops none →
        ∀ (tails : List String) (es after : List RawEntry),
          es.Perm (firstListing five kind (decide (parent = some new)) tails) →
          PrivateChanges es after →
          parent = none ∧ createPermitted after = ok true ∧
          replica.try_newest decimalProducer ⟨after,none,∅⟩ = ok (.Ok none) := by
  obtain ⟨_,good,plain⟩ := actualBarriers run
  obtain ⟨saved,pub⟩ := rejectedRecorder plain t new
  refine ⟨good,saved,pub,?_⟩
  intro ops parent recovered tails es after listing edits
  have absent : parent = none := List.mem_singleton.mp recovered
  simp only [absent,reduceCtorEq,decide_false] at listing
  exact ⟨absent,(privateGuard edits).trans (firstRetry five kind false tails listing),
    (privateScan edits).trans (firstScan five kind false tails listing)⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
