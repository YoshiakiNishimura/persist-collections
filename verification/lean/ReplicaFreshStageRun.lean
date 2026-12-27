import ReplicaSyncFailure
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
theorem bootRowsLocal {d e : DiskBytes} {base five}
    (eq : ∀ i, i < (width five).val → d (base+i) = e (base+i))
    (junk : Nat → Item) (fault : Nat → ReplicaSize.Row) :
    bootRows d base five junk fault = bootRows e base five junk fault := by
  unfold bootRows manifestRows
  apply List.map_congr_left
  intro i hi
  simp only [observedRows,damagedStage,asItems,eq i (List.mem_range.mp hi)]
  rfl

theorem freshStageVote {pre body f a} (base : Nat) (five : Bool) (limit : Std.Usize)
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (fit : replica.fits_envelope pre.len body.len limit = ok true)
    (start : DiskBytes) (free : ∀ i, i < (width five).val → start (base+i) = none)
    (junk : Nat → Item) (fault : Nat → ReplicaSize.Row) :
    ∃ disk, replica.publish (diskPublisher pre body (Array.to_slice a)
        (fun _ => transferAttempt fullEvents pre body (Array.to_slice a)) base
        (checkedStage pre.len body.len limit (bootBarriers true))) start five =
        ok (.Published,disk) ∧
      (∀ k, k < base ∨ base+(width five).val ≤ k → disk k = start k) ∧
      EnvelopeRead five (bootRows disk base five junk fault) f pre body := by
  obtain ⟨disk,run⟩ := bootOnFree pre body (Array.to_slice a)
    (fun _ => transferAttempt fullEvents pre body (Array.to_slice a))
    base five true limit start free fit (fun _ _ => transferCompleted _ fullTransfer _ _ _)
  obtain ⟨blank,refRun,vote,_⟩ := fullEventRecovery base five true limit kind named enc fit junk fault []
  have seq := (publishSequence run (by simp [bootResult])).1
  have refSeq := (publishSequence refRun (by simp [bootResult])).1
  refine ⟨disk,run,sequenceOutside seq,?_⟩
  have eq : ∀ i, i < (width five).val → disk (base+i) = blank (base+i) :=
    fun i hi => (priorBytes seq i hi).trans (priorBytes refSeq i hi).symm
  rwa [bootRowsLocal eq]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
