import ReplicaUnifiedTrace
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

def savedFloor (start : Word) (log : List PublicStep) :=
  (log.map PublicStep.reply).foldl recordAck start.val

theorem floorWord {s t : Damaged diff} {ps log bs} (run : UnifiedRun s ps log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val) :
    ∃ minimum : Word, minimum.val = savedFloor start log ∧
      0 < minimum.val ∧ minimum.val ≤ t.recovered.round.head.val := by
  obtain ⟨lo,hi,_⟩ := unifiedCTL run start.val prior
  change savedFloor start log ≤ t.recovered.round.head.val at hi
  have fit : savedFloor start log < 2^UScalarTy.U64.numBits := by
    exact lt_of_le_of_lt hi (by scalar_tac)
  exact ⟨UScalar.ofNatCore _ fit,rfl,lt_of_lt_of_le pos lo,hi⟩

theorem fullListing (w : World diff) (tails : List String) (rows : List RawEntry)
    (perm : rows.Perm (dirents w.generations tails)) :
    earlyScan (imageEvents rows) (imageEvents rows).length =
      ok (.Ok (some (roundGen diff w.round))) := by
  rw [earlyScan,replica.try_newest,tryLoop,List.take_length,eventsWinner w tails rows perm]
  rfl

theorem unifiedOpen {s t : Damaged diff} {ps log bs} (run : UnifiedRun s ps log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val) :
    ∃ minimum : Word, minimum.val = savedFloor start log ∧ 0 < minimum.val ∧
      ∀ tails rows, rows.Perm (dirents t.recovered.generations tails) →
        ∀ slots other, readSelected minimum
          (earlyScan (imageEvents rows) (imageEvents rows).length)
          (atHead t.recovered slots other) =
            ok ([roundGen diff t.recovered.round],
              some (raw (log.foldl advanceRead (readState s)).2.val)) := by
  obtain ⟨minimum,eq,positive,hi⟩ := floorWord run start pos prior
  refine ⟨minimum,eq,positive,?_⟩
  intro tails rows perm slots other
  rw [(unifiedInvariant run).2.2.1]
  apply readCurrent
  exact (checkedIff _ _ _ _).mpr ⟨fullListing _ tails rows perm,positive,hi⟩

theorem rollbackRefused {s t : Damaged diff} {ps log bs} (run : UnifiedRun s ps log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val)
    (old : World diff) (stale : old.round.head.val < savedFloor start log)
    (tails : List String) (rows : List RawEntry) (perm : rows.Perm (dirents old.generations tails)) :
    ∃ minimum : Word, minimum.val = savedFloor start log ∧
      ∀ reader, readSelected minimum (earlyScan (imageEvents rows) (imageEvents rows).length)
        reader = ok ([],none) := by
  obtain ⟨minimum,eq,_,_⟩ := floorWord run start pos prior
  refine ⟨minimum,eq,?_⟩
  intro reader
  rw [fullListing old tails rows perm]
  exact noReadStale _ _ _ (by rw [eq]; exact stale)

theorem fullOpenIff (minimum : Word) (w : World diff)
    (tails : List String) (rows : List RawEntry) (perm : rows.Perm (dirents w.generations tails)) :
    checkedScan minimum (imageEvents rows) (imageEvents rows).length =
      ok (some (roundGen diff w.round)) ↔
      0 < minimum.val ∧ minimum.val ≤ w.round.head.val := by
  rw [checkedIff]
  exact ⟨fun h => h.2,fun h => ⟨fullListing w tails rows perm,h⟩⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
