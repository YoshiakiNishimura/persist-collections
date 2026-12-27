import ReplicaGenerationReuse
import ReplicaPrivateRetry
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

def visibleEntries (rows : List RawEntry) := rows.filter (fun e => keepName e.1)

theorem stageKept (names : List String) :
    visibleEntries (names.map stagedDir) = names.map stagedDir := by
  apply List.filter_eq_self.mpr
  intro e mem
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
  rw [stageBytes]
  simp [keepName,privatePrefix]

theorem filteredChanges {before after} (h : PrivateChanges before after) :
    PrivateChanges (visibleEntries before) (visibleEntries after) := by
  induction h with
  | same => exact .same _
  | add _ names order ih =>
    apply PrivateChanges.add ih names
    have perm := order.filter (fun e => keepName e.1)
    rw [List.filter_append,show (names.map stagedDir).filter (fun e => keepName e.1) =
      names.map stagedDir from stageKept names] at perm
    exact perm
  | drop _ names order ih =>
    apply PrivateChanges.drop ih names
    have perm := order.filter (fun e => keepName e.1)
    rw [List.filter_append,show (names.map stagedDir).filter (fun e => keepName e.1) =
      names.map stagedDir from stageKept names] at perm
    exact perm

def probeScan (ps : List ProbeInput) :=
  replica.try_newest decimalProducer ⟨(ps.filter keepProbe).map normalizeProbe,none,∅⟩

theorem probeRows {ps rows} (h : List.Forall₂ MatchesDirent ps rows) :
    probeScan ps = replica.try_newest decimalProducer ⟨visibleEntries rows,none,∅⟩ := by
  rw [probeScan,decimalProducerEq,kernelEq]
  exact probeDirectory (filterProbes h)

theorem privateWinner (w : World diff) (tails : List String) {rows after ps}
    (walk : DirectoryWalk (dirents w.generations tails) rows [])
    (changes : PrivateChanges rows after) (paired : List.Forall₂ MatchesDirent ps after) :
    probeScan ps = ok (.Ok (some (roundGen diff w.round))) := by
  rw [probeRows paired,privateScan (filteredChanges changes),← probeRows (probesOf rows)]
  exact (scanned w).2 tails rows _ walk (probesOf rows)

theorem privateOpen {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val) :
    ∃ minimum : Word, minimum.val = savedFloor start log ∧ 0 < minimum.val ∧
      ∀ tails rows after ps, DirectoryWalk (dirents t.recovered.generations tails) rows [] →
      PrivateChanges rows after → List.Forall₂ MatchesDirent ps after →
      ∀ slots other, readSelected minimum (probeScan ps) (atHead t.recovered slots other) =
        ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val)) := by
  obtain ⟨minimum,eq,positive,hi⟩ := floorWord run start pos prior
  refine ⟨minimum,eq,positive,?_⟩
  intro tails rows after ps walk changes paired slots other
  have perm := DirectoryWalk.complete.mp walk
  rw [privateWinner _ tails walk changes paired,← fullListing _ tails rows perm]
  rw [(unifiedInvariant run).2.2.1]
  exact readCurrent _ _ _ _ _ _ ((fullOpenIff _ _ tails rows perm).mpr ⟨positive,hi⟩)

theorem privateStale (w : World diff) (minimum : Word) (lt : w.round.head.val < minimum.val)
    (tails : List String) {rows after ps}
    (walk : DirectoryWalk (dirents w.generations tails) rows [])
    (changes : PrivateChanges rows after) (paired : List.Forall₂ MatchesDirent ps after)
    (reader : ImageReader) :
    readSelected minimum (probeScan ps) reader = ok ([],none) := by
  rw [privateWinner _ tails walk changes paired]
  exact noReadStale _ _ _ lt

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
