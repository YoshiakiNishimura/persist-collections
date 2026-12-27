import ReplicaHeadCoverage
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

theorem extendPrivate {rows after} (h : PrivateChanges rows after) (rest : List RawEntry) :
    PrivateChanges (rows ++ rest) (after ++ rest) := by
  induction h with
  | same => exact .same _
  | add _ names perm ih =>
    apply PrivateChanges.add ih names
    simpa only [List.append_assoc] using perm.append_right rest
  | drop _ names perm ih =>
    apply PrivateChanges.drop ih names
    simpa only [List.append_assoc] using perm.append_right rest

def PartialListing (w : World diff) (front : List RawPull) (rest : List RawEntry) :=
  ∃ tails rows after, DirectoryWalk (dirents w.generations tails) rows rest ∧
    PrivateChanges rows after ∧ List.Forall₂ FallibleDirent (front.map asProbe) after

theorem appendProbes {ps rows} (paired : List.Forall₂ MatchesDirent ps rows) (rest : List RawEntry) :
    List.Forall₂ MatchesDirent (ps ++ rest.map probeOf) (rows ++ rest) := by
  induction paired with
  | nil => exact probesOf rest
  | cons h _ ih => exact .cons h ih

theorem extendWalk (w : World diff) (front : List RawPull) (rest : List RawEntry)
    (listing : PartialListing w front rest) (good : ¬ ∃ x ∈ front, pullFault x) :
    ∃ tails rows after, DirectoryWalk (dirents w.generations tails) rows [] ∧
      PrivateChanges rows after ∧
      List.Forall₂ MatchesDirent (strictProbes front ++ rest.map probeOf) after := by
  obtain ⟨tails,rows,after,walk,changes,paired⟩ := listing
  have valid := changesValid changes (fun e he =>
    listingValid _ _ e (walk.account.mem_iff.mp (List.mem_append.mpr (.inl he))))
  have eq : strictProbes front = front.map asProbe := by
    rw [strictProbes,validatedNames (paired.imp (fun _ _ h => h.1)) valid]
  rw [← eq] at paired
  have matched := cleanProbes paired (mt (rawFaults _).mp good)
  refine ⟨tails,rows ++ rest,after ++ rest,DirectoryWalk.complete.mpr walk.account,
    extendPrivate changes rest,?_⟩
  exact appendProbes matched rest

theorem walkWinner (w : World diff) (front : List RawPull) (rest : List RawEntry)
    (listing : PartialListing w front rest) (good : ¬ ∃ x ∈ front, pullFault x) :
    probeScan (strictProbes front ++ rest.map probeOf) = ok (.Ok (some (roundGen diff w.round))) := by
  obtain ⟨tails,_,_,walk,changes,paired⟩ := extendWalk w front rest listing good
  exact privateWinner w tails walk changes paired

theorem walkHit (w : World diff) (front : List RawPull) (rest : List RawEntry)
    (listing : PartialListing w front rest) (good : ¬ ∃ x ∈ front, pullFault x) :
    strictScan front = ok (.Ok (some (roundGen diff w.round))) ↔
      observedDir front (roundGen diff w.round) := by
  have win := probeTrace (walkWinner w front rest listing good)
  rw [List.filter_append] at win
  let suffix := (rest.map probeOf).filter keepProbe
  have positive := livePositive (cacheInvariant (crashInvariant w.history).2.1).1
  rw [← streamSupply,← eventSupply (stream front) suffix _ (Nat.ne_of_gt positive) _ _ _ _ win]
  change scanEvents none (probeEvents none [] (stream front ++ suffix)) = _ at win
  have pre := prefixWinner win (stream front).length
  change scanEvents none ((probeEvents none [] (stream front ++ suffix)).take _) = _ ↔ _ at pre
  rw [← probeCut] at pre
  rw [strictScan,rawScanEq,codedScan,replica.try_newest,tryLoop,Result.ok.injEq]
  change rustEvent (scanEvents none (probeEvents none [] (stream front))) = _ ↔ _
  cases eq : scanEvents none (probeEvents none [] (stream front)) <;>
    rw [eq] at pre <;> simpa [rustEvent] using pre

theorem walkRecovery {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val) :
    ∃ m : Word, m.val = savedFloor start log ∧ ∀ front,
      ((¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing t.recovered front rest) →
      ∀ slots other, readSelected m (strictScan front) (atHead t.recovered slots other) =
        ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val)) ↔
      (¬ ∃ x ∈ front, pullFault x) ∧ observedDir front (roundGen diff t.recovered.round) := by
  obtain ⟨m,eq,_,success⟩ := privateOpen run start pos prior
  refine ⟨m,eq,?_⟩
  intro front listing slots other
  by_cases fault : ∃ x ∈ front, pullFault x
  · rw [strictFailure _ ((rawFaults _).mpr fault)]
    simp [fault]
  obtain ⟨rest,valid⟩ := listing fault
  rw [← walkHit _ _ _ valid fault, and_iff_right fault]
  refine ⟨traceSource _ _ _ _ _,?_⟩
  intro hit
  obtain ⟨tails,rows,after,walk,changes,paired⟩ := extendWalk _ _ _ valid fault
  have full := success tails rows after _ walk changes paired slots other
  rw [privateWinner _ tails walk changes paired] at full
  rw [hit]; exact full

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
