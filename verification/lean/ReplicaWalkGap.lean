import ReplicaPartialWalk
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

def InGap (w : World diff) (front : List RawPull) (m : Word) :=
  ∃ g : Gen, observedDir front g ∧ m.val ≤ g.1.val ∧ g.1.val < w.round.head.val

theorem walkSelection (w : World diff) (front : List RawPull) (rest : List RawEntry)
    (listing : PartialListing w front rest) (good : ¬ ∃ x ∈ front, pullFault x)
    (m : Word) (pos : 0 < m.val) (reader : ImageReader) :
    readSelected m (strictScan front) reader = ok ([],none) ∨
    observedDir front (roundGen diff w.round) ∨ InGap w front m := by
  have win := probeTrace (walkWinner w front rest listing good)
  rw [List.filter_append] at win
  let suffix := (rest.map probeOf).filter keepProbe
  change scanEvents none (probeEvents none [] (stream front ++ suffix)) = _ at win
  rw [strictScan,rawScanEq,codedScan,replica.try_newest,tryLoop]
  change readSelected m (ok (rustEvent (scanEvents none (traceEvents front)))) reader = _ ∨ _
  cases h : scanEvents none (traceEvents front) with
  | error code => left; simp [rustEvent,readSelected,afterAcquire]
  | ok v =>
    cases v with
    | none => exact .inl (noReadMissing m reader)
    | some a =>
      by_cases lt : a.1.val < m.val
      · exact .inl (noReadStale m a reader lt)
      have mem := (prefixWinner h (traceEvents front).length).mp (by simpa using h)
      have seen : observedDir front a := by
        rw [← streamSupply,← eventSupply (stream front) suffix _ (by omega) _ _ _ _ win]
        simpa [traceEvents] using mem
      by_cases older : a.1.val < w.round.head.val
      · exact .inr (.inr ⟨a,seen,by omega,older⟩)
      have same := suffixWinner (v := a) win (stream front).length
        (by rw [← probeCut]; exact h) (Nat.le_of_not_gt older)
      exact .inr (.inl (same ▸ seen))

theorem gapSafe {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val) :
    ∃ m : Word, m.val = savedFloor start log ∧ ∀ front,
      ((¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing t.recovered front rest) →
      (observedDir front (roundGen diff t.recovered.round) ∨ ¬ InGap t.recovered front m) →
      ∀ slots other, let answer := readSelected m (strictScan front) (atHead t.recovered slots other)
      answer = ok ([],none) ∨
      answer = ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val)) := by
  obtain ⟨m,eq,recover⟩ := walkRecovery run start pos prior
  obtain ⟨_,eq',positive,_⟩ := floorWord run start pos prior
  refine ⟨m,eq,?_⟩
  intro front listing safe slots other
  by_cases bad : ∃ x ∈ front, pullFault x
  · exact .inl (strictFailure _ ((rawFaults _).mpr bad) _ _)
  obtain ⟨rest,valid⟩ := listing bad
  rcases walkSelection _ _ _ valid bad m (by omega) (atHead t.recovered slots other) with stop|hit|gap
  · exact .inl stop
  · exact .inr ((recover front listing slots other).mpr ⟨bad,hit⟩)
  · exact .inr ((recover front listing slots other).mpr ⟨bad,safe.resolve_right (not_not.mpr gap)⟩)

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
