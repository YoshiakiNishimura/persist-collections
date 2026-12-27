import ReplicaStrictPrefix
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

theorem cutHit (front rest : List RawPull) (g : Gen)
    (win : probeScan (strictProbes (front ++ rest)) = ok (.Ok (some g))) :
    strictScan front = ok (.Ok (some g)) ↔ .ok (some g) ∈ traceEvents front := by
  have cut : traceEvents front =
      (traceEvents (front ++ rest)).take (stream front).length := by
    have eq : stream (front ++ rest) = stream front ++ stream rest := by
      simp only [stream,strictProbes,List.map_append,List.filter_append]
    rw [traceEvents,traceEvents,eq,← probeCut]
  rw [strictCut front rest,earlyScan,replica.try_newest,tryLoop,Result.ok.injEq,cut]
  have h := prefixWinner (fullTrace win) (stream front).length
  cases eq : scanEvents none ((traceEvents (front ++ rest)).take (stream front).length) <;>
    rw [eq] at h <;> simpa [rustEvent] using h

theorem traceSource (front : List RawPull) (m : Word) (r : ImageReader) (g : Gen) (bytes : Data)
    (hit : readSelected m (strictScan front) r = ok ([g],some bytes)) :
    strictScan front = ok (.Ok (some g)) := by
  rw [strictCut front [],earlyScan,replica.try_newest,tryLoop] at hit ⊢
  cases h : scanEvents none ((traceEvents (front ++ [])).take (stream front).length) with
  | error code => rw [h] at hit; simp [rustEvent,readSelected,afterAcquire] at hit
  | ok v =>
    rw [h] at hit
    cases v with
    | none => rw [show rustEvent (.ok none) = .Ok none by rfl,noReadMissing] at hit; simp at hit
    | some a =>
      obtain ⟨n,value⟩ := a
      simp [rustEvent,readSelected,afterAcquire,decisionSpec] at hit
      by_cases pass : 0 < m.val ∧ m.val ≤ n.val
      · cases eq : r (n,value) <;> simp [pass,eq] at hit
        simp [rustEvent,hit.1]
      · simp [pass] at hit

theorem coverage {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val) :
    ∃ m : Word, m.val = savedFloor start log ∧ ∀ front, Completes t.recovered front →
      (¬ ∃ x ∈ front, pullFault x) → ∀ slots other,
      readSelected m (strictScan front) (atHead t.recovered slots other) =
        ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val)) ↔
      .ok (some (roundGen diff t.recovered.round)) ∈ traceEvents front := by
  obtain ⟨m,eq,_,success⟩ := privateOpen run start pos prior
  refine ⟨m,eq,?_⟩
  intro front completion good slots other
  obtain ⟨rest,listing,valid⟩ := completion good
  have clean := mt (rawFaults _).mp valid
  obtain ⟨tails,rows,after,walk,changes,paired⟩ := listing clean
  have accurate := cleanProbes paired clean
  have win := privateWinner _ tails walk changes accurate
  rw [← cutHit front rest _ win]
  refine ⟨traceSource _ _ _ _ _,?_⟩
  intro hit
  have full := success tails rows after _ walk changes accurate slots other
  rw [win] at full
  rw [hit]; exact full

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
