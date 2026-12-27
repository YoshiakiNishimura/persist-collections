import ReplicaRawSafety
import ReplicaGenerationFloor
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

theorem probeCut (front rest : List ProbeInput) (policy seen) :
    probeEvents policy seen front =
      (probeEvents policy seen (front ++ rest)).take front.length := by
  induction front generalizing policy seen with
  | nil => simp [probeEvents]
  | cons x xs ih =>
    rw [List.cons_append,List.length_cons,probeEvents,probeEvents]
    cases h : (metadataProbe x.1 x.2).2 with
    | error => simp
    | ok row =>
      cases c : classifyRaw row with
      | none => simp [c]
      | some kind =>
        cases kind <;> simp only [c,List.take_succ_cons]
        · rw [ih]
        · rw [ih]
        · split <;> simp [← ih]

def stream (xs : List RawPull) := (strictProbes xs).filter keepProbe
def traceEvents (xs : List RawPull) := probeEvents none [] (stream xs)

theorem strictCut (front rest : List RawPull) :
    strictScan front = earlyScan (traceEvents (front ++ rest)) (stream front).length := by
  have eq : stream (front ++ rest) = stream front ++ stream rest := by
    simp only [stream,strictProbes,List.map_append,List.filter_append]
  rw [strictScan,rawScanEq,codedScan,earlyScan,replica.try_newest,replica.try_newest,
      tryLoop,tryLoop,traceEvents,eq,← probeCut]
  rfl

theorem fullTrace {xs : List RawPull} {g : Gen}
    (hit : probeScan (strictProbes xs) = ok (.Ok (some g))) :
    scanEvents none (traceEvents xs) = .ok (some g) := by
  obtain ⟨answer,actual,norm⟩ := codeRefinement (strictProbes xs)
  rw [norm] at hit
  rw [codedScan,replica.try_newest,tryLoop,Result.ok.injEq] at actual
  change rustEvent (scanEvents none (traceEvents xs)) = _ at actual
  cases answer <;> simp [rustEvent,eraseCode] at hit
  subst_vars
  cases eq : scanEvents none (traceEvents xs) <;> rw [eq] at actual <;> simp [rustEvent] at actual
  exact congrArg Except.ok actual

theorem cutSafe (front rest : List RawPull) (g : Gen)
    (win : probeScan (strictProbes (front ++ rest)) = ok (.Ok (some g)))
    (m : Word) (floor : g.1.val ≤ m.val) (reader : ImageReader) :
    readSelected m (strictScan front) reader = ok ([],none) ∨
      (m.val = g.1.val ∧ strictScan front = ok (.Ok (some g))) := by
  rw [strictCut front rest,earlyScan,replica.try_newest,tryLoop]
  cases h : scanEvents none ((traceEvents (front ++ rest)).take (stream front).length) with
  | error code => left; simp [rustEvent,readSelected,afterAcquire]
  | ok v =>
    cases v with
    | none => exact .inl (noReadMissing m reader)
    | some a =>
      by_cases lt : a.1.val < m.val
      · exact .inl (noReadStale m a reader lt)
      have eq := suffixWinner (fullTrace win) _ h (by omega)
      subst a
      exact .inr ⟨by omega,rfl⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
