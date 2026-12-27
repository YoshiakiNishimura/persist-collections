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

theorem probeTrace {ps : List ProbeInput} {g : Gen}
    (hit : probeScan ps = ok (.Ok (some g))) :
    scanEvents none (probeEvents none [] (ps.filter keepProbe)) = .ok (some g) := by
  obtain ⟨answer,actual,norm⟩ := codeRefinement ps
  rw [norm] at hit
  rw [codedScan,replica.try_newest,tryLoop,Result.ok.injEq] at actual
  change rustEvent (scanEvents none (probeEvents none [] (ps.filter keepProbe))) = _ at actual
  cases answer <;> simp [rustEvent,eraseCode] at hit
  subst_vars
  cases eq : scanEvents none (probeEvents none [] (ps.filter keepProbe)) <;> rw [eq] at actual <;> simp [rustEvent] at actual
  exact congrArg Except.ok actual

theorem fullTrace {xs : List RawPull} {g : Gen}
    (hit : probeScan (strictProbes xs) = ok (.Ok (some g))) :
    scanEvents none (traceEvents xs) = .ok (some g) := by
  exact probeTrace hit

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

-- Only fault-free prefixes need a faithful completion. The OS need not deliver it.
def Completes (w : World diff) (front : List RawPull) :=
  (¬ ∃ x ∈ front, pullFault x) → ∃ rest,
    CompleteIfClean w (front ++ rest) ∧ ¬ ∃ x ∈ front ++ rest, pullFault x

theorem cutRecovery {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val)
    (tight : savedFloor start log = t.recovered.round.head.val) :
    ∃ m : Word, m.val = savedFloor start log ∧ ∀ front, Completes t.recovered front →
      ∀ slots other, let answer := readSelected m (strictScan front) (atHead t.recovered slots other)
      answer = ok ([],none) ∨
      answer = ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val)) := by
  obtain ⟨m,eq,_,success⟩ := privateOpen run start pos prior
  refine ⟨m,eq,?_⟩
  intro front completion slots other
  by_cases bad : ∃ x ∈ front, pullFault x
  · exact .inl (strictFailure _ ((rawFaults _).mpr bad) _ _)
  obtain ⟨rest,listing,good⟩ := completion bad
  have clean := mt (rawFaults _).mp good
  obtain ⟨tails,rows,after,walk,changes,paired⟩ := listing clean
  have accurate := cleanProbes paired clean
  have win := privateWinner _ tails walk changes accurate
  have bound : (roundGen diff t.recovered.round).1.val ≤ m.val := by
    rw [eq,tight]; exact le_rfl
  rcases cutSafe front rest _ win m bound (atHead t.recovered slots other) with stop|⟨_,hit⟩
  · exact .inl stop
  · right
    have full := success tails rows after _ walk changes accurate slots other
    rw [win] at full
    simpa only [hit] using full

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
