import ReplicaProbeFailure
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

def probeEvents : Option Bool → List Word → List ProbeInput → List ScanEvent
  | _,_,[] => []
  | policy,seen,p::ps =>
    match (metadataProbe p.1 p.2).2 with
    | .error code => [.error code]
    | .ok row =>
      match classifyRaw row with
      | none => [.error 0]
      | some .lock | some .staging => .ok none :: probeEvents policy seen ps
      | some (.generation g) =>
        if replica.classify false false true true
            (decide (policy = none ∨ policy = some g.2.1)) (decide (g.1 ∉ seen)) = ok .Admit
        then .ok (some g) :: probeEvents (some g.2.1) (g.1::seen) ps
        else [.error 0]

def eraseCode : ScanEvent → ScanEvent
  | .error _ => .error 0
  | .ok g => .ok g

theorem erasedEvents (ps : List ProbeInput) (policy seen) :
    (probeEvents policy seen ps).map eraseCode =
      classifiedEvents policy seen (ps.map normalizeProbe) := by
  induction ps generalizing policy seen with
  | nil => rfl
  | cons p ps ih =>
    rw [probeEvents,List.map_cons,classifiedEvents]
    unfold normalizeProbe
    cases h : (metadataProbe p.1 p.2).2 with
    | error code => rfl
    | ok row =>
      simp only
      cases classifyRaw row with
      | none => rfl
      | some kind =>
        cases kind <;> simp only [List.map_cons,eraseCode,ih] <;> try rfl
        split <;> simp only [List.map_cons,eraseCode,ih] <;> rfl

theorem eraseScan (events : List ScanEvent) (best : Option Gen) :
    scanEvents best (events.map eraseCode) = eraseCode (scanEvents best events) := by
  induction events generalizing best with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | error => rfl
    | ok val => cases val <;> exact ih _

def codedScan (ps : List ProbeInput) :=
  replica.try_newest source ((probeEvents none [] (ps.filter keepProbe)).map rustEvent)

theorem codeRefinement (ps : List ProbeInput) :
    ∃ answer : ScanEvent, codedScan ps = ok (rustEvent answer) ∧
      probeScan ps = ok (rustEvent (eraseCode answer)) := by
  refine ⟨scanEvents none (probeEvents none [] (ps.filter keepProbe)),?_,?_⟩
  · rw [codedScan,replica.try_newest,tryLoop]
  · rw [probeScan,decimalProducerEq,kernelEq]
    change readDirectory _ = _
    rw [directoryResult,← erasedEvents,eraseScan]

theorem codedReadEq (ps : List ProbeInput) (minimum : Word) (reader : ImageReader) :
    readSelected minimum (codedScan ps) reader = readSelected minimum (probeScan ps) reader := by
  obtain ⟨answer,actual,norm⟩ := codeRefinement ps
  rw [actual,norm]
  cases answer with
  | ok => rfl
  | error => simp [readSelected,rustEvent,eraseCode,afterAcquire]

theorem firstProbeError (front : List ProbeInput) (p : ProbeInput) (rest : List ProbeInput)
    (code : Nat) (bad : (metadataProbe p.1 p.2).2 = .error code)
    (policy seen best g)
    (clean : scanEvents best (probeEvents policy seen front) = .ok g) :
    scanEvents best (probeEvents policy seen (front ++ p::rest)) = .error code := by
  induction front generalizing policy seen best with
  | nil => simp [probeEvents,bad,scanEvents]
  | cons x xs ih =>
    rw [List.cons_append,probeEvents]
    rw [probeEvents] at clean
    cases h : (metadataProbe x.1 x.2).2 <;> rw [h] at clean
    · contradiction
    rename_i row
    cases c : classifyRaw row with
    | none => simp [c,scanEvents] at clean
    | some kind =>
      cases kind <;> simp only [c,scanEvents] at clean ⊢
      · exact ih _ _ _ clean
      · exact ih _ _ _ clean
      · split at clean
        · rename_i pass
          rw [ite_eq_left pass]
          exact ih _ _ _ clean
        · contradiction

theorem codedFailure (front : List ProbeInput) (p : ProbeInput) (rest : List ProbeInput)
    (code : Nat) (bad : (metadataProbe p.1 p.2).2 = .error code) (keep : keepProbe p = true)
    {g} (clean : probeScan front = ok (.Ok g)) :
    codedScan (front ++ p::rest) = ok (.Err code) := by
  have okFront : scanEvents none (probeEvents none [] (front.filter keepProbe)) = .ok g := by
    rw [probeScan,decimalProducerEq,kernelEq] at clean
    change readDirectory _ = _ at clean
    rw [directoryResult,← erasedEvents,eraseScan,Result.ok.injEq] at clean
    cases h : scanEvents none (probeEvents none [] (front.filter keepProbe)) <;>
      simp [h,eraseCode,rustEvent] at clean ⊢
    exact clean
  rw [codedScan,List.filter_append,List.filter_cons,ite_eq_left keep,replica.try_newest,tryLoop,
    firstProbeError _ _ _ _ bad _ _ _ _ okFront]
  rfl

def unavailableProbe (code : Nat) : ProbeInput :=
  (some [97],fun _ => .error code)

theorem twoFailures (w : World diff) (tails : List String) {rows after ps}
    (walk : DirectoryWalk (dirents w.generations tails) rows [])
    (changes : PrivateChanges rows after) (paired : List.Forall₂ MatchesDirent ps after)
    (first second : Nat) :
    codedScan (ps ++ [unavailableProbe first,unavailableProbe second]) = ok (.Err first) := by
  exact codedFailure ps _ _ first (by rfl) (by rfl) (privateWinner _ tails walk changes paired)

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
