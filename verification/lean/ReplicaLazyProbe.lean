import ReplicaProbeCodes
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

structure ProbeCursor where
  remaining : List ProbeInput
  policy : Option Bool
  seen : Finset Word

def lazyProbe : folding.Source ProbeCursor RustEntry where
  next_item s := match s.remaining with
    | [] => ok (none,s)
    | x::xs =>
      match (metadataProbe x.1 x.2).2 with
      | .error code => ok (some (.Err code),{s with remaining := xs})
      | .ok row => do
        let (event,next) ← decimalProduce row ⟨[],s.policy,s.seen⟩
        ok (event,⟨xs,next.policy,next.seen⟩)

theorem lazyPulls (ps : List ProbeInput) (p : Option Bool) (seen : List Word) :
    Pulls lazyProbe ⟨ps,p,seen.toFinset⟩ (probeEvents p seen ps) := by
  induction ps generalizing p seen with
  | nil => exact .eof (t := ⟨[],p,seen.toFinset⟩) rfl
  | cons x es ih =>
    rw [probeEvents]
    cases probed : (metadataProbe x.1 x.2).2 with
    | error code => exact .error (t := ⟨es,p,seen.toFinset⟩) (by simp [lazyProbe,probed])
    | ok e =>
      rcases e with ⟨_|bs,dir⟩
      · exact .error (t := ⟨es,p,seen.toFinset⟩) (by simp [lazyProbe,probed,ReplicaSeal.decimalStep,ReplicaSeal.stepEq,produce])
      by_cases lock : bs = lockBytes
      · simp [classifyRaw,lock]
        exact .step (by simp [lazyProbe,probed,ReplicaSeal.decimalStep,ReplicaSeal.stepEq,produce,lock,replica.classify]) (ih p seen)
      by_cases temp : bs.take 9 = privatePrefix
      · simp [classifyRaw,lock,temp]
        exact .step (by simp [lazyProbe,probed,ReplicaSeal.decimalStep,ReplicaSeal.stepEq,produce,lock,temp,replica.classify]) (ih p seen)
      cases dir with
      | false =>
        simp [classifyRaw,lock,temp]
        exact .error (t := ⟨es,p,seen.toFinset⟩) (by simp [lazyProbe,probed,ReplicaSeal.decimalStep,ReplicaSeal.stepEq,produce,lock,temp,replica.classify])
      | true =>
        cases h : parseName bs with
        | none =>
          simp [classifyRaw,lock,temp,h]
          exact .error (t := ⟨es,p,seen.toFinset⟩) (by simp [lazyProbe,probed,ReplicaSeal.decimalStep,ReplicaSeal.stepEq,produce,lock,temp,h,replica.classify])
        | some g =>
          simp [classifyRaw,lock,temp,h]
          by_cases pol : p = none ∨ p = some g.2.1
          · by_cases dup : g.1 ∈ seen
            · simp [replica.classify,pol,dup]
              exact .error (t := ⟨es,p,insert g.1 seen.toFinset⟩)
                (by simp [lazyProbe,probed,ReplicaSeal.decimalStep,ReplicaSeal.stepEq,produce,lock,temp,h,replica.classify,pol,dup])
            · simp [replica.classify,pol,dup]
              exact .step (by simp [lazyProbe,probed,ReplicaSeal.decimalStep,ReplicaSeal.stepEq,produce,lock,temp,h,replica.classify,pol,dup])
                (ih (some g.2.1) (g.1::seen))
          · simp [replica.classify,pol]
            exact .error (t := ⟨es,p,insert g.1 seen.toFinset⟩)
              (by simp [lazyProbe,probed,ReplicaSeal.decimalStep,ReplicaSeal.stepEq,produce,lock,temp,h,replica.classify,pol])

theorem lazyRuns (ps : List ProbeInput) :
    ReplicaSeal.Runs lazyProbe ⟨ps,none,∅⟩ none (pullsNeeded (probeEvents none [] ps))
      (rustEvent (scanEvents none (probeEvents none [] ps))) :=
  pullRuns lazyProbe (lazyPulls ps none []) none

def lazyScan (ps : List ProbeInput) :=
  replica.try_newest lazyProbe ⟨ps.filter keepProbe,none,∅⟩

theorem lazyEq (ps : List ProbeInput) : lazyScan ps = codedScan ps := by
  rw [lazyScan,codedScan,replica.try_newest,replica.try_newest,runsResult _ (lazyRuns _),tryLoop]

theorem probePullCount (front : List ProbeInput) (p : ProbeInput) (rest : List ProbeInput)
    (code : Nat) (bad : (metadataProbe p.1 p.2).2 = .error code)
    (policy seen best g)
    (clean : scanEvents best (probeEvents policy seen front) = .ok g) :
    pullsNeeded (probeEvents policy seen (front ++ p::rest)) = front.length + 1 := by
  induction front generalizing policy seen best with
  | nil => simp [probeEvents,bad,pullsNeeded]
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
      · simpa only [pullsNeeded,List.length_cons] using congrArg Nat.succ (ih _ _ _ clean)
      · simpa only [pullsNeeded,List.length_cons] using congrArg Nat.succ (ih _ _ _ clean)
      · split at clean
        · rename_i pass
          rw [ite_eq_left pass]
          simpa only [pullsNeeded,List.length_cons] using congrArg Nat.succ (ih _ _ _ clean)
        · contradiction

theorem stopAtProbe (front : List ProbeInput) (p : ProbeInput) (rest : List ProbeInput)
    (code : Nat) (bad : (metadataProbe p.1 p.2).2 = .error code)
    {g} (clean : scanEvents none (probeEvents none [] front) = .ok g) :
    ReplicaSeal.Runs lazyProbe ⟨front ++ p::rest,none,∅⟩ none (front.length+1) (.Err code) := by
  have run := lazyRuns (front ++ p::rest)
  rw [probePullCount _ _ _ _ bad _ _ _ _ clean,firstProbeError _ _ _ _ bad _ _ _ _ clean] at run
  exact run

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
