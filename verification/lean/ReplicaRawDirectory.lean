import ReplicaLazyProbe
import ReplicaStatBridge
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

abbrev RawPull := Except Nat (Buffer × (Unit → Except Nat Bool))

structure RawCursor where
  entries : List RawPull
  policy : Option Bool
  seen : Finset Word

def rawNext (policy : Option Bool) (seen : Finset Word) :
    List RawPull → Result (Option RustEntry × RawCursor)
  | [] => ok (none,⟨[],policy,seen⟩)
  | .error code::rest => ok (some (.Err code),⟨rest,policy,seen⟩)
  | .ok (b,stat)::rest => do
    let skip ← replica.navigation_entry b
    if skip then rawNext policy seen rest
    else
      match (metadataProbe (some (raw b.val)) stat).2 with
      | .error code => ok (some (.Err code),⟨rest,policy,seen⟩)
      | .ok row => do
        let (event,next) ← decimalProduce row ⟨[],policy,seen⟩
        ok (event,⟨rest,next.policy,next.seen⟩)

def rawProducer : folding.Source RawCursor RustEntry where
  next_item c := rawNext c.policy c.seen c.entries

-- Only the simulation uses a failing probe to represent an iterator error.
def asProbe : RawPull → ProbeInput
  | .error code => unavailableProbe code
  | .ok (b,stat) => (some (raw b.val),stat)

def asCursor (c : RawCursor) : ProbeCursor :=
  ⟨(c.entries.map asProbe).filter keepProbe,c.policy,c.seen⟩

theorem rawDirectoryStep (c : RawCursor) :
    ∃ event t, rawProducer.next_item c = ok (event,t) ∧
      lazyProbe.next_item (asCursor c) = ok (event,asCursor t) := by
  rcases c with ⟨xs,p,seen⟩
  induction xs with
  | nil => exact ⟨none,⟨[],p,seen⟩,rfl,rfl⟩
  | cons x xs ih =>
    cases x with
    | error code => exact ⟨some (.Err code),⟨xs,p,seen⟩,rfl,rfl⟩
    | ok pair =>
      obtain ⟨b,stat⟩ := pair
      cases keep : keepName (some (raw b.val)) with
      | false =>
        simpa [rawProducer,rawNext,navigationMatch,asCursor,asProbe,keepProbe,keep] using ih
      | true =>
        cases metaEq : (metadataProbe (some (raw b.val)) stat).2 with
        | error code =>
          refine ⟨some (.Err code),⟨xs,p,seen⟩,?_,?_⟩ <;>
            simp [rawProducer,rawNext,navigationMatch,asCursor,asProbe,keepProbe,keep,lazyProbe,metaEq]
        | ok row =>
          obtain ⟨event,next,eq⟩ : ∃ event next,
              decimalProduce row ⟨[],p,seen⟩ = ok (event,next) := by
            rw [ReplicaSeal.decimalStep,ReplicaSeal.stepEq]
            rcases row with ⟨_|bs,dir⟩
            · exact ⟨_,_,rfl⟩
            simp [produce,replica.classify]
            split_ifs <;> cases parseName bs <;> simp_all
          refine ⟨event,⟨xs,next.policy,next.seen⟩,?_,?_⟩ <;>
            simp [rawProducer,rawNext,navigationMatch,asCursor,asProbe,keepProbe,keep,lazyProbe,metaEq,eq]

theorem rawPullsIff (c : RawCursor) (es : List ScanEvent) :
    Pulls rawProducer c es ↔ Pulls lazyProbe (asCursor c) es := by
  induction es generalizing c with
  | nil =>
    obtain ⟨_|(value|code),t,a,b⟩ := rawDirectoryStep c
    · rw [readEnd a,readEnd b]
    · rw [readStep a,readStep b]; simp
    · rw [readError a,readError b]
  | cons event es ih =>
    obtain ⟨_|(value|code),t,a,b⟩ := rawDirectoryStep c
    · rw [readEnd a,readEnd b]
    · rw [readStep a,readStep b]; simp [ih]
    · rw [readError a,readError b]

def rawEvents (xs : List RawPull) := probeEvents none [] ((xs.map asProbe).filter keepProbe)

theorem rawRuns (xs : List RawPull) :
    ReplicaSeal.Runs rawProducer ⟨xs,none,∅⟩ none (pullsNeeded (rawEvents xs))
      (rustEvent (scanEvents none (rawEvents xs))) := by
  apply pullRuns
  rw [rawPullsIff]
  exact lazyPulls _ none []

def rawScan (xs : List RawPull) := replica.try_newest rawProducer ⟨xs,none,∅⟩

theorem rawScanEq (xs : List RawPull) : rawScan xs = codedScan (xs.map asProbe) := by
  rw [rawScan,codedScan,replica.try_newest,replica.try_newest,runsResult _ (rawRuns _),tryLoop]
  rfl

theorem stopAtDirectoryError (front rest : List RawPull) (code : Nat)
    {g} (clean : scanEvents none (rawEvents front) = .ok g) :
    ReplicaSeal.Runs rawProducer ⟨front ++ .error code::rest,none,∅⟩ none
      (((front.map asProbe).filter keepProbe).length + 1) (.Err code) := by
  have h := rawRuns (front ++ .error code::rest)
  have keep : keepProbe (asProbe (.error code)) = true := rfl
  have bad : (metadataProbe (asProbe (.error code)).1 (asProbe (.error code)).2).2 =
      .error code := rfl
  unfold rawEvents at h clean
  rw [List.map_append,List.map_cons,List.filter_append,List.filter_cons,ite_eq_left keep,
      probePullCount _ _ _ _ bad _ _ _ _ clean,firstProbeError _ _ _ _ bad _ _ _ _ clean] at h
  exact h

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
