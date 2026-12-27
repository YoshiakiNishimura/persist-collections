import ReplicaSilentEOF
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

def checkedScan (floor : Word) (xs : List ScanEvent) (k : Nat) : Result (Option Gen) := do
  let result ← earlyScan xs k
  match result with
  | .Ok (some g) =>
    let accepted ← replica.valid_origin floor g.1
    ok (if accepted then some g else none)
  | _ => ok none

theorem checkedIff (floor : Word) (xs : List ScanEvent) (k : Nat) (g : Gen) :
    checkedScan floor xs k = ok (some g) ↔
      earlyScan xs k = ok (.Ok (some g)) ∧ 0 < floor.val ∧ floor.val ≤ g.1.val := by
  have h : earlyScan xs k = ok (rustEvent (scanEvents none (xs.take k))) := by
    rw [earlyScan,replica.try_newest,tryLoop]
  unfold checkedScan
  rw [h]
  rcases scanEvents none (xs.take k) with err|(_|v)
  · simp [rustEvent]
  · simp [rustEvent]
  · simp [rustEvent,replica.valid_origin]
    split_ifs <;> simp_all
    by_cases eq : v = g <;> simp [eq]; omega

theorem suffixWinner {xs : List ScanEvent} {best : Option Gen} {g v : Gen}
    (win : scanEvents best xs = .ok (some g)) (k : Nat)
    (partialRun : scanEvents best (xs.take k) = .ok (some v))
    (ge : g.1.val ≤ v.1.val) : v = g := by
  induction xs generalizing best k with
  | nil => rw [List.take_nil,win] at partialRun; simpa using partialRun.symm
  | cons x xs ih =>
    cases k with
    | zero =>
      simp [scanEvents] at partialRun
      subst best
      exact tiedWinner win ge
    | succ k =>
      rcases x with err|(_|a)
      · contradiction
      · exact ih win k partialRun
      · exact ih win k partialRun

theorem tightFloor (w : World diff) (tails : List String) (rows : List RawEntry)
    (perm : rows.Perm (dirents w.generations tails)) (k : Nat) (g : Gen)
    (opened : checkedScan w.round.head (imageEvents rows) k = ok (some g)) :
    g = roundGen diff w.round := by
  obtain ⟨scan,_,ge⟩ := (checkedIff _ _ _ _).mp opened
  rw [earlyScan,replica.try_newest,tryLoop,Result.ok.injEq] at scan
  apply suffixWinner (eventsWinner w tails rows perm) k _ ge
  cases h : scanEvents none ((imageEvents rows).take k) <;>
    rw [h] at scan <;> simp [rustEvent] at scan
  exact congrArg Except.ok scan

theorem livePositive {n} {xs : List Gen} (live : Live n xs) : 0 < n := by
  induction live <;> first | assumption | omega

theorem floorCoverage (w : World diff) (tails : List String) (rows : List RawEntry)
    (perm : rows.Perm (dirents w.generations tails)) (k : Nat)
    :
    (∃ g, checkedScan w.round.head (imageEvents rows) k = ok (some g)) ↔
      .ok (some (roundGen diff w.round)) ∈ (imageEvents rows).take k := by
  have positive := livePositive (cacheInvariant (crashInvariant w.history).2.1).1
  rw [← earlyWinner w tails rows perm k]
  constructor
  · rintro ⟨g,opened⟩
    have eq := tightFloor w tails rows perm k g opened
    subst g
    exact ((checkedIff _ _ _ _).mp opened).1
  · intro scan
    exact ⟨_,(checkedIff _ _ _ _).mpr ⟨scan,positive,le_rfl⟩⟩

theorem looseFloor (a b : Gen) (lt : a.1.val < b.1.val) (positive : 0 < a.1.val) :
    checkedScan a.1 [.ok (some a),.ok (some b)] 1 = ok (some a) :=
  (checkedIff _ _ _ _).mpr ⟨(silentStale a b lt).1,positive,le_rfl⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
