import ReplicaListingError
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

theorem tiedWinner {a g : Gen} {xs : List ScanEvent}
    (win : scanEvents (some a) xs = .ok (some g)) (ge : g.1.val ≤ a.1.val) : a = g := by
  induction xs generalizing a with
  | nil => simpa [scanEvents] using win
  | cons x xs ih =>
    rcases x with code|(_|v)
    · contradiction
    · exact ih win ge
    · simp only [scanEvents,ReplicaStorage.choose] at win
      split at win
      · exact ih win ge
      · have eq := ih win (by omega)
        subst v
        omega

theorem prefixWinner {xs : List ScanEvent} {best : Option Gen} {g : Gen}
    (win : scanEvents best xs = .ok (some g)) (k : Nat) :
    scanEvents best (xs.take k) = .ok (some g) ↔
      best = some g ∨ .ok (some g) ∈ xs.take k := by
  induction xs generalizing best k with
  | nil => simp [scanEvents]
  | cons x xs ih =>
    cases k with
    | zero => simp [scanEvents]
    | succ k =>
      rcases x with code|(_|v)
      · contradiction
      · simpa [scanEvents] using ih (best := best) win k
      · simp only [List.take_succ_cons,scanEvents,List.mem_cons,Except.ok.injEq,Option.some.injEq]
        rw [ih win]
        have chosen : ReplicaStorage.choose best v = some g ↔ best = some g ∨ g = v := by
          cases best with
          | none => simp [ReplicaStorage.choose,eq_comm]
          | some a =>
            simp only [scanEvents,ReplicaStorage.choose] at win
            simp only [ReplicaStorage.choose,Option.some.injEq]
            split <;> rename_i h
            · simp only [h,ite_true] at win
              simp only [Option.some.injEq]
              exact ⟨Or.inl,fun z => z.elim id (fun eq => tiedWinner win (eq.symm ▸ h))⟩
            · simp only [h,ite_false] at win
              simp only [Option.some.injEq]
              exact ⟨fun eq => .inr eq.symm,fun z => z.elim
                (fun eq => tiedWinner win (by subst a; omega)) Eq.symm⟩
        rw [chosen,or_assoc]

def earlyScan (xs : List ScanEvent) (k : Nat) :=
  replica.try_newest source ((xs.take k).map rustEvent)

theorem earlyWinner (w : World diff) (tails : List String) (rows : List RawEntry)
    (perm : rows.Perm (dirents w.generations tails)) (k : Nat) :
    earlyScan (imageEvents rows) k = ok (.Ok (some (roundGen diff w.round))) ↔
      .ok (some (roundGen diff w.round)) ∈ (imageEvents rows).take k := by
  rw [earlyScan,replica.try_newest,tryLoop,Result.ok.injEq]
  have h := prefixWinner (eventsWinner w tails rows perm) k
  cases eq : scanEvents none ((imageEvents rows).take k) <;>
    rw [eq] at h <;> simpa [rustEvent] using h

theorem emptyScan (xs : List ScanEvent) :
    earlyScan xs 0 = ok (.Ok none) := by
  rw [earlyScan,replica.try_newest,tryLoop]
  rfl

theorem silentStale (a b : Gen) (lt : a.1.val < b.1.val) :
    let xs : List ScanEvent := [.ok (some a),.ok (some b)]
    earlyScan xs 1 = ok (.Ok (some a)) ∧
    earlyScan xs 2 = ok (.Ok (some b)) := by
  intro xs
  simp only [earlyScan,replica.try_newest,tryLoop]
  simp [xs,scanEvents,ReplicaStorage.choose,
    Nat.not_le.mpr lt,rustEvent]

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
