import ReplicaImageListing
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

def imageEvents (rows : List RawEntry) :=
  classifiedEvents none [] (((rows.map probeOf).filter keepProbe).map normalizeProbe)

theorem eventsWinner (w : World diff) (tails : List String) (rows : List RawEntry)
    (perm : rows.Perm (dirents w.generations tails)) :
    scanEvents none (imageEvents rows) = .ok (some (roundGen diff w.round)) := by
  have eq := listPermutation w tails rows perm
  unfold listImage at eq
  rw [decimalProducerEq,kernelEq] at eq
  change readDirectory (((rows.map probeOf).filter keepProbe).map normalizeProbe) = _ at eq
  rw [directoryResult,Result.ok.injEq] at eq
  change rustEvent (scanEvents none (imageEvents rows)) = _ at eq
  cases h : scanEvents none (imageEvents rows) <;> rw [h] at eq <;> simp [rustEvent] at eq
  exact congrArg Except.ok eq

theorem errorAfterTake {xs : List ScanEvent} {best out}
    (success : scanEvents best xs = .ok out) (k code : Nat) (later : List ScanEvent) :
    scanEvents best (xs.take k ++ .error code :: later) = .error code := by
  induction xs generalizing best k with
  | nil => simp [scanEvents]
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rcases x with err|(_|g)
      · contradiction
      · exact ih (best := best) success k
      · exact ih (best := ReplicaStorage.choose best g) success k

def failedListing (rows : List RawEntry) (k code : Nat) (later : List ScanEvent) :=
  replica.try_newest source (((imageEvents rows).take k ++ .error code :: later).map rustEvent)

theorem interruptedImage (w : World diff) (tails : List String) (rows : List RawEntry)
    (perm : rows.Perm (dirents w.generations tails)) (k code : Nat) (later : List ScanEvent) :
    failedListing rows k code later = ok (.Err code) := by
  rw [failedListing,replica.try_newest,tryLoop,errorAfterTake (eventsWinner w tails rows perm)]
  rfl


structure Interrupted (diff : Bool) where
  world : World diff
  tails : List String
  rows : List RawEntry
  perm : rows.Perm (dirents world.generations tails)
  cut : Nat
  code : Nat
  later : List ScanEvent

-- Driver model: retry only on error and record the error actually returned.
def restartScan (last : List RawEntry) : List (Interrupted diff) →
    Result (List Nat × core.result.Result (Option Gen) Nat)
  | [] => do
    let r ← listImage last
    ok ([],r)
  | a :: rest => do
    let answer ← failedListing a.rows a.cut a.code a.later
    match answer with
    | .Ok best => ok ([],.Ok best)
    | .Err code =>
      let (errors,r) ← restartScan last rest
      ok (code::errors,r)

theorem restartImage (w : World diff) (tails : List String) (rows : List RawEntry)
    (perm : rows.Perm (dirents w.generations tails)) (attempts : List (Interrupted diff)) :
    restartScan rows attempts =
      ok (attempts.map Interrupted.code,.Ok (some (roundGen diff w.round))) := by
  induction attempts with
  | nil => simp [restartScan,listPermutation w tails rows perm]
  | cons a rest ih =>
    simp [restartScan,interruptedImage a.world a.tails a.rows a.perm,ih]

theorem pairedRestart {E : Type} {s : Ledger diff} (c : Cycle s) (cause : replica.Barrier → E)
    {head l} (alloc : cachedNext (roundGen diff s.now.world.round) false = some head)
    (lost : lostRun c head cause = ok (.Uncertain,l)) :
    ∀ b : Bool, ∃ t e, cycleStep s (imageOp c (.replyLost b)) e t ∧
      SafeFrom s.now.world t.now.world ∧ ReaderSafe s t ∧
      t.now.world.round.head.val = (if b then s.now.world.round.head.val+1 else s.now.world.round.head.val) ∧
      readsImage t.now.world (if b then c.request.bytes else s.now.world.round.bytes) ∧
      ∀ tails rows, rows.Perm (dirents t.now.world.generations tails) →
        ∀ attempts : List (Interrupted diff), restartScan rows attempts =
          ok (attempts.map Interrupted.code,.Ok (some (roundGen diff t.now.world.round))) := by
  intro b
  obtain ⟨t,e,step,safe,rs,n,_,read⟩ := pairedListings c cause alloc lost b
  exact ⟨t,e,step,safe,rs,n,read,restartImage _⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
