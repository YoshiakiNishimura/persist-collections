import ReplicaExecutionFloor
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

theorem decisionSpec {T : Type} (minimum n : Word) (value : T) :
    replica.check_generation minimum (some (n,value)) =
      ok (if 0 < minimum.val ∧ minimum.val ≤ n.val then
        replica.OpenDecision.Accepted n value else .Stale n) := by
  simp [replica.check_generation,replica.valid_origin]
  split_ifs <;> simp_all; omega

theorem missingSpec {T : Type} (minimum : Word) :
    replica.check_generation (T := T) minimum none = ok .Missing := by rfl

abbrev Decision := replica.OpenDecision (Bool × UnitKind)

def afterAcquire (minimum : Word) (scan : core.result.Result (Option Gen) Nat) :
    Result (core.result.Result Decision Nat) := do
  match scan with
  | .Err code => ok (.Err code)
  | .Ok selected =>
    let answer ← replica.check_generation minimum selected
    ok (.Ok answer)

def openPrefix (minimum : Word) (xs : List ScanEvent) (k : Nat) := do
  let scan ← earlyScan xs k
  afterAcquire minimum scan

theorem acceptedIff (minimum : Word) (xs : List ScanEvent) (k : Nat) (g : Gen) :
    openPrefix minimum xs k = ok (.Ok (.Accepted g.1 g.2)) ↔
      checkedScan minimum xs k = ok (some g) := by
  rw [checkedIff]
  unfold openPrefix
  rw [earlyScan,replica.try_newest,tryLoop]
  rcases g with ⟨n,v⟩
  rcases scanEvents none (xs.take k) with code|(_|⟨m,u⟩)
  · simp [rustEvent,afterAcquire]
  · simp [rustEvent,afterAcquire,missingSpec]
  · simp [rustEvent,afterAcquire,decisionSpec]
    split_ifs <;> simp_all <;> grind

theorem rejectedBelow (minimum n : Word) (v : Bool × UnitKind) (lt : n.val < minimum.val) :
    afterAcquire minimum (.Ok (some (n,v))) = ok (.Ok (.Stale n)) := by
  simp [afterAcquire,decisionSpec,Nat.not_le.mpr lt]

theorem errorPriority (minimum : Word) (w : World diff) (tails : List String)
    (rows : List RawEntry) (perm : rows.Perm (dirents w.generations tails))
    (k code : Nat) (later : List ScanEvent) :
    (do let scan ← failedListing rows k code later
        afterAcquire minimum scan) = ok (.Err code) := by
  simp [interruptedImage w tails rows perm,afterAcquire]

theorem checkedReopen {s v : Ledger diff} {actions log}
    (run : Execution s actions log v) (tails : List String) (rows : List RawEntry)
    (perm : rows.Perm (dirents v.now.world.generations tails)) :
    let g := roundGen diff v.now.world.round
    ReaderSafe s v ∧
    openPrefix s.now.world.round.head (imageEvents rows) (imageEvents rows).length =
      ok (.Ok (.Accepted g.1 g.2)) ∧
    readsImage v.now.world v.now.world.round.bytes ∧
    ∀ k (y : Gen), openPrefix s.now.world.round.head (imageEvents rows) k =
      ok (.Ok (.Accepted y.1 y.2)) →
      s.now.world.round.head.val ≤ y.1.val ∧ y.1.val ≤ g.1.val := by
  intro g
  obtain ⟨safe,floor,_⟩ := executionFloor run
  obtain ⟨full,bounds⟩ := floor.2.2 tails rows perm
  refine ⟨safe,(acceptedIff _ _ _ g).mpr full,floor.1,?_⟩
  intro k y hit
  have info := bounds k y ((acceptedIff _ _ _ y).mp hit)
  exact ⟨info.1,info.2.1⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
