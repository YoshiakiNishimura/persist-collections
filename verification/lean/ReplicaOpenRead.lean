import ReplicaOpenDecision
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

abbrev ImageReader := Gen → Result (Option Data)
abbrev ScanAnswer := core.result.Result (Option Gen) Nat

def readSelected (minimum : Word) (scan : Result ScanAnswer) (reader : ImageReader) :
    Result (List Gen × Option Data) := do
  let answer ← scan
  let decision ← afterAcquire minimum answer
  match decision with
  | .Ok (.Accepted n layout) =>
    let bytes ← reader (n,layout)
    ok ([(n,layout)],bytes)
  | _ => ok ([],none)

theorem noReadMissing (minimum : Word) (reader : ImageReader) :
    readSelected minimum (ok (.Ok none)) reader = ok ([],none) := by
  simp [readSelected,afterAcquire,missingSpec]

theorem noReadStale (minimum : Word) (g : Gen) (reader : ImageReader)
    (lt : g.1.val < minimum.val) :
    readSelected minimum (ok (.Ok (some g))) reader = ok ([],none) := by
  simp [readSelected,rejectedBelow minimum g.1 g.2 lt]

theorem noReadError (minimum : Word) (w : World diff) (tails : List String)
    (rows : List RawEntry) (perm : rows.Perm (dirents w.generations tails))
    (k code : Nat) (later : List ScanEvent) (reader : ImageReader) :
    readSelected minimum (failedListing rows k code later) reader = ok ([],none) := by
  simp [readSelected,interruptedImage w tails rows perm,afterAcquire]

def atHead (w : World diff) (slots : Nat → ReplicaVote.Slots) (other : ImageReader) :=
  Function.update other (roundGen diff w.round)
    (readNamedFull w.round.files slots w.round.vote w.round.head diff w.round.store)

theorem readCurrent (w : World diff) (minimum : Word) (xs : List ScanEvent) (k : Nat)
    (slots : Nat → ReplicaVote.Slots) (other : ImageReader)
    (hit : checkedScan minimum xs k = ok (some (roundGen diff w.round))) :
    readSelected minimum (earlyScan xs k) (atHead w slots other) =
      ok ([roundGen diff w.round],some (raw w.round.bytes.val)) := by
  obtain ⟨scan,pos,ge⟩ := (checkedIff _ _ _ _).mp hit
  have read := (imageOf w).2 slots
  simp only [roundGen] at ge scan ⊢
  simp [readSelected,scan,afterAcquire,decisionSpec,pos,ge,atHead,roundGen,read]

theorem executionRead {s v : Ledger diff} {actions log}
    (run : Execution s actions log v) (tails : List String) (rows : List RawEntry)
    (perm : rows.Perm (dirents v.now.world.generations tails))
    (slots : Nat → ReplicaVote.Slots) (other : ImageReader) :
    ReaderSafe s v ∧
    readSelected s.now.world.round.head
      (earlyScan (imageEvents rows) (imageEvents rows).length) (atHead v.now.world slots other) =
      ok ([roundGen diff v.now.world.round],some (raw v.now.world.round.bytes.val)) := by
  obtain ⟨safe,accepted,_⟩ := checkedReopen run tails rows perm
  exact ⟨safe,readCurrent _ _ _ _ slots other ((acceptedIff _ _ _ _).mp accepted)⟩

theorem singleRead (minimum : Word) (xs : List ScanEvent) (k : Nat) (g : Gen)
    (reader : ImageReader) (hit : checkedScan minimum xs k = ok (some g)) :
    readSelected minimum (earlyScan xs k) reader =
      (do let bytes ← reader g
          ok ([g],bytes)) := by
  rcases g with ⟨n,layout⟩
  obtain ⟨scan,pos,ge⟩ := (checkedIff _ _ _ _).mp hit
  simp only at ge
  simp [readSelected,scan,afterAcquire,decisionSpec,pos,ge]

theorem noFallback (minimum : Word) (xs : List ScanEvent) (k : Nat) (g : Gen)
    (reader : ImageReader) (hit : checkedScan minimum xs k = ok (some g))
    (bad : reader g = ok none) :
    readSelected minimum (earlyScan xs k) reader = ok ([g],none) := by
  rw [singleRead _ _ _ _ _ hit]
  simp [bad]

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
