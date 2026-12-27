import ReplicaPinnedScan
import ReplicaMetadata
import ReplicaLatchStep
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

abbrev Identity := Nat × Nat

structure View where
  path : Option Identity
  lockEntry : Identity → Option Identity
  generationDir : Identity → Payload → Option Identity
  slots : Identity → List ReplicaSize.Row

def verified (view : View) (root guard : Identity) :=
  view.path = some root ∧ view.lockEntry root = some guard

def readAt (view : View) (root : Identity) (es : List RawEntry) (f : PairDigest)
    (decode : Data → Option Replication.Bundle) (rev : Nat) := do
  let found ← replica.try_newest decimalProducer ⟨es,none,∅⟩
  match found with
  | .Ok (some g) =>
    match view.generationDir root (ReplicaName.name g) with
    | some id => decodeWhole es (view.slots id) f decode rev
    | none => ok none
  | _ => ok none

def checked (before after : View) (root guard : Identity) (es : List RawEntry) (f : PairDigest)
    (decode : Data → Option Replication.Bundle) (rev : Nat) :=
  if verified before root guard then readAt after root es f decode rev else ok none

theorem frame {before after : View} {root guard : Identity}
    (valid : verified before root guard)
    (dirs : after.generationDir root = before.generationDir root)
    (files : ∀ key id, before.generationDir root key = some id → after.slots id = before.slots id)
    (es f decode rev) :
    checked before after root guard es f decode rev = readAt before root es f decode rev := by
  rw [checked,ite_eq_left valid]
  unfold readAt
  rw [dirs]
  congr 1
  funext found
  split
  · split
    · rw [files _ _ (by assumption)]
    · rfl
  · rfl

theorem mismatch {before : View} {root guard : Identity}
    (bad : ¬verified before root guard) (after es f decode rev) :
    checked before after root guard es f decode rev = ok none := by
  simp [checked,bad]

theorem recovery {s : WholeState} {w phase side last attrs decode}
    (head : s.Valid)
    (safe : SafeOpen s.entries s.disk s.base s.current.2.1 s.digest w phase side last attrs decode)
    {tails listing probes} (walk : DirectoryWalk (dirents s.entries tails) listing [])
    (metadata : List.Forall₂ MatchesDirent probes listing)
    (o : Observation s.disk s.base s.current.2.1)
    {before after : View} {root guard id : Identity} (valid : verified before root guard)
    (lookup : after.generationDir root (ReplicaName.name s.current) = some id)
    (rows : after.slots id = o.rows) :
    let es := (probes.filter keepProbe).map normalizeProbe
    let v := MigrationCTL.version w side
    checked before after root guard es s.digest decode v.number = ok (some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,phase,recovered side) (guarantee engine last) := by
  intro es v
  obtain ⟨scan,_,read,rest⟩ := pinnedScanRead head safe walk metadata o
  refine ⟨?_,rest⟩
  simp [checked,valid,readAt,es,scan,lookup,rows,v,read]

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
