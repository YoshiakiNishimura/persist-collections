import ReplicaNamedBudget
import ReplicaHistoryCTL
import ReplicaNamedRead
import ReplicaEmit
import ReplicaPartKeys
import ReplicaParts
import ReplicaDecimalSlots
import ReplicaManifestNames
import ReplicaBoundPin
import ReplicaStageRetry
import ReplicaIdentityChecks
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

inductive StoredList (m : PartMedia) (head : Word) (five : Bool) (crc : Checksum) :
    Nat → List Part → List Part → List Edit → Prop where
  | nil {i} : StoredList m head five crc i [] [] []
  | cons {i r e b frame rs attached es}
      (one : OnDisk m head five crc i r e b frame)
      (tail : StoredList m head five crc (i+1) rs attached es) :
      StoredList m head five crc i (r::rs) (attachSlots m five r frame.len :: attached) (e::es)

structure DirectoryImage (m : PartMedia) (files : Contents) (extra : Contents) : Prop where
  layout : files.Perm (partFiles m.keys m.read ++ extra)
  short : ∀ f ∈ extra, f.1.length ≤ 1
  valid : ∀ k ∈ m.keys, k.2 < 5

def namedParts (files : Contents) (head : Word) (five : Bool) (crc : Checksum) :
    List Part → Result (Option (List Data))
  | [] => ok (some [])
  | r::rs => do
    let first ← namedRead files head five crc r
    match first with
    | none => ok none
    | some x => do
      let xs ← namedParts files head five crc rs
      ok (xs.map (x :: ·))

theorem namedGroups {m head five crc i rs attached es files extra}
    (disk : StoredList m head five crc i rs attached es)
    (dir : DirectoryImage m files extra) :
    Parts head five crc i attached es ∧
    namedParts files head five crc rs = readParts head five crc attached ∧
    rs.map (fun r => r.index.val) = List.range' i rs.length := by
  induction disk with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | @cons i r e b frame rs attached es one tail ih =>
    have sound := soundOfBudget one
    refine ⟨.cons sound ih.1,?_,?_⟩
    · rw [namedParts,readParts,namedReadEq dir.layout dir.short dir.valid head five crc r
        frame.len sound.frame,ih.2.1]
      rfl
    · simp only [List.map_cons,List.length_cons,List.range'_succ,one.pos,ih.2.2]

def namedChain (files : Contents) {m : Summary} {g : Replication.Group Summary m} (manifest : Concrete g)
    (head : Word) (five diff : Bool) (crc : Checksum) (rs : List Part) : Result (Option Data) := do
  let info ← ReplicaVote.read manifest
  match info with
  | none => ok none
  | some hdr =>
    if h : hdr.headers.length < 2^UScalarTy.Usize.numBits then do
      let valid ← replica.replay_count (UScalar.ofNatCore hdr.headers.length h) diff
      if valid then do
        let blocks ← namedParts files head five crc rs
        match blocks with
        | none => ok none
        | some bs => checkedFold crc hdr bs
      else ok none
    else ok none

theorem namedTimeline {diff s} (hist : Timeline diff s) {m head five crc rs attached files extra}
    (disk : StoredList m head five crc 0 rs attached (entries s))
    (dir : DirectoryImage m files extra)
    {g : Replication.Group Summary (summary crc s)} (manifest : Concrete g) :
    namedChain files manifest head five diff crc rs = ok (some (raw s.current.val)) := by
  obtain ⟨parts,same,_⟩ := namedGroups disk dir
  rw [← readTimeline hist parts manifest]
  simp only [namedChain,readChain,same]
  rfl

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
