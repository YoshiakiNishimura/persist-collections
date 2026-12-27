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

-- Rows project non-regular files and failed metadata to missing metadata.
-- The body is the optional response of the bounded read, before final_len.
def withSize (size : Size) (row : Option ReplicaSize.Row) : ReplicaVote.Item :=
  row.bind fun f => if f.1.map (fun n => n.val) = some size.val then f.2 else none

def collectSlots (five : Bool) (get : Nat → ReplicaVote.Item) : ReplicaVote.Slots :=
  Slice.from ((List.range (width five).val).map get) (by simp; scalar_tac)

def loaded (files : Contents) (i : Nat) (five : Bool) (size : Size) :=
  collectSlots five fun j => exactItem size (withSize size (openPart files (i,j)))

def projected (keys : List PartKey) (read : PartKey → ReplicaSize.Row)
    (i : Nat) (five : Bool) (size : Size) :=
  collectSlots five fun j =>
    withSize size (if (i,j) ∈ keys then some (read (i,j)) else none)

theorem loadedEq {keys : List PartKey} {read : PartKey → ReplicaSize.Row}
    {files extra : Contents} (layout : files.Perm (partFiles keys read ++ extra))
    (short : ∀ f ∈ extra, f.1.length ≤ 1)
    (valid : ∀ k ∈ keys, k.2 < 5)
    (i : Nat) (five : Bool) (size : Size) :
    loaded files i five size = exactSlots size (projected keys read i five size) := by
  apply Slice.ext
  simp [loaded,collectSlots,exactSlots,projected,List.map_map]
  intro j h
  have bound : (width five).val ≤ 5 := by cases five <;> decide
  rw [openPartEq layout short valid (i,j) (show j < 5 by omega)]

theorem acceptedRow (size : Size) (reported : Option Word) (body : ReplicaVote.Item)
    (p : Payload) :
    value (exactItem size (withSize size (some (reported,body)))) = some p ↔
      reported.map (fun n => n.val) = some size.val ∧ value body = some p ∧ p.length = size.val := by
  rw [itemIff]
  by_cases h : reported.map (fun n => n.val) = some size.val
  · simp only [withSize,Option.bind_some, h, ↓reduceIte,true_and]
  · simp only [withSize,Option.bind_some,ite_eq_right h]; simp [h,value]

theorem loadedWidth (files : Contents) (i : Nat) (five : Bool) (size : Size) :
    (loaded files i five size).val.length = (width five).val := by
  simp [loaded,collectSlots]

def namedRead (files : Contents) (head : Word) (five : Bool) (crc : Checksum)
    (r : Part) : Result (Option Data) := do
  let valid ← replica.valid_origin r.origin head
  if valid then
    let length ← replica.frame_len r.len
    match length with
    | none => ok none
    | some size => do
      let b ← taggedRead (loaded files r.index.val five size) five r.origin r.index r.len crc r.sum
      ok (b.map fun x => raw x.val)
  else ok none

theorem namedReadEq {keys : List PartKey} {read : PartKey → ReplicaSize.Row}
    {files extra : Contents} (layout : files.Perm (partFiles keys read ++ extra))
    (short : ∀ f ∈ extra, f.1.length ≤ 1)
    (valid : ∀ k ∈ keys, k.2 < 5)
    (head : Word) (five : Bool) (crc : Checksum) (r : Part) (size : Size)
    (frame : replica.frame_len r.len = ok (some size)) :
    namedRead files head five crc r = partRead head five crc
      { r with slots := projected keys read r.index.val five size } := by
  simp only [namedRead,partRead,frame,bind_ok,loadedEq layout short valid]

theorem namedBody {keys : List PartKey} {read : PartKey → ReplicaSize.Row}
    {files extra : Contents} (layout : files.Perm (partFiles keys read ++ extra))
    (short : ∀ f ∈ extra, f.1.length ≤ 1)
    (valid : ∀ k ∈ keys, k.2 < 5)
    {head five crc i} {r : Part} {e b size}
    (sound : SoundPart head five crc i
      { r with slots := projected keys read r.index.val five size } e b size) :
    namedRead files head five crc r = ok (some e.body) := by
  rw [namedReadEq layout short valid head five crc r size sound.frame]
  obtain ⟨_,_,_,_,_,run,_⟩ := partGroup sound
  exact run

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
