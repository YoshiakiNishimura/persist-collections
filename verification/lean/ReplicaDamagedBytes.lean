import ReplicaCumulative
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

abbrev ByteFault := Nat × ReplicaVote.Item

def overwrite (disk : Nat → ReplicaVote.Item) (edits : List ByteFault) :=
  edits.foldl (fun d e => Function.update d e.1 e.2) disk

def damagedBase (base : PartBacking) (edits : List ByteFault) :=
  replaceDisk base (overwrite base.bytes edits)

def diskRow (base : PartBacking) (i : Nat) : ReplicaSize.Row :=
  ((base.bytes i).map fileSize,base.bytes i)

def diskFault (base : PartBacking) (first : Nat) (edits : List ByteFault) : FaultEpoch :=
  ⟨edits.map Prod.fst,
    fun k => diskRow (damagedBase base edits) (slotId base.folder.parts base.path k.1 k.2),
    fun j => diskRow (damagedBase base edits) (first+j)⟩

theorem untouched (disk : Nat → ReplicaVote.Item) (edits : List ByteFault) (k : Nat)
    (outside : k ∉ edits.map Prod.fst) : overwrite disk edits k = disk k := by
  induction edits generalizing disk with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at outside
    exact (ih (Function.update disk e.1 e.2) outside.2).trans
      (Function.update_of_ne outside.1 _ _)

theorem diskManifest (base : PartBacking) (first : Nat) (edits : List ByteFault) :
    let e := diskFault base first edits
    manifestResponse base first e.mask e.fault =
      fun j => diskRow (damagedBase base edits) (first+j) := by
  intro e
  funext j
  by_cases bad : first+j ∈ edits.map Prod.fst
  · simp [manifestResponse,observedRows,snapshotOf,e,diskFault,bad]
  · simp [manifestResponse,observedRows,snapshotOf,e,diskFault,bad,diskRow,damagedBase,
      replaceDisk,untouched _ _ _ bad]

theorem diskParts (base : PartBacking) (first : Nat) (edits : List ByteFault)
    (rows : Nat → ReplicaSize.Row) :
    let e := diskFault base first edits
    folderResponse (withManifest base rows).folder base.path (snapshotOf base e.mask) e.damage =
      folderResponse (withManifest base rows).folder base.path (snapshotOf (damagedBase base edits) [])
        (fun _ => (none,none)) := by
  intro e
  funext k
  cases hit : base.folder.parts (base.path k.1 k.2) with
  | none => simp [folderResponse,withManifest,hit]
  | some file =>
    by_cases bad : file.id ∈ edits.map Prod.fst
    · simp [folderResponse,withManifest,hit,observedRows,snapshotOf,e,diskFault,slotId,bad,diskRow]
    · simp [folderResponse,withManifest,hit,observedRows,snapshotOf,e,diskFault,bad,
        damagedBase,replaceDisk,untouched _ _ _ bad]

def damageBudget (s : Backed diff) (edits : List ByteFault) :=
  admissible s (diskFault s.image.base s.image.src.first edits)

theorem prefixBudget {s : Backed diff} {edits : List ByteFault}
    (bound : damageBudget s edits) (k : Nat) : damageBudget s (edits.take k) := by
  apply admissibleSub _ bound
  intro i hit
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hit
  exact List.mem_map.mpr ⟨x,List.mem_of_mem_take hx,rfl⟩

def diskRead (minimum : Word) (s : Backed diff) (edits : List ByteFault) : Prop :=
  let r := s.world.round
  let base := damagedBase s.image.base edits
  let rows := fun j => diskRow base (s.image.src.first+j)
  let files := folderFiles (withManifest base rows).folder base.path (snapshotOf base [])
    r.store.five r.plan.parts.length (fun _ => (none,none))
  ∃ (g : Replication.Group Manifest r.plan) (v : Concrete g)
    (len : Word) (size : Size) (slots : ReplicaVote.Slots),
    v.five = r.store.five ∧ len.val = size.val ∧
    slots.val = ((List.range (width r.store.five).val).map rows).map (ReplicaSize.gated len) ∧
    v.slots = exactSlots size slots ∧ ReplicaVote.read v = ok (some r.plan) ∧
    ∀ tails listing, listing.Perm (dirents s.world.generations tails) →
    ∀ ghost (other : ImageReader),
      readSelected minimum (earlyScan (imageEvents listing) (imageEvents listing).length)
        (Function.update other (roundGen diff r)
          (readNamedFull files ghost v r.head diff r.store)) =
        ok ([roundGen diff r],some (raw r.bytes.val))

theorem damagedOpen {s t : Ledger diff} {actions log}
    (run : Execution s actions log t) (ready : Renewable t.now)
    (edits : List ByteFault) (bound : damageBudget t.now edits) :
    diskRead s.now.world.round.head t.now edits := by
  let img := t.now.image
  let e := diskFault img.base img.src.first edits
  obtain ⟨_,g,v,len,size,slots,policy,sz,io,actual,voted,read⟩ :=
    freshOpen run ready e.mask e.damage e.fault bound.1 bound.2
  have manifest := diskManifest img.base img.src.first edits
  change manifestResponse t.now.image.base t.now.image.src.first e.mask e.fault = _ at manifest
  rw [manifest] at io read
  refine ⟨g,v,len,size,slots,policy,sz,io,actual,voted,?_⟩
  intro tails listing perm ghost other
  have h := read tails listing perm ghost other
  dsimp only at h
  unfold folderFiles at h
  rw [diskParts img.base img.src.first edits] at h
  exact h

theorem everyDamageCut {s t : Ledger diff} {actions log}
    (run : Execution s actions log t) (ready : Renewable t.now)
    (edits : List ByteFault) (bound : damageBudget t.now edits) (k : Nat) :
    ReaderSafe s t ∧ diskRead s.now.world.round.head t.now (edits.take k) :=
  ⟨(allExecutions run).1,damagedOpen run ready _ (prefixBudget bound k)⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
