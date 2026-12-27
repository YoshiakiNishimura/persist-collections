import ReplicaPhysicalReopen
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

def spliceBad (first : Nat) (parts manifests : List Nat) :=
  parts.filter (fun i => decide (i < first)) ++ manifests.filter (fun i => decide (first ≤ i))

theorem belowMask {i first : Nat} (lt : i < first) (parts manifests : List Nat) :
    i ∈ spliceBad first parts manifests ↔ i ∈ parts := by
  simp [spliceBad,lt,Nat.not_le.mpr lt]

theorem manifestMask (first j : Nat) (parts manifests : List Nat) :
    first+j ∈ spliceBad first parts manifests ↔ first+j ∈ manifests := by
  simp [spliceBad]

theorem manifestSame (base : PartBacking) (first : Nat) (parts manifests : List Nat)
    (fault : Nat → ReplicaSize.Row) :
    manifestResponse base first (spliceBad first parts manifests) fault =
      manifestResponse base first manifests fault := by
  funext j
  simp [manifestResponse,observedRows,snapshotOf,manifestMask]
  split <;> simp_all

theorem budgetSame (base : PartBacking) (first : Nat) (parts manifests : List Nat) (five : Bool) :
    localFaults (snapshotOf base (spliceBad first parts manifests)) first five =
      localFaults (snapshotOf base manifests) first five := by
  simp [localFaults,snapshotOf,Inodes.mark,manifestMask]
  congr 2

variable {r : NamedRound}

theorem filesSame (img : DiskImage diff r) (parts manifests : List Nat)
    (damage : PartKey → ReplicaSize.Row) (rows : Nat → ReplicaSize.Row) :
    folderFiles (withManifest img.base rows).folder img.base.path
      (snapshotOf img.base (spliceBad img.src.first parts manifests))
      r.store.five r.plan.parts.length damage =
    folderFiles (withManifest img.base rows).folder img.base.path
      (snapshotOf img.base parts) r.store.five r.plan.parts.length damage := by
  unfold folderFiles partFiles
  congr 2
  apply List.map_congr_left
  intro k hk
  obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hk
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  cases hit : img.base.folder.parts (img.base.path i j) with
  | none => simp [folderResponse,withManifest,hit]
  | some file =>
    have lt := img.below i (List.mem_range.mp hi) j (List.mem_range.mp hj) file hit
    simp [folderResponse,withManifest,hit,observedRows,snapshotOf,belowMask lt]
    split <;> simp_all

theorem partsSame (img : DiskImage diff r) (parts manifests : List Nat)
    (positive : 0 < img.src.first) (budget : withinBudget img.base r parts) :
    withinBudget img.base r (spliceBad img.src.first parts manifests) := by
  intro i hi
  have eq : (blockRow r.store.five img.base.folder.parts img.base.path i).map
      (snapshotOf img.base (spliceBad img.src.first parts manifests)).mark =
      (blockRow r.store.five img.base.folder.parts img.base.path i).map
      (snapshotOf img.base parts).mark := by
    apply List.map_congr_left
    intro k hk
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    have lt : slotId img.base.folder.parts img.base.path i j < img.src.first := by
      unfold slotId
      cases hit : img.base.folder.parts (img.base.path i j) with
      | none => exact positive
      | some f => exact img.below i hi j (List.mem_range.mp hj) f hit
    simp [snapshotOf,Inodes.mark,belowMask lt]
    apply decide_eq_decide.mpr
    rfl
  rw [eq]
  exact budget i hi

theorem sharedOpen {s t : Ledger diff} {actions log}
    (run : Execution s actions log t) (bad : List Nat) (fault : Nat → ReplicaSize.Row)
    (budget : 2 * localFaults (snapshotOf t.now.image.base bad) t.now.image.src.first
      t.now.world.round.store.five < (width t.now.world.round.store.five).val) :
    let w := t.now.world
    let img := t.now.image
    let rows := manifestResponse img.base img.src.first bad fault
    ReaderSafe s t ∧ ∃ (g : Replication.Group Manifest w.round.plan) (v : Concrete g)
      (len : Word) (size : Size) (slots : ReplicaVote.Slots) (partBad : List Nat) (damage : PartKey → ReplicaSize.Row),
      v.five = w.round.store.five ∧ len.val = size.val ∧
      slots.val = ((List.range (width w.round.store.five).val).map rows).map (ReplicaSize.gated len) ∧
      v.slots = exactSlots size slots ∧ ReplicaVote.read v = ok (some w.round.plan) ∧
      withinBudget img.base w.round partBad ∧
      (let mask := spliceBad img.src.first partBad bad
       manifestResponse img.base img.src.first mask fault = rows ∧
       2 * localFaults (snapshotOf img.base mask) img.src.first w.round.store.five <
         (width w.round.store.five).val ∧
       (0 < img.src.first → withinBudget img.base w.round mask)) ∧
      ∀ tails listing, listing.Perm (dirents w.generations tails) →
      ∀ ghost (other : ImageReader),
        let files := folderFiles (withManifest img.base rows).folder img.base.path
          (snapshotOf img.base (spliceBad img.src.first partBad bad)) w.round.store.five w.round.plan.parts.length damage
        readSelected s.now.world.round.head
          (earlyScan (imageEvents listing) (imageEvents listing).length)
          (Function.update other (roundGen diff w.round)
            (readNamedFull files ghost v w.round.head diff w.round.store)) =
          ok ([roundGen diff w.round],some (raw w.round.bytes.val)) := by
  intro w img rows
  obtain ⟨safe,g,v,len,size,slots,partBad,damage,policy,sz,io,actual,voted,bound,read⟩ :=
    physicalOpen run bad fault budget
  refine ⟨safe,g,v,len,size,slots,partBad,damage,policy,sz,io,actual,voted,bound,
    ⟨manifestSame _ _ _ _ _,?_,fun pos => partsSame img partBad bad pos bound⟩,?_⟩
  · rw [budgetSame]
    exact budget
  · intro tails listing perm ghost other
    dsimp only
    rw [filesSame img partBad bad damage rows]
    exact read tails listing perm ghost other

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
