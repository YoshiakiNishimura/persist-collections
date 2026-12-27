import ReplicaOpenRead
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

def revotedWorld (s : Backed diff) (rows : Nat → ReplicaSize.Row)
    {g : Replication.Group Manifest s.world.round.plan} (v : Concrete g)
    (policy : v.five = s.world.round.store.five) : World diff :=
  ⟨s.world.generations,revote s.world.round rows v,s.world.last,
    crashRevote s.world.history rows v policy⟩

theorem backedFiles {r : NamedRound} (img : DiskImage diff r)
    (rows : Nat → ReplicaSize.Row) {g : Replication.Group Manifest r.plan} (v : Concrete g) :
    ∃ bad damage, withinBudget img.base r bad ∧
      (revote r rows v).files = folderFiles (withManifest img.base rows).folder img.base.path
        (snapshotOf img.base bad) r.store.five r.plan.parts.length damage := by
  obtain ⟨bad,damage,budget,eq⟩ := img.backed
  refine ⟨bad,damage,budget,?_⟩
  have files := congrArg NamedRound.files eq
  change r.files.map (changeRow rows) = _
  rw [← files]
  exact changedFolder _ _ _ _ _ _ _

theorem physicalOpen {s t : Ledger diff} {actions log}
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
      ∀ tails listing, listing.Perm (dirents w.generations tails) →
      ∀ ghost (other : ImageReader),
        let files := folderFiles (withManifest img.base rows).folder img.base.path
          (snapshotOf img.base partBad) w.round.store.five w.round.plan.parts.length damage
        readSelected s.now.world.round.head
          (earlyScan (imageEvents listing) (imageEvents listing).length)
          (Function.update other (roundGen diff w.round)
            (readNamedFull files ghost v w.round.head diff w.round.store)) =
          ok ([roundGen diff w.round],some (raw w.round.bytes.val)) := by
  intro w img rows
  obtain ⟨safe,floor,_⟩ := executionFloor run
  obtain ⟨g,v,len,size,slots,_,_,policy,sz,io,actual,voted⟩ :=
    sharedVote img.src bad fault budget
  obtain ⟨partBad,damage,bound,files⟩ := backedFiles img rows v
  refine ⟨safe,g,v,len,size,slots,partBad,damage,policy,sz,io,actual,voted,bound,?_⟩
  intro tails listing perm ghost other
  have h := readCurrent (revotedWorld t.now rows v policy) s.now.world.round.head
    (imageEvents listing) (imageEvents listing).length ghost other (floor.2.2 tails listing perm).1
  unfold atHead revotedWorld at h
  dsimp only at h
  rw [files] at h
  exact h

theorem maximumManifestDamage (base : PartBacking) (first : Nat) (five : Bool) :
    2 * localFaults (snapshotOf base (maximumDamage first five)) first five <
      (width five).val := by
  cases five
  · change 2 * (([0,1,2] : List Nat).map _).count true < 3
    simp [Inodes.mark,snapshotOf,maximumDamage]
  · change 2 * (([0,1,2,3,4] : List Nat).map _).count true < 5
    simp [Inodes.mark,snapshotOf,maximumDamage]

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
