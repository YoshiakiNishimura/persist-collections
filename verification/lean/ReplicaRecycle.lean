import ReplicaDiskProgram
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

abbrev Pins := List (Σ diff, Backed diff)
abbrev Change := Nat × Item

def protectedIds (pins : Pins) := pins.flatMap fun s => footprint s.2.image

def available (pins : Pins) (k : Nat) := !(protectedIds pins).contains k

theorem availableSpec (pins : Pins) (k : Nat) :
    available pins k = true ↔ ∀ s ∈ pins, k ∉ footprint s.2.image := by
  rw [show available pins k = true ↔ k ∉ protectedIds pins by simp [available]]
  simp only [protectedIds,List.mem_flatMap,not_exists,not_and]

def recycle (pins : Pins) (disk : Nat → Item) (change : Change) : Nat → Item :=
  if available pins change.1 then Function.update disk change.1 change.2 else disk

theorem released (pins : Pins) (disk : Nat → Item) (k : Nat) (v : Item)
    (free : ∀ s ∈ pins, k ∉ footprint s.2.image) :
    recycle pins disk (k,v) k = v := by
  simp [recycle,(availableSpec pins k).mpr free]

theorem sharedBlocked (pins : Pins) (disk : Nat → Item) (k : Nat) (v : Item)
    {s} (held : s ∈ pins) (refers : k ∈ footprint s.2.image) :
    recycle pins disk (k,v) = disk := by
  have busy : available pins k ≠ true := fun h => (availableSpec pins k).mp h s held refers
  simp [recycle,busy]

theorem pinnedStable (pins : Pins) (disk : Nat → Item) (changes : List Change)
    {s} (held : s ∈ pins) (k : Nat) (refers : k ∈ footprint s.2.image) :
    changes.foldl (recycle pins) disk k = disk k := by
  induction changes generalizing disk with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons,ih]
    by_cases eq : k = c.1
    · subst k
      rw [sharedBlocked pins disk _ c.2 held refers]
    · unfold recycle
      split
      · exact Function.update_of_ne eq _ _
      · rfl

theorem recoverPrefix (pins : Pins) (disk : Nat → Item) (changes : List Change)
    (n : Nat) {diff} (s : Backed diff) (held : Sigma.mk diff s ∈ pins)
    (initial : Agrees s.image disk) :
    let after := (changes.take n).foldl (recycle pins) disk
    ∃ t : Backed diff, t.world = s.world ∧ t.image.base.bytes = after ∧
      footprint t.image = footprint s.image ∧
      SafeFrom s.world t.world ∧
      ∀ bad fault j, j < (width s.world.round.store.five).val →
        manifestResponse t.image.base t.image.src.first bad fault j =
          manifestResponse s.image.base s.image.src.first bad fault j := by
  intro after
  have same : Agrees s.image after := fun k hk =>
    (pinnedStable pins disk (changes.take n) held k hk).trans (initial k hk)
  exact ⟨⟨s.world,carryLive s.image same⟩,rfl,rfl,rfl,repeatedCuts .refl,liveRows s.image same⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
