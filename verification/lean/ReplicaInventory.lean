import ReplicaPinCut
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

def FitsPins (s : Backed diff) (pins : Pins) :=
  ∀ p ∈ pins, Agrees p.2.image s.image.base.bytes ∧ p.2.image.ceiling ≤ s.image.ceiling

structure Inventory (diff : Bool) where
  current : Backed diff
  extra : Pins
  valid : FitsPins current extra

def Inventory.single (s : Backed diff) : Inventory diff := ⟨s,[],by simp [FitsPins]⟩

theorem passPins {s t : Backed diff} {pins : Pins}
    (valid : FitsPins s pins) (step : ExtendsDisk s t) : FitsPins t pins := by
  intro p hp
  obtain ⟨agree,bound⟩ := valid p hp
  refine ⟨?_,le_trans bound step.2⟩
  intro k hk
  have below : k < p.2.image.ceiling := by
    unfold DiskImage.ceiling
    rcases (footprintSpec p.2.image k).mp hk with ⟨i,hi,j,hj,file,hit,rfl⟩|⟨j,hj,rfl⟩
    · exact lt_of_lt_of_le (p.2.image.below i hi j hj file hit) (Nat.le_add_right _ _)
    · omega
  exact (step.1 k (lt_of_lt_of_le below bound)).trans (agree k hk)

def Inventory.all (s : Inventory diff) : Pins := ⟨diff,s.current⟩ :: s.extra

def changed (s : Inventory diff) (changes : List Change) (n : Nat) :=
  (changes.take n).foldl (recycle s.all) s.current.image.base.bytes

theorem unchanged {s : Inventory diff} {p} (hp : p ∈ s.all)
    (changes : List Change) (n : Nat) : Agrees p.2.image (changed s changes n) := by
  intro k hk
  have fixed := pinnedStable s.all s.current.image.base.bytes (changes.take n) hp k hk
  rcases List.mem_cons.mp hp with rfl|extra
  · exact fixed
  · exact fixed.trans ((s.valid p extra).1 k hk)

def refresh (s : Inventory diff) (changes : List Change) (n : Nat) : Inventory diff where
  current := ⟨s.current.world,carryLive s.current.image
    (unchanged (s := s) (p := ⟨diff,s.current⟩) List.mem_cons_self changes n)⟩
  extra := s.extra
  valid := by
    intro p hp
    exact ⟨unchanged (s := s) (List.mem_cons_of_mem _ hp) changes n,(s.valid p hp).2⟩

theorem refreshSpec (s : Inventory diff) (changes : List Change) (n : Nat) :
    let t := refresh s changes n
    t.current.image.base.bytes = changed s changes n ∧ t.extra = s.extra ∧
    protectedIds t.all = protectedIds s.all ∧ SafeFrom s.current.world t.current.world ∧
    ∀ p ∈ s.all, ∃ img : DiskImage p.1 p.2.world.round,
      img.base.bytes = t.current.image.base.bytes ∧ footprint img = footprint p.2.image := by
  intro t
  exact ⟨rfl,rfl,rfl,repeatedCuts .refl,fun p hp =>
    ⟨carryLive p.2.image (unchanged hp changes n),rfl,rfl⟩⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
