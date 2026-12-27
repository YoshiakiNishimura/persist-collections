import ReplicaHandle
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

/-- Parent entries and immutable directory objects are separate. -/
structure DirStore where
  parent : Gen → Option Nat
  children : Nat → Children
  manifests : Nat → Children

def DirStore.tree (s : DirStore) : PublicTree :=
  fun g => (s.parent g).map s.children

inductive DirSteps (fd : Nat) (start : DirStore) : DirStore → Prop where
  | pin : DirSteps fd start start
  | rename {s} (prior : DirSteps fd start s) (name : Gen) (dest : Option Nat) :
      DirSteps fd start {s with parent := Function.update s.parent name dest}
  | manifestEdit {s} (prior : DirSteps fd start s) (other : Nat) (apart : other ≠ fd)
      (names : Children) :
      DirSteps fd start {s with manifests := Function.update s.manifests other names}
  | edit {s} (prior : DirSteps fd start s) (other : Nat) (apart : other ≠ fd)
      (names : Children) :
      DirSteps fd start {s with children := Function.update s.children other names}

theorem relativeLookup {fd start final} (steps : DirSteps fd start final) :
    final.children fd = start.children fd := by
  induction steps with
  | pin => rfl
  | rename _ _ _ ih => exact ih
  | manifestEdit _ _ _ _ ih => exact ih
  | edit _ _ apart _ ih => simpa [Ne.symm apart] using ih

def relativeSlots {live : Nat → Prop} (d : Storage) (fs : Inodes) (b : Blocks live d.five)
    (during : Nat → Nat → DirStore) (fd j : Nat) : List Item :=
  (List.range (width d.five).val).map fun i =>
    ((during j i).children fd (b.name j i)).bind fun t => fs.observed t.id

theorem pinnedSlots {live : Nat → Prop} {d : Storage} {fs : Inodes} {b : Blocks live d.five}
    {start : DirStore} {g fd during j expected out}
    (opened : start.parent g = some fd)
    (steps : ∀ i, i < (width d.five).val → DirSteps fd start (during j i))
    (io : List.Forall₂ (HandleIO expected) (relativeSlots d fs b during fd j) out) :
    List.Forall₂ (SlotIO expected) (publicSlots d fs b start.tree g j) out := by
  have same : publicSlots d fs b start.tree g j = relativeSlots d fs b during fd j := by
    unfold publicSlots relativeSlots
    apply List.map_congr_left
    intro i hi
    simp [DirStore.tree,opened,relativeLookup (steps i (List.mem_range.mp hi))]
  rw [same]
  exact handleRows io

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
