import ReplicaFreshIO
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace

variable {live : Nat → Prop}

structure Blocks (live : Nat → Prop) (five : Bool) extends PartPaths live where
  floor : Nat
  prior : ∀ n, LinkHistory five (old n)
  below : ∀ n j, j < (width five).val → old n j < floor
  offsets : ∀ n, fresh n = fun j => floor + 5*n + j

variable {d : Storage}

def Blocks.alloc {five} (b : Blocks live five) (n : Nat) : Allocation five where
  old := b.old n
  history := b.prior n
  first := b.floor + 5*n
  above := fun j hj => by have := b.below n j hj; omega

theorem blockFrame {b : Blocks live d.five} {fresh p os n xs s t}
    (steps : PartSteps b.toPartPaths d fresh p os n xs s t) :
    (∀ k, k < b.floor + 5*n → t.bytes k = s.bytes k) ∧
    (∀ m, m < n → ∀ j, t.names (b.name m j) = s.names (b.name m j)) := by
  induction steps with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  | @cons n x xs s t u hn hx one rest ih =>
    constructor
    · intro k hk
      rw [ih.1 k (by omega)]
      apply freshOutside one
      intro j _ _
      change k ≠ b.fresh n j
      rw [b.offsets]
      change k ≠ b.floor + 5*n + j
      omega
    · intro m hm j
      rw [ih.2 m (by omega) j]
      exact outsideSlots one _ (fun k eq => by have := (b.injective m j n k eq).1; omega)

theorem blockIO {b : Blocks live d.five} {fresh p os n xs s t u frame fs}
    (one : OrderedSlots (b.toPartPaths.plan d n frame) 0 (width d.five).val s t (.Ok ()))
    (rest : PartSteps b.toPartPaths d fresh p os (n+1) xs t u)
    (stored : Inodes.stored fs = u.bytes)
    (reads : ∀ i, i < (width d.five).val → (d.attempts n i).linked = true →
      boundedLoad (s.bytes (b.old n i)) frame.len (d.attempts n i).loaded) :
    FileIO fs (b.alloc n) (d.attempts n) frame := by
  have plan : b.toPartPaths.plan d n frame =
      allocationPlan (b.alloc n) (b.name n) (d.attempts n) frame := by
    simp only [PartPaths.plan,allocationPlan,Blocks.alloc,b.offsets]
  rw [plan] at one
  have localIO := orderedIO (fs := saved t.bytes) one rfl reads
  have later := (blockFrame rest).1
  have w : (width d.five).val ≤ 5 := by cases d.five <;> decide
  intro i hi
  have old := b.below n i hi
  have a : (b.alloc n).old i < b.floor + 5*(n+1) := by
    change b.old n i < _
    omega
  have f : (b.alloc n).first+i < b.floor + 5*(n+1) := by
    change b.floor+5*n+i < _
    omega
  dsimp only
  rw [stored,later _ a,later _ f]
  exact localIO i hi


theorem blockPlacement {b : Blocks live d.five} {fresh p os n xs s t u frame fs}
    (one : OrderedSlots (b.toPartPaths.plan d n frame) 0 (width d.five).val s t (.Ok ()))
    (rest : PartSteps b.toPartPaths d fresh p os (n+1) xs t u)
    (stored : Inodes.stored fs = u.bytes)
    (reads : ∀ i, i < (width d.five).val → (d.attempts n i).linked = true →
      boundedLoad (s.bytes (b.old n i)) frame.len (d.attempts n i).loaded) :
    let ids := (b.alloc n).names (d.attempts n) frame
    LinkHistory d.five ids ∧
    Placed fs (d.attempts n) frame 0 ((List.range (width d.five).val).map ids) ∧
    ∀ j, u.names (b.name n j) = t.names (b.name n j) := by
  have okSlots := (slotSuccess (d.attempts n) frame d.five).mpr
    (fun j hj => orderedAccepted one rfl (j := j) (Nat.zero_le _) (by simpa using hj))
  obtain ⟨hist,placed⟩ := loadedPlacement _ okSlots (blockIO one rest stored reads)
  exact ⟨hist,placed,(blockFrame rest).2 n (by omega)⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
