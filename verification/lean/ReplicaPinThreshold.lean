import ReplicaPinPrefixes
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

def eraseMajority (i : Nat) (five : Bool) : List ByteFault :=
  if five then [(i,none),(i+1,none),(i+2,none)] else [(i,none),(i+1,none)]

theorem eraseCost (i : Nat) (five : Bool) :
    (eraseMajority i five).length = (width five).val / 2 + 1 ∧
    ((eraseMajority i five).map Prod.fst).Nodup := by
  cases five
  · exact ⟨rfl,by simp [eraseMajority]⟩
  · exact ⟨by change 3 = 5 / 2 + 1; rfl,by simp [eraseMajority]⟩

theorem eraseLow (a : PartBacking) (disk : Nat → ReplicaVote.Item)
    (i : Nat) (five : Bool) (len : Word) (size : Size) (p : Payload) :
    let b := replaceDisk a (overwrite disk (eraseMajority i five))
    let row := fun j => value (exactItem size (ReplicaSize.gated len (diskRow b (i+j))))
    ((List.range (width five).val).map row).count (some p) ≤ (width five).val / 2 := by
  intro b row
  cases five
  · change ((List.range 3).map row).count (some p) ≤ 1
    have z : row 0 = none ∧ row 1 = none := by
      simp [row,b,diskRow,replaceDisk,eraseMajority,overwrite,ReplicaSize.gated,exactItem,value]
    rw [show List.range 3 = [0,1] ++ [2] by decide,List.map_append,List.count_append]
    simpa [z.1,z.2] using (List.count_le_length (a := some p) (l := [row 2]))
  · change ((List.range 5).map row).count (some p) ≤ 2
    have z : row 0 = none ∧ row 1 = none ∧ row 2 = none := by
      simp [row,b,diskRow,replaceDisk,eraseMajority,overwrite,ReplicaSize.gated,exactItem,value]
    rw [show List.range 5 = [0,1,2] ++ [3,4] by decide,List.map_append,List.count_append]
    simpa [z.1,z.2.1,z.2.2] using (List.count_le_length (a := some p) (l := [row 3,row 4]))

theorem eraseDefeatsPin (s : Backed diff) (disk : Nat → ReplicaVote.Item) :
    ¬ pinRead s (overwrite disk (eraseMajority s.image.src.first s.world.round.store.five)) := by
  intro h
  obtain ⟨g,v,len,size,slots,five,_,rows,exactEq,_⟩ := h
  have low : ∀ p, (v.slots.val.map value).count (some p) ≤ (width v.five).val / 2 := by
    intro p
    rw [exactEq,five]
    simp [exactSlots,rows]
    exact eraseLow s.image.base disk _ _ len size p
  obtain ⟨x,hx,noneEq⟩ := noWinner v.slots v.five low
  obtain ⟨y,hy,someEq⟩ := winner v
  rw [hx,Result.ok.injEq] at hy
  cases hy
  rw [noneEq] at someEq
  contradiction

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
